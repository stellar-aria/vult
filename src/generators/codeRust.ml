(*
   The MIT License (MIT)

   Copyright (c) 2025 Katherine Whitlock

   Permission is hereby granted, free of charge, to any person obtaining a copy
   of this software and associated documentation files (the "Software"), to deal
   in the Software without restriction, including without limitation the rights
   to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
   copies of the Software, and to permit persons to whom the Software is
   furnished to do so, subject to the following conditions:

   The above copyright notice and this permission notice shall be included in
   all copies or substantial portions of the Software.

   THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
   IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
   FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
   AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
   LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
   OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN
   THE SOFTWARE.
*)

open Code
open Config

module Templates = struct
   let runtime : Pla.t =
      Pla.string
         {|// Runtime helper functions
#[inline]
fn clip_f32(value: f32, min: f32, max: f32) -> f32 {
    value.clamp(min, max)
}

#[inline]
fn clip_i32(value: i32, min: i32, max: i32) -> i32 {
    value.clamp(min, max)
}

#[inline]
fn f32_to_i32(value: f32) -> i32 {
    value as i32
}

#[inline]
fn i32_to_f32(value: i32) -> f32 {
    value as f32
}

#[inline]
fn f64_to_i32(value: f64) -> i32 {
    value as i32
}

#[inline]
fn eps_f32() -> f32 {
    f32::EPSILON
}

#[inline]
fn pi_f32() -> f32 {
    std::f32::consts::PI
}

#[inline]
fn random_f32() -> f32 {
    // Simple pseudo-random number generator (LCG)
    // Note: This is not cryptographically secure, but suitable for audio/DSP
    use std::cell::Cell;
    thread_local! {
        static SEED: Cell<u32> = Cell::new(0x12345678);
    }
    SEED.with(|seed| {
        let s = seed.get();
        let next = s.wrapping_mul(1103515245).wrapping_add(12345);
        seed.set(next);
        ((next >> 16) & 0x7fff) as f32 / 32768.0
    })
}

#[inline]
fn mac_f32(x: f32, y: f32, z: f32) -> f32 {
    x + (y * z)
}

#[inline]
fn msu_f32(x: f32, y: f32, z: f32) -> f32 {
    -x + (y * z)
}

#[inline]
fn samplerate_f32() -> f32 {
    // Default sample rate - should be overridden in real applications
    44100.0
}

#[inline]
fn set_f32(a: &mut [f32], i: i32, v: f32) {
    a[i as usize] = v;
}

#[inline]
fn get_f32(a: &[f32], i: i32) -> f32 {
    a[i as usize]
}

#[inline]
fn set_i32(a: &mut [i32], i: i32, v: i32) {
    a[i as usize] = v;
}

#[inline]
fn get_i32(a: &[i32], i: i32) -> i32 {
    a[i as usize]
}

#[inline]
fn set_bool(a: &mut [bool], i: i32, v: bool) {
    a[i as usize] = v;
}

#[inline]
fn get_bool(a: &[bool], i: i32) -> bool {
    a[i as usize]
}

|}
   ;;
end

(** Type environment to track struct field types and function signatures *)
module TypeEnv = struct
   type func_sig = Code.arg_type list

   type t =
      { structs : (string, (string * Code.type_descr) list) Hashtbl.t
      ; funcs : (string, func_sig) Hashtbl.t
      }

   let create () : t = { structs = Hashtbl.create 32; funcs = Hashtbl.create 64 }

   let add_struct (env : t) (name : string) (fields : (Code.type_descr * string) list) : unit =
      (* Store fields as (field_name, field_type) *)
      let fields' = List.map (fun (typ, name) -> name, typ) fields in
      Hashtbl.replace env.structs name fields'
   ;;

   let add_function (env : t) (name : string) (args : (Code.arg_type * string) list) : unit =
      let arg_types = List.map fst args in
      Hashtbl.replace env.funcs name arg_types
   ;;

   let get_field_type (env : t) (struct_name : string) (field_name : string) : Code.type_descr option =
      match Hashtbl.find_opt env.structs struct_name with
      | None -> None
      | Some fields -> List.assoc_opt field_name fields
   ;;

   let get_function_sig (env : t) (func_name : string) : func_sig option = Hashtbl.find_opt env.funcs func_name

   (** Check if a type is a struct (not a primitive) *)
   let is_struct_type (typ : Code.type_descr) : bool =
      match typ with
      | Code.CTSimple name ->
         (match name with
          | "f32" | "i32" | "bool" | "()" | "f64" -> false
          | _ -> true)
      | Code.CTArray _ -> false
   ;;

   (** Build type environment from statements *)
   let rec build_from_stmts (env : t) (stmts : Code.cstmt list) : unit = List.iter (build_from_stmt env) stmts

   and build_from_stmt (env : t) (stmt : Code.cstmt) : unit =
      match stmt with
      | Code.CSType (name, members, _) -> add_struct env name members
      | Code.CSFunction (_, name, args, body, _) ->
         add_function env name args;
         build_from_stmt env body
      | Code.CSBlock stmts -> build_from_stmts env stmts
      | Code.CSIf (_, then_, else_opt) ->
         build_from_stmt env then_;
         CCOpt.iter (build_from_stmt env) else_opt
      | Code.CSWhile (_, body) -> build_from_stmt env body
      | Code.CSSwitch (_, cases, def_opt) ->
         List.iter (fun (_, body) -> build_from_stmt env body) cases;
         CCOpt.iter (build_from_stmt env) def_opt
      | _ -> ()
   ;;
end

(* Global type environment for tracking struct types *)
let type_env : TypeEnv.t ref = ref (TypeEnv.create ())
let dot = Pla.map_sep (Pla.string ".") Pla.string

(** Returns true if the expression is simple and does not need parenthesis *)
let isSimple (e : cexp) : bool =
   match e with
   | CEInt _ | CEFloat _ | CEBool _ | CEString _ | CECall _ | CEIndex _ | CEAccess _ | CEVar _ -> true
   | _ -> false
;;

(** Returns the base type name and a list of its sizes *)
let rec simplifyArray (typ : type_descr) : string * string list =
   match typ with
   | CTSimple name -> name, []
   | CTArray (sub, size) ->
      let name, sub_size = simplifyArray sub in
      name, sub_size @ [ string_of_int size ]
;;

(** Returns the representation of a type description *)
let printTypeDescr (typ : type_descr) : Pla.t =
   let kind, sizes = simplifyArray typ in
   match sizes with
   | [] -> Pla.string kind
   | _ ->
      let tsize = Pla.map_sep (Pla.string "; ") Pla.string sizes in
      [%pla {|[<#kind#s>; <#tsize#>]|}]
;;

(** Check if an array size exceeds Rust's Default implementation limit (32) *)
let rec hasLargeArray (typ : type_descr) : bool =
   match typ with
   | CTArray (_, size) when size > 32 -> true
   | CTArray (sub, _) -> hasLargeArray sub
   | _ -> false
;;

(** Check if any member of a struct has a large array *)
let structHasLargeArray (members : (type_descr * string) list) : bool =
   List.exists (fun (typ, _) -> hasLargeArray typ) members
;;

(** Generate a custom Default implementation for structs with large arrays *)
let printCustomDefault (struct_name : string) (members : (type_descr * string) list) : Pla.t =
   let field_inits =
      Pla.map_sep_all
         (Pla.append Pla.comma Pla.newline)
         (fun (typ, name) ->
             match typ with
             | CTArray (elem_typ, size) ->
                let elem_t = printTypeDescr elem_typ in
                (* Initialize array with default values *)
                [%pla {|<#name#s>: [<#elem_t#>::default(); <#size#i>]|}]
             | _ ->
                let typ_t = printTypeDescr typ in
                [%pla {|<#name#s>: <#typ_t#>::default()|}])
         members
   in
   [%pla
      {|impl Default for <#struct_name#s> {
    fn default() -> Self {
        Self {
            <#field_inits#+>
        }
    }
}|}]
;;

(** Used to print declarations and rebindings of lhs variables *)
let printTypeAndName (is_decl : bool) (typ : type_descr) (name : string list) : Pla.t =
   match typ, name with
   | typ, [ name ] ->
      let kind, sizes = simplifyArray typ in
      (match is_decl, sizes with
       (* Simple variable declaration (no sizes) *)
       | true, [] -> [%pla {|let mut <#name#s>: <#kind#s>|}]
       (* Array declarations (with sizes) *)
       | true, _ ->
          let t_sizes = Pla.map_sep (Pla.string "; ") Pla.string sizes in
          [%pla {|let mut <#name#s>: [<#kind#s>; <#t_sizes#>]|}]
       (* Simple rebinding (no declaration) *)
       | _, _ -> [%pla {|<#name#s>|}])
   | _ -> failwith "CodeRust.printTypeAndName: invalid input"
;;

(** Used to print assignments of a tuple field to a variable *)
let printLhsExpTuple (var : Pla.t) (is_var : bool) (i : int) (e : clhsexp) : Pla.t =
   match e with
   (* Assigning to a simple variable *)
   | CLId (CTSimple typ, name) ->
      let name_ = dot name in
      if is_var
      then (* with declaration *)
         [%pla {|let mut <#name_#>: <#typ#s> = <#var#>.field_<#i#i>;|}]
      else (* with no declaration *)
         [%pla {|<#name_#> = <#var#>.field_<#i#i>;|}]
   | CLId (typ, name) ->
      let tdecl = printTypeAndName is_var typ name in
      [%pla {|<#tdecl#> = <#var#>.field_<#i#i>;|}]
   | CLWild -> Pla.unit
   | _ -> failwith ("printLhsExpTuple: All other cases should be already covered\n" ^ Code.show_clhsexp e)
;;

let splitArray into elems =
   let rec loop current acc count elems =
      match elems with
      | [] -> List.rev (List.rev current :: acc)
      | h :: t when count < into -> loop (h :: current) acc (count + 1) t
      | h :: t -> loop [ h ] (List.rev current :: acc) 0 t
   in
   loop [] [] 0 elems
;;

(** Returns a template to print the expression *)
let rec printExp (params : params) (e : cexp) : Pla.t =
   match e with
   | CEEmpty -> Pla.unit
   | CEFloat (s, _) ->
      (* Convert C-style float literals (1.f) to Rust-style (1.0) *)
      let s =
         if String.length s > 2 && s.[String.length s - 1] = 'f' && s.[String.length s - 2] = '.'
         then String.sub s 0 (String.length s - 1) ^ "0"
         else if String.contains s '.' || String.contains s 'e' || String.contains s 'E'
         then s
         else s ^ ".0"
      in
      Pla.string s
   | CEInt n ->
      (* Parenthesize if it has a unary minus *)
      if n < 0 then Pla.parenthesize (Pla.int n) else Pla.int n
   | CEBool v -> Pla.string (if v then "true" else "false")
   | CEString s -> Pla.string_quoted s
   | CEArray (elems, _) ->
      let elems = splitArray 50 elems in
      let telems =
         Pla.map_sep Pla.comma (fun elems -> Pla.append (Pla.map_sep Pla.comma (printExp params) elems) Pla.newline) elems
      in
      [%pla {|[<#telems#>]|}]
   | CECall (name, args, _) ->
      (* Special case: wrap_array is not needed in Rust, just use the argument directly *)
      if name = "wrap_array" && List.length args = 1
      then printExp params (List.hd args)
      else if name = "make_array" && List.length args = 2
      then (
         (* Convert make_array(size, value) to [value; size] array literal for fixed-size arrays *)
         match args with
         | [ size_exp; value_exp ] ->
            let size = printExp params size_exp in
            let value = printExp params value_exp in
            [%pla {|[<#value#>; <#size#>]|}]
         | _ -> Pla.string "[]" (* Fallback *))
      else (
         (* Look up the function signature to determine which arguments need &mut *)
         let arg_types = TypeEnv.get_function_sig !type_env name in
         let print_args =
            match arg_types with
            | Some types ->
               (* Zip arguments with their expected types *)
               let is_get_function = String.starts_with ~prefix:"get_" name in
               List.map2
                  (fun arg arg_type ->
                      match arg_type with
                      | Ref _ ->
                         (* Parameter expects a reference *)
                         let te = printExp params arg in
                         (* Use & for get functions (immutable), &mut for others (mutable) *)
                         if is_get_function then [%pla {|&<#te#>|}] else [%pla {|&mut <#te#>|}]
                      | Var _ ->
                         (* Parameter expects a value, print as-is *)
                         printExp params arg)
                  args
                  types
            | None ->
               (* Function signature not found, print arguments as-is *)
               List.map (printExp params) args
         in
         let targs = Pla.map_sep Pla.comma (fun x -> x) print_args in
         [%pla {|<#name#s>(<#targs#>)|}])
   | CEUnOp (op, e, _) ->
      let te = printExp params e in
      [%pla {|(<#op#s> <#te#>)|}]
   | CEOp (op, elems, _) ->
      let sop = [%pla {| <#op#s> |}] in
      let telems = Pla.map_sep sop (printExp params) elems in
      [%pla {|(<#telems#>)|}]
   | CEVar (name, _) -> Pla.string name
   | CEIndex (e, index, _) ->
      let index = printExp params index in
      let e = printExp params e in
      [%pla {|<#e#>[<#index#> as usize]|}]
   | CEIf (cond, then_, else_, _) ->
      let tcond = printExp params cond in
      let tthen = printExp params then_ in
      let telse = printExp params else_ in
      [%pla {|if <#tcond#> { <#tthen#> } else { <#telse#> }|}]
   | CETuple (elems, typ) ->
      let telems = Pla.map_sep Pla.comma (printRustField params) elems in
      let tname = printTypeDescr typ in
      [%pla {|<#tname#> { <#telems#> }|}]
   | CEAccess (((CEVar _ | CEAccess _) as e), n) ->
      let e = printExp params e in
      [%pla {|<#e#>.<#n#s>|}]
   | CEAccess (e, n) ->
      let e = printExp params e in
      [%pla {|(<#e#>).<#n#s>|}]

(** Used to print the elements of a tuple *)
and printRustField (params : params) ((name : string), (value : cexp)) =
   let tval = printExp params value in
   [%pla {|<#name#s>: <#tval#>|}]

(** Prints lhs values with and without declaration *)
and printLhsExp params (is_var : bool) (e : clhsexp) : Pla.t =
   match e with
   | CLId (typ, name) -> printTypeAndName is_var typ name
   (* if it was an '_' do not print anything *)
   | CLWild -> Pla.unit
   | CLIndex (CTSimple typ, [ name ], index) when is_var ->
      let index = printExp params index in
      [%pla {|let mut <#name#s>: [<#typ#s>; <#index#>]|}]
   | CLIndex (typ, name, _) when is_var ->
      let name = dot name in
      let typ, sizes = simplifyArray typ in
      let sizes_t = Pla.map_join (fun i -> [%pla {|[<#i#s>]|}]) sizes in
      [%pla {|let mut <#name#>: [<#typ#s>; <#sizes_t#>]|}]
   | CLIndex (CTSimple _, [ name ], index) ->
      let index = printExp params index in
      [%pla {|<#name#s>[<#index#> as usize]|}]
   | _ -> failwith "uncovered case"
;;

(** Used to print assignments to an array element *)
let printArrayBinding params (var : string list) (i : int) (e : cexp) : Pla.t =
   let te = printExp params e in
   let var = dot var in
   [%pla {|<#var#>[<#i#i>] = <#te#>; |}]
;;

(* Check if a variable is assigned to in a statement *)
let rec isVarAssigned (var_name : string) (stmt : cstmt) : bool =
   match stmt with
   | CSBind (CLId (_, [ name ]), _) when name = var_name -> true
   | CSBind (CLId (_, _), _) -> false
   | CSBind _ -> false
   | CSBlock stmts -> List.exists (isVarAssigned var_name) stmts
   | CSIf (_, then_, Some else_) -> isVarAssigned var_name then_ || isVarAssigned var_name else_
   | CSIf (_, then_, None) -> isVarAssigned var_name then_
   | CSWhile (_, body) -> isVarAssigned var_name body
   | CSSwitch (_, cases, def_opt) ->
      List.exists (fun (_, body) -> isVarAssigned var_name body) cases
      ||
      (match def_opt with
       | Some def -> isVarAssigned var_name def
       | None -> false)
   | _ -> false
;;

let printFunArg (body_opt : cstmt option) (ntype, name) : Pla.t =
   let needs_mut =
      match body_opt with
      | Some body -> isVarAssigned name body
      | None -> false
   in
   match ntype with
   | Var typ ->
      let tdescr = printTypeDescr typ in
      if needs_mut then [%pla {|mut <#name#s>: <#tdescr#>|}] else [%pla {|<#name#s>: <#tdescr#>|}]
   | Ref (CTArray (typ, size)) ->
      let tdescr = printTypeDescr typ in
      [%pla {|<#name#s>: &mut [<#tdescr#>; <#size#i>]|}]
   | Ref typ ->
      let tdescr = printTypeDescr typ in
      [%pla {|<#name#s>: &mut <#tdescr#>|}]
;;

let rec printSwitchStmt params e cases def =
   let e_t = printExp params e in
   let cases_t =
      Pla.map_sep_all
         Pla.newline
         (fun (v, stmt) ->
             let v_t = printExp params v in
             let stmt_t = CCOpt.get_or ~default:Pla.unit (printStmt params stmt) in
             [%pla {|<#v_t#> => {<#stmt_t#+>}|}])
         cases
   in
   let def_t =
      match def with
      | None ->
         (* Rust requires exhaustive pattern matching, so add empty default case *)
         [%pla {|_ => {}|}]
      | Some s ->
         (match printStmt params s with
          | None -> [%pla {|_ => {}|}]
          | Some s -> [%pla {|_ => {<#s#+>}|}])
   in
   Some [%pla {|match <#e_t#> {<#cases_t#+> <#def_t#><#>}|}]

(** Print a statement *)
and printStmt (params : params) (stmt : cstmt) : Pla.t option =
   match stmt with
   (* Strange case '_' *)
   | CSVar (CLWild, None) -> None
   (* Prints let mut x: Type = Type::default(); for struct initialization *)
   | CSVar (CLId (typ, name), None) ->
      let tdecl = printTypeAndName true typ name in
      let typ_t = printTypeDescr typ in
      Some [%pla {|<#tdecl#> = <#typ_t#>::default();|}]
   | CSVar ((CLIndex _ as lhs), None) ->
      let tlhs = printLhsExp params true lhs in
      Some [%pla {|<#tlhs#>;|}]
   (* Prints let mut x: type = value; *)
   | CSVar (CLId (typ, name), Some value) ->
      let te = printExp params value in
      let tdecl = printTypeAndName true typ name in
      Some [%pla {|<#tdecl#> = <#te#>;|}]
   (* All other cases of assigning tuples will be wrong *)
   | CSVar (CLTuple _, None) -> failwith "CodeRust.printStmt: invalid tuple assign"
   | CSVar (_, _) -> failwith "printStmt: in rust code generation there should not be initializations"
   (* Prints _ = ... *)
   | CSBind (CLWild, CECall (set_fn, [ array_exp; index_exp; CECall (get_fn, [ get_array_exp; get_index_exp ], _) ], _))
      when (set_fn = "set_i32" || set_fn = "set_f32" || set_fn = "set_bool")
        && (get_fn = "get_i32" || get_fn = "get_f32" || get_fn = "get_bool")
        && array_exp = get_array_exp ->
      (* Pattern: _ = set(array, idx, get(array, other_idx))
         Convert to: array[idx] = array[other_idx] *)
      let array = printExp params array_exp in
      let idx = printExp params index_exp in
      let other_idx = printExp params get_index_exp in
      Some [%pla {|<#array#>[<#idx#> as usize] = <#array#>[<#other_idx#> as usize];|}]
   | CSBind (CLWild, value) ->
      let te = printExp params value in
      Some [%pla {|<#te#>;|}]
   (* Print (x, y, z) = ... *)
   | CSBind (CLTuple elems, ((CEVar _ | CEAccess _) as rhs)) ->
      let rhs = printExp params rhs in
      let t = List.mapi (printLhsExpTuple rhs false) elems |> Pla.join in
      Some t
   (* All other cases of assigning tuples will be wrong *)
   | CSBind (CLTuple _, _) -> failwith "CodeRust.printStmt: invalid tuple assign"
   (* Prints x = [ ... ] *)
   | CSBind (CLId (_, name), CEArray (elems, _)) ->
      let t = List.mapi (printArrayBinding params name) elems |> Pla.join in
      Some t
   (* Prints x = ... *)
   | CSBind (CLId (_, name), value) ->
      let te = printExp params value in
      let name = dot name in
      Some [%pla {|<#name#> = <#te#>;|}]
   | CSBind (CLIndex (_, name, index), value) ->
      let te = printExp params value in
      let name = dot name in
      let index = printExp params index in
      Some [%pla {|<#name#>[<#index#> as usize] = <#te#>;|}]
   (* Prints const x: type = ... *)
   | CSConst (CLId (typ, name), ((CEInt _ | CEFloat _ | CEBool _ | CEArray _) as value)) ->
      let name = dot name in
      let typ_descr = printTypeDescr typ in
      let te = printExp params value in
      Some [%pla {|const <#name#>: <#typ_descr#> = <#te#>;|}]
   (* All other cases should be errors *)
   | CSConst _ -> failwith "printStmt: invalid constant declaration"
   (* Function declarations containing more than one statement *)
   | CSFunction (ntype, name, args, (CSBlock _ as body), _) ->
      let ret = printTypeDescr ntype in
      let targs = Pla.map_sep Pla.commaspace (printFunArg (Some body)) args in
      let tbody = CCOpt.get_or ~default:Pla.semi (printStmt params body) in
      Some [%pla {|pub fn <#name#s>(<#targs#>) -> <#ret#> <#tbody#><#>|}]
   (* Function declarations containing a single return *)
   | CSFunction (ntype, name, args, (CSReturn _ as body), _) ->
      let ret = printTypeDescr ntype in
      let targs = Pla.map_sep Pla.commaspace (printFunArg (Some body)) args in
      let tbody = CCOpt.get_or ~default:Pla.unit (printStmt params body) in
      Some [%pla {|pub fn <#name#s>(<#targs#>) -> <#ret#> {<#tbody#+><#>}|}]
   (* Function declarations containing a single statement *)
   | CSFunction (ntype, name, args, body, _) ->
      let ret = printTypeDescr ntype in
      let targs = Pla.map_sep Pla.commaspace (printFunArg (Some body)) args in
      let tbody = CCOpt.get_or ~default:Pla.unit (printStmt params body) in
      Some [%pla {|pub fn <#name#s>(<#targs#>) -> <#ret#> {<#tbody#+><#>}|}]
   (* Prints return x *)
   | CSReturn e1 ->
      (match e1 with
       | CEEmpty -> Some [%pla {|return;|}]
       | _ ->
          let te = printExp params e1 in
          Some [%pla {|return <#te#>;|}])
   (* Printf while(cond) ... *)
   | CSWhile (cond, body) ->
      let tcond = printExp params cond in
      let tcond = if isSimple cond then tcond else tcond in
      let tbody = CCOpt.get_or ~default:Pla.semi (wrapStmtIfNotBlock params body) in
      Some [%pla {|while <#tcond#> <#tbody#>|}]
   (* Prints a block of statements*)
   | CSBlock elems ->
      let telems = printStmtList params elems in
      Some [%pla {|{<#telems#+>}|}]
   (* If-statement without an else*)
   | CSIf (cond, then_, None) ->
      let tcond = printExp params cond in
      let tthen = CCOpt.get_or ~default:Pla.semi (wrapStmtIfNotBlock params then_) in
      Some [%pla {|if <#tcond#> <#tthen#>|}]
   (* If-statement with else*)
   | CSIf (cond, then_, Some else_) ->
      let tcond = printExp params cond in
      let tthen = CCOpt.get_or ~default:Pla.semi (wrapStmtIfNotBlock params then_) in
      let telse = CCOpt.get_or ~default:Pla.semi (wrapStmtIfNotBlock params else_) in
      Some [%pla {|if <#tcond#> <#tthen#> else <#telse#>|}]
   (* Type declaration *)
   | CSType (name, members, _) ->
      let tmembers =
         Pla.map_sep_all
            Pla.newline
            (fun (typ, name) ->
                let tmember = printTypeAndName false typ [ name ] in
                let typ_t = printTypeDescr typ in
                [%pla {|pub <#name#s>: <#typ_t#>,|}])
            members
      in
      (* Check if struct has large arrays that need custom Default implementation *)
      let has_large_array = structHasLargeArray members in
      if has_large_array
      then (
         (* Only derive Clone, implement Default manually *)
         let struct_def = [%pla {|#[derive(Clone)]<#>pub struct <#name#s> {<#tmembers#+>}<#>|}] in
         let default_impl = printCustomDefault name members in
         Some (Pla.append struct_def [%pla {|<#><#><#default_impl#>|}]))
      else (* Derive both Clone and Default *)
         Some [%pla {|#[derive(Clone, Default)]<#>pub struct <#name#s> {<#tmembers#+>}<#>|}]
   (* Type declaration aliases *)
   | CSAlias (t1, t2) ->
      (* In Rust, we swap the order: create an alias (t2) that points to the base type (t1) *)
      let tdescr = printTypeDescr t2 in
      Some [%pla {|pub type <#tdescr#> = <#t1#s>;|}]
   (* External function definitions *)
   | CSExtFunc (ntype, name, args) ->
      let ret = printTypeDescr ntype in
      let targs = Pla.map_sep Pla.commaspace (printFunArg None) args in
      Some [%pla {|extern "C" {<#>    pub fn <#name#s>(<#targs#>) -> <#ret#>;<#>}|}]
   | CSEmpty -> None
   | CSSwitch (e, cases, def) -> printSwitchStmt params e cases def

and printStmtList (params : params) (stmts : cstmt list) : Pla.t =
   (* Prints the statements and removes all elements that are None *)
   let tstmts = CCList.filter_map (printStmt params) stmts in
   Pla.map_sep_all Pla.newline (fun a -> a) tstmts

and wrapStmtIfNotBlock params stmt =
   match stmt with
   | CSBlock _ -> printStmt params stmt
   | _ ->
      (match printStmt params stmt with
       | Some t -> Some [%pla {|{<#t#+><#>}|}]
       | _ -> None)
;;

(** Extracts the base filename without path and extension *)
let getBaseFilename (path : string) : string =
   let basename = Filename.basename path in
   try Filename.chop_extension basename with
   | Invalid_argument _ -> basename
;;

(** Converts a name to snake_case *)
let toSnakeCase (name : string) : string =
   let result = ref "" in
   let len = String.length name in
   for i = 0 to len - 1 do
      let c = name.[i] in
      if c >= 'A' && c <= 'Z'
      then (
         if i > 0 && name.[i - 1] <> '_' then result := !result ^ "_";
         result := !result ^ String.make 1 (Char.lowercase_ascii c))
      else result := !result ^ String.make 1 c
   done;
   !result
;;

(** Strips module prefix from a function name if it matches *)
let stripModulePrefix (module_name : string) (func_name : string) : string =
   let prefix = module_name ^ "_" in
   if String.length func_name > String.length prefix && String.sub func_name 0 (String.length prefix) = prefix
   then String.sub func_name (String.length prefix) (String.length func_name - String.length prefix)
   else func_name
;;

(** Transforms function names in expressions *)
let rec transformExpNames (params : params) (strip_prefix : bool) (module_name : string) (exp : Code.cexp) : Code.cexp =
   match exp with
   | CECall (name, args, attr) when strip_prefix ->
      let stripped = stripModulePrefix module_name name in
      let snake_case = toSnakeCase stripped in
      (* Apply keyword replacement *)
      let new_name = Replacements.getKeyword params.repl snake_case in
      let new_args = List.map (transformExpNames params strip_prefix module_name) args in
      CECall (new_name, new_args, attr)
   | CEUnOp (op, e, attr) ->
      let new_e = transformExpNames params strip_prefix module_name e in
      CEUnOp (op, new_e, attr)
   | CEOp (op, elems, attr) ->
      let new_elems = List.map (transformExpNames params strip_prefix module_name) elems in
      CEOp (op, new_elems, attr)
   | CEArray (elems, attr) ->
      let new_elems = List.map (transformExpNames params strip_prefix module_name) elems in
      CEArray (new_elems, attr)
   | CEIndex (e, idx, attr) ->
      let new_e = transformExpNames params strip_prefix module_name e in
      let new_idx = transformExpNames params strip_prefix module_name idx in
      CEIndex (new_e, new_idx, attr)
   | CETuple (elems, attr) ->
      let new_elems = List.map (fun (name, e) -> name, transformExpNames params strip_prefix module_name e) elems in
      CETuple (new_elems, attr)
   | other -> other
;;

(** Collects all function names and detects collisions with auto-generated _init constructors *)
let rec collectFunctionNames (module_name : string) (repl : Replacements.t) (stmt : Code.cstmt) : (string * string) list
   =
   match stmt with
   | CSFunction (_, name, _, body, _) ->
      let stripped = stripModulePrefix module_name name in
      let snake_case = toSnakeCase stripped in
      let after_keyword = Replacements.getKeyword repl snake_case in
      (name, after_keyword) :: collectFunctionNames module_name repl body
   | CSBlock stmts -> List.concat_map (collectFunctionNames module_name repl) stmts
   | CSIf (_, then_, else_opt) ->
      let then_names = collectFunctionNames module_name repl then_ in
      let else_names = CCOpt.map_or ~default:[] (collectFunctionNames module_name repl) else_opt in
      then_names @ else_names
   | CSWhile (_, body) -> collectFunctionNames module_name repl body
   | _ -> []
;;

(** Builds a renaming map for auto-generated constructors that would collide with user functions *)
let buildRenamingMap (module_name : string) (repl : Replacements.t) (stmts : Code.cstmt list)
   : (string, string) Hashtbl.t
   =
   let all_names = List.concat_map (collectFunctionNames module_name repl) stmts in
   let renaming_map = Hashtbl.create 16 in
   (* Collect all user function names that end with _init after conversion *)
   let user_init_names = Hashtbl.create 16 in
   List.iter
      (fun (_, converted) ->
          if String.ends_with ~suffix:"_init" converted then Hashtbl.replace user_init_names converted ())
      all_names;
   (* For each base function, check if its auto-generated _init constructor would collide *)
   List.iter
      (fun (original, converted) ->
          if not (String.ends_with ~suffix:"_init" converted)
          then (
             let constructor_name = converted ^ "_init" in
             (* If a user function already uses this name, rename the constructor *)
             if Hashtbl.mem user_init_names constructor_name
             then Hashtbl.replace renaming_map (original ^ "_init") (constructor_name ^ "_constructor")))
      all_names;
   renaming_map
;;

(** Transforms function names in statements based on whether we need a module wrapper *)
let rec transformStmtNames
      (params : params)
      (renaming_map : (string, string) Hashtbl.t)
      (strip_prefix : bool)
      (module_name : string)
      (stmt : Code.cstmt)
   : Code.cstmt
   =
   match stmt with
   | CSFunction (ntype, name, args, body, attr) when strip_prefix ->
      let stripped = stripModulePrefix module_name name in
      let snake_case = toSnakeCase stripped in
      let after_keyword = Replacements.getKeyword params.repl snake_case in
      (* Check if this function needs renaming due to collision *)
      let new_name =
         match Hashtbl.find_opt renaming_map name with
         | Some renamed -> renamed
         | None -> after_keyword
      in
      CSFunction (ntype, new_name, args, transformStmtNames params renaming_map strip_prefix module_name body, attr)
   | CSBlock stmts -> CSBlock (List.map (transformStmtNames params renaming_map strip_prefix module_name) stmts)
   | CSIf (cond, then_, else_opt) ->
      let new_cond = transformExpNames params strip_prefix module_name cond in
      let new_then = transformStmtNames params renaming_map strip_prefix module_name then_ in
      let new_else = CCOpt.map (transformStmtNames params renaming_map strip_prefix module_name) else_opt in
      CSIf (new_cond, new_then, new_else)
   | CSWhile (cond, body) ->
      let new_cond = transformExpNames params strip_prefix module_name cond in
      let new_body = transformStmtNames params renaming_map strip_prefix module_name body in
      CSWhile (new_cond, new_body)
   | CSBind (lhs, rhs) ->
      let new_rhs = transformExpNames params strip_prefix module_name rhs in
      CSBind (lhs, new_rhs)
   | CSReturn e ->
      let new_e = transformExpNames params strip_prefix module_name e in
      CSReturn new_e
   | CSVar (lhs, Some rhs) ->
      let new_rhs = transformExpNames params strip_prefix module_name rhs in
      CSVar (lhs, Some new_rhs)
   | other -> other
;;

(** Generates the .rs file contents for the given parsed files *)
let print (params : params) (stmts : Code.cstmt list) : (Pla.t * FileKind.t) list =
   let module_name = params.module_name in
   let output_base = toSnakeCase (getBaseFilename params.output) in
   let module_name_snake = toSnakeCase module_name in
   (* Check if output filename matches module name *)
   let names_match = output_base = module_name_snake in
   (* Build renaming map to avoid collisions with _init constructors *)
   let renaming_map = buildRenamingMap module_name params.repl stmts in
   (* Always strip prefix and convert to snake_case for idiomatic Rust *)
   let transformed_stmts = List.map (transformStmtNames params renaming_map true module_name) stmts in
   (* Build type environment from transformed statements for proper &mut reference handling *)
   type_env := TypeEnv.create ();
   TypeEnv.build_from_stmts !type_env transformed_stmts;
   (* Register runtime helper function signatures for proper array reference handling *)
   TypeEnv.add_function
      !type_env
      "set_f32"
      [ Code.Ref (Code.CTSimple "f32"), "a"; Code.Var (Code.CTSimple "i32"), "i"; Code.Var (Code.CTSimple "f32"), "v" ];
   TypeEnv.add_function !type_env "get_f32" [ Code.Ref (Code.CTSimple "f32"), "a"; Code.Var (Code.CTSimple "i32"), "i" ];
   TypeEnv.add_function
      !type_env
      "set_i32"
      [ Code.Ref (Code.CTSimple "i32"), "a"; Code.Var (Code.CTSimple "i32"), "i"; Code.Var (Code.CTSimple "i32"), "v" ];
   TypeEnv.add_function !type_env "get_i32" [ Code.Ref (Code.CTSimple "i32"), "a"; Code.Var (Code.CTSimple "i32"), "i" ];
   TypeEnv.add_function
      !type_env
      "set_bool"
      [ Code.Ref (Code.CTSimple "bool"), "a"; Code.Var (Code.CTSimple "i32"), "i"; Code.Var (Code.CTSimple "bool"), "v" ];
   TypeEnv.add_function
      !type_env
      "get_bool"
      [ Code.Ref (Code.CTSimple "bool"), "a"; Code.Var (Code.CTSimple "i32"), "i" ];
   let code = printStmtList params transformed_stmts in
   (* Add compiler directives to suppress common warnings in generated code *)
   let directives =
      [%pla
         {|#![allow(unused)]
#![allow(non_snake_case)]
#![allow(non_upper_case_globals)]
#![allow(non_camel_case_types)]
#![allow(dead_code)]

|}]
   in
   (* Use runtime helper functions from Templates module *)
   let helpers = Templates.runtime in
   (* Wrap in module if names don't match *)
   let final_code =
      if names_match
      then Pla.append (Pla.append directives helpers) code
      else Pla.append directives [%pla {|pub mod <#module_name_snake#s> {<#helpers#><#code#+><#>}|}]
   in
   [ final_code, FileKind.ExtOnly "rs" ]
;;
