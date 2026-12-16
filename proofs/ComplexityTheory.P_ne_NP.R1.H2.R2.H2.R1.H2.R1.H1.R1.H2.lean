import OMAReductions.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H1_R1

/-! Symmetric ping-pong FinTM2 proof for vertex-clause polynomial-time computability. -/

-- Credit: @eereer

namespace OMA.PingPongVertexClauses

open Turing ComplexityTheory BitstringEncoding

private abbrev Stmt := TM2.Stmt (fun _ : Fin 3 => Bool) (Bool × Bool) (Option Bool)

private def src (d : Bool) : Fin 3 := bif d then 1 else 0
private def dst (d : Bool) : Fin 3 := bif d then 0 else 1

private def pushBit (b : Bool) (next : Stmt) : Stmt :=
  .push 2 (fun _ => false) (.push 2 (fun _ => b) (.push 2 (fun _ => true) next))

private def prog : Bool × Bool → Stmt
  | (d, false) =>
    .pop (src d) (fun _ o => o) <| .branch Option.isSome
      (pushBit false <| pushBit true <| pushBit true <| .load (fun _ => none) <| .goto fun _ => (d, true))
      .halt
  | (d, true) =>
    .pop (src d) (fun _ o => o) <| .branch Option.isSome
      (.push (dst d) (fun _ => true) <| pushBit true <| .load (fun _ => none) <| .goto fun _ => (d, true))
      (.goto fun _ => (!d, false))

private abbrev M : FinTM2 :=
  { K := Fin 3
    k₀ := 0
    k₁ := 2
    Γ := fun _ => Bool
    Λ := Bool × Bool
    main := (false, false)
    σ := Option Bool
    initialState := none
    m := prog }

private def tapes (d : Bool) (a b o : List Bool) (i : Fin 3) :=
  if i = src d then a else if i = dst d then b else o

private def cfg (q : Option (Bool × Bool)) (d : Bool) (a b o : List Bool) : M.Cfg :=
  ⟨q, none, tapes d a b o⟩

private def haltCfg (o : List Bool) : M.Cfg :=
  cfg none false [] [] o

private lemma enc_cons (x : List Bool) (b : Bool) :
    bitEncode (b :: x) = true :: b :: false :: bitEncode x := rfl

private lemma start_step (d v : Bool) (a x : List Bool) :
    M.step (cfg (some (d, false)) d (v :: a) [] (bitEncode x)) =
      some (cfg (some (d, true)) d a [] (bitEncode (true :: true :: false :: x))) := by
  show some (TM2.stepAux (prog (d, false)) none (tapes d (v :: a) [] (bitEncode x))) = _
  cases d <;> (simp [prog, pushBit, TM2.stepAux, tapes, cfg, src, dst, enc_cons]; congr 2; funext i; fin_cases i <;> rfl)

private lemma start_end (d : Bool) (o : List Bool) :
    M.step (cfg (some (d, false)) d [] [] o) = some (haltCfg o) := by
  show some (TM2.stepAux (prog (d, false)) none (tapes d [] [] o)) = _
  cases d <;> (simp [prog, TM2.stepAux, tapes, cfg, haltCfg, src]; congr 2; funext i; fin_cases i <;> rfl)

private lemma copy_step (d v : Bool) (a b x : List Bool) :
    M.step (cfg (some (d, true)) d (v :: a) b (bitEncode x)) =
      some (cfg (some (d, true)) d a (true :: b) (bitEncode (true :: x))) := by
  show some (TM2.stepAux (prog (d, true)) none (tapes d (v :: a) b (bitEncode x))) = _
  cases d <;> (simp [prog, pushBit, TM2.stepAux, tapes, cfg, src, dst, enc_cons]; congr 2; funext i; fin_cases i <;> rfl)

private lemma copy_end (d : Bool) (b o : List Bool) :
    M.step (cfg (some (d, true)) d [] b o) = some (cfg (some (!d, false)) (!d) b [] o) := by
  show some (TM2.stepAux (prog (d, true)) none (tapes d [] b o)) = _
  cases d <;> (simp [prog, TM2.stepAux, tapes, cfg, src, dst]; congr 2; funext i; fin_cases i <;> rfl)

private def ticks (k : ℕ) (s t : M.Cfg) : Prop :=
  (flip bind M.step)^[k] (some s) = some t

private lemma join {i j : ℕ} {s t u : M.Cfg} (h : ticks i s t) (g : ticks j t u) :
    ticks (i + j) s u := by
  unfold ticks at *
  rw [add_comm, Function.iterate_add_apply, h, g]

private lemma single {s t : M.Cfg} (h : M.step s = some t) : ticks 1 s t := h

private lemma copyMarks (d : Bool) (a b x : List Bool) :
    ticks (a.length + 1) (cfg (some (d, true)) d a b (bitEncode x))
      (cfg (some (!d, false)) (!d) (List.replicate a.length true ++ b) []
        (bitEncode (List.replicate a.length true ++ x))) := by
  induction a generalizing b x with
  | nil => exact single (copy_end d b _)
  | cons v a ih =>
    have h := join (single (copy_step d v a b x)) (ih (true :: b) (true :: x))
    have e1 : List.replicate a.length true ++ true :: b = List.replicate (a.length + 1) true ++ b := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    have e2 : List.replicate a.length true ++ true :: x = List.replicate (a.length + 1) true ++ x := by
      rw [List.replicate_succ', List.append_assoc]; rfl
    rw [e1, e2] at h
    rw [List.length_cons, show a.length + 1 + 1 = 1 + (a.length + 1) by omega]
    exact h

private def T : ℕ → ℕ
  | 0 => 1
  | k + 1 => T k + k + 2

private lemma T_le (k : ℕ) : T k ≤ (k + 1) ^ 2 := by
  induction k with
  | zero => decide
  | succ k ih => simp only [T]; nlinarith

private def lit (i : ℕ) := (true :: List.replicate i true) ++ [false]
private def block (u : ℕ) := lit (1 + 3 * u) ++ lit (2 + 3 * u) ++ lit (3 + 3 * u)
private def stream (n : ℕ) := (List.range n).flatMap fun i => lit (i + 1)

private lemma group_three (n : ℕ) :
    stream (3 * n) = (List.range n).flatMap block := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ, List.range_succ, List.flatMap_append, ← ih]
    simp only [stream, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, block]
    rw [show 1 + 3 * n = 3 * n + 1 by omega, show 2 + 3 * n = 3 * n + 1 + 1 by omega,
      show 3 + 3 * n = 3 * n + 1 + 1 + 1 by omega]

private lemma emit (k : ℕ) (d : Bool) (a x : List Bool) (ha : a.length = k) :
    ticks (T k) (cfg (some (d, false)) d a [] (bitEncode x))
      (haltCfg (bitEncode (stream k ++ x))) := by
  induction k generalizing d a x with
  | zero =>
    obtain rfl : a = [] := List.eq_nil_of_length_eq_zero ha
    exact single (start_end d _)
  | succ k ih =>
    cases a with
    | nil => simp at ha
    | cons v a =>
      simp only [List.length_cons, Nat.succ.injEq] at ha
      have h1 := single (start_step d v a x)
      have h2 := copyMarks d a [] (true :: true :: false :: x)
      have e : List.replicate a.length true ++ true :: true :: false :: x = lit (k + 1) ++ x := by
        subst ha
        have hm : List.replicate (a.length + 2) true = List.replicate a.length true ++ [true, true] := by
          rw [List.replicate_add]; rfl
        change _ = (List.replicate (a.length + 2) true ++ [false]) ++ x
        rw [hm]; simp
      rw [List.append_nil, e] at h2
      have h3 := ih (!d) (List.replicate a.length true) (lit (k + 1) ++ x) (by simp [ha])
      have h := join (join h1 h2) h3
      have hs : stream (k + 1) ++ x = stream k ++ (lit (k + 1) ++ x) := by
        simp [stream, List.range_succ]
      rw [hs, show T (k + 1) = 1 + (a.length + 1) + T k by simp only [T]; omega]
      exact h

private lemma input_size (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih => rw [enc_cons]; simp only [List.length_cons, ih]; omega

private lemma init_eq (x : List Bool) : initList M x = cfg (some (false, false)) false x [] [] := by
  unfold initList cfg
  congr 1
  funext i
  change Fin 3 at i
  fin_cases i <;> rfl

private lemma halt_eq (x : List Bool) : haltList M x = haltCfg x := by
  unfold haltList haltCfg cfg
  congr 1
  funext i
  change Fin 3 at i
  fin_cases i <;> rfl

theorem timed : IsPolyTime (fun x : List Bool => (List.range x.length).flatMap block) := by
  refine ⟨{ tm := M
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := (Polynomial.X + 1) ^ 2
            outputsFun := fun x => ?_ }⟩
  have run := emit (bitEncode x).length false (bitEncode x) [] rfl
  rw [List.append_nil, input_size, group_three] at run
  have io (z : List Bool) : List.map (Equiv.refl Bool).invFun
      ((toEncoding (α := List Bool)).encode z) = bitEncode z := by
    change List.map id (bitEncode z) = _
    exact List.map_id _
  rw [io, io]
  apply Classical.choice
  refine ⟨⟨⟨T (3 * x.length), ?_⟩, ?_⟩⟩
  · rw [init_eq, Option.map_some, halt_eq]
    change ticks _ _ _
    simpa [input_size, show bitEncode ([] : List Bool) = [] from rfl] using run
  · change T (3 * x.length) ≤ ((Polynomial.X + 1) ^ 2 : Polynomial ℕ).eval (bitEncode x).length
    simpa [input_size] using T_le (3 * x.length)

end OMA.PingPongVertexClauses

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_ComplexityTheory_P_ne_NP_R1_H2_R2_H2_R1_H2_R1_H1_R1.H2
  dsimp only
  simp only [List.flatMap_map]
  exact OMA.PingPongVertexClauses.timed
