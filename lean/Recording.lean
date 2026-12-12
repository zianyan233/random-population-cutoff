import LinearFlow
import Mathlib.Data.Fintype.EquivFin

/-! Move-by-move and whole-word descriptions of finite transfers. -/
noncomputable section
open scoped Classical
open Finset
namespace Cutoff.Network
variable {Q V T C : Type} [Fintype T]

def Load (H : ℕ) (m : MatrixCap V) (x y : T → V) : Prop :=
  ∀ u v k, m u v = some k →
    (∑ t, if x t = u ∧ y t = v then (1:ℤ) else 0) ≤ (H:ℤ) * k

namespace Machine

variable (M : Machine Q V) (T : Type) [Fintype T] (H : ℕ) (z : V)

inductive Travel : Q → (T → V) → Prop
  | done {p} (h : M.final p) : Travel p (fun _ => z)
  | step {p x a q y} (ok : M.move p a q) (allow : Load H a x y)
      (rest : Travel q y) : Travel p x

variable {T}

def Record (p : Q) (x : T → V) : Prop :=
  ∃ (n : ℕ) (w : Word V n) (f : Fin (n+1) → Q) (g : Fin (n+1) → T → V),
    f 0 = p ∧ g 0 = x ∧ M.final (f (Fin.last n)) ∧ g (Fin.last n) = (fun _ => z) ∧
    ∀ i : Fin n, M.move (f i.castSucc) (w i) (f i.succ) ∧ Load H (w i) (g i.castSucc) (g i.succ)

variable {M H z}

theorem record {p : Q} {x : T → V} (t : M.Travel T H z p x) : M.Record H z p x := by
  induction t with
  | @done p h =>
    exact ⟨0,Fin.elim0,fun _ => p,fun _ _ => z,rfl,rfl,h,rfl,fun i => Fin.elim0 i⟩
  | @step p x a q y ok allow _ ih =>
    obtain ⟨n,w,f,g,r,s,u,v,m⟩ := ih
    refine ⟨n+1,Fin.cons a w, Fin.cons p f, Fin.cons x g, by simp, by simp, ?_, ?_, ?_⟩
    · rw [←Fin.succ_last,Fin.cons_succ];exact u
    · rw [←Fin.succ_last,Fin.cons_succ];exact v
    intro i
    cases i using Fin.cases with
    | zero => simpa [r,s] using And.intro ok allow
    | succ i => simpa using m i

theorem replay {n : ℕ} (w : Word V n) (f : Fin (n+1) → Q) (g : Fin (n+1) → T → V)
    (fend : M.final (f (Fin.last n))) (gend : g (Fin.last n) = (fun _ => z))
    (walk : ∀ i : Fin n, M.move (f i.castSucc) (w i) (f i.succ) ∧
      Load H (w i) (g i.castSucc) (g i.succ)) :
    M.Travel T H z (f 0) (g 0) := by
  induction n with
  | zero =>
    have eq : Fin.last 0 = 0 := rfl
    rw [eq] at gend fend; rw [gend]
    exact .done fend
  | succ n ih =>
    have first := walk 0
    simp only [Fin.castSucc_zero] at first
    apply Travel.step first.1 first.2
    exact ih (fun i => w i.succ) (fun i => f i.succ) (fun i => g i.succ)
      (by simpa using fend) (by simpa using gend) (fun i => by simpa using walk i.succ)

variable [Fintype C]

theorem write {src : C → V} {m : ℕ} (trip : M.Travel (C × Fin m) H z M.initial
    (fun t => src t.1)) :
    ∃ (n : ℕ) (w : Word V n), M.Accepts w ∧ Word.Carries w src z m H := by
  obtain ⟨n,w,f,g,r,s,u,v,moves⟩ := record trip
  refine ⟨n,w,⟨f,r,u,fun i => (moves i).1⟩,fun t i => g i t,?_,?_⟩
  · exact fun t => ⟨congrFun s t,congrFun v t⟩
  · intro e k edge
    apply le_trans _ ((moves e.1).2 e.2.1 e.2.2 k edge)
    apply le_of_eq;apply sum_congr rfl
    intro t _
    by_cases h : g e.1.castSucc t = e.2.1 ∧ g e.1.succ t = e.2.2 <;> simp [Word.uses,h]

theorem read_inject {src : C → V} {m : ℕ} (fair : M.Fair src z m) (i : T → C × Fin m)
    (inj : Function.Injective i) :
    M.Travel T 1 z M.initial (fun t => src (i t).1) := by
  obtain ⟨n,w,⟨f,r,u,b⟩,p,v,k⟩ := fair
  let g := fun j t => p (i t) j
  have he : g (Fin.last n) = fun _ => z := funext (fun t => (v (i t)).2)
  have start : g 0 = fun t => src (i t).1 := funext (fun t => (v (i t)).1)
  rw [← start,← r]
  refine replay w f g u he (fun j => ⟨b j,?_⟩)
  intro x y l conn
  let e : Edge V n := (j,x,y)
  let val := fun t => if Word.uses (p t) e then (1:ℤ) else 0
  apply le_trans _ (k e l conn)
  apply le_trans (b := ∑ t, val (i t))
  · apply le_of_eq;apply sum_congr rfl
    intro t _
    by_cases h : p (i t) j.castSucc = x ∧ p (i t) j.succ = y <;> simp [val,e,g,Word.uses,h]
  change ∑ t, val (i t) ≤ ∑ t, val t
  rw [← sum_image inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun t _ _ => by unfold val;split <;> simp)

end Machine
end Cutoff.Network
end
#print axioms Cutoff.Network.Machine.record
#print axioms Cutoff.Network.Machine.replay
#print axioms Cutoff.Network.Machine.write
#print axioms Cutoff.Network.Machine.read_inject

