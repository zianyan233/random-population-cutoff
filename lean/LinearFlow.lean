import Layered

/-! Application of the finite-alternative bound for fair flows (an explicit
hypothesis). All trajectories use one common accepted word. -/

noncomputable section
open scoped Classical
open Finset
namespace Cutoff.Network
variable {Q V C : Type} [Fintype C] {n : ℕ}

abbrev MatrixCap (V : Type) := V → V → Option ℕ

structure Machine (Q V : Type) where
  initial : Q
  final : Q → Prop
  move : Q → MatrixCap V → Q → Prop
  unit : ∀ i m j, move i m j → ∀ x y k, m x y = some k → k ≤ 1

namespace Machine
variable (M : Machine Q V) (src : C → V) (z : V)

def Accepts (w : Word V n) : Prop :=
  ∃ f : Fin (n+1) → Q, f 0 = M.initial ∧ M.final (f (Fin.last n)) ∧
    ∀ i : Fin n, M.move (f i.castSucc) (w i) (f i.succ)

def Fair (m : ℕ) : Prop :=
  ∃ (n : ℕ) (w : Word V n), M.Accepts w ∧ Word.Carries w src z m 1

def Demand (q : C → ℕ) : Prop :=
  ∃ (n : ℕ) (w : Word V n), M.Accepts w ∧
    ∃ p : (c : C) → Fin (q c) → Path V n,
      (∀ c i, p c i 0 = src c ∧ p c i (Fin.last n) = z) ∧
      ∀ e k, Word.cap w e = some k →
        ∑ c, ∑ i, (if Word.uses (p c i) e then (1 : ℤ) else 0) ≤ k

theorem trim {m : ℕ} (witness : M.Fair src z m) (q : C → ℕ) (h : ∀ c, q c ≤ m) :
    M.Demand src z q := by
  obtain ⟨d,w,a,p,b,r⟩ := witness
  let inc (c : C) (i : Fin (q c)) : Fin m := ⟨i.val,lt_of_lt_of_le i.isLt (h c)⟩
  refine ⟨d,w,a,fun c i => p (c,inc c i),fun c i => b _,?_⟩
  intro e k edge
  have u := r e k edge
  rw [Fintype.sum_prod_type,Nat.cast_one,one_mul] at u
  apply le_trans _ u
  apply sum_le_sum
  intro c _
  let g := fun j => if Word.uses (p (c,j)) e then (1:ℤ) else 0
  have inj : Function.Injective (inc c) := fun _ _ x => Fin.ext (congrArg (fun j : Fin m => j.val) x)
  change ∑ i, g (inc c i) ≤ ∑ j, g j
  rw [←sum_image inj.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => by unfold g;split <;> simp)

end Machine

/-- The regular-language finite-alternative theorem specialized to
unit or infinite capacities, one fresh sink and a loose size bound.
This is an explicit external input to pumping. -/
def RegularBound : Prop :=
  ∀ {Q V C : Type} [Fintype Q] [Fintype V] [Fintype C] [Nonempty C]
    (s : ℕ) (M : Machine Q V) (src : C → V) (z : V),
    1 ≤ s → Fintype.card V ≤ s+1 → Fintype.card Q ≤ Size.labels s →
    Function.Injective src → (∀ c, src c ≠ z) →
    (∃ b, ∀ m, M.Fair src z m → m ≤ b) →
    ∀ m, M.Fair src z m → m ≤ Size.pump s

theorem pump [Fintype Q] [Fintype V] [Nonempty C]
    (external : RegularBound) {s K B : ℕ}
    (M : Machine Q V) (src : C → V) (z : V)
    (sp : 1 ≤ s) (kp : 1 ≤ K) (bp : 1 ≤ B)
    (v : Fintype.card V ≤ s+1) (l : Fintype.card Q ≤ Size.labels s)
    (inj : Function.Injective src) (sep : ∀ c, src c ≠ z)
    (w : Word V n) (a : M.Accepts w)
    (big : Word.Carries w src z (B * Size.ratio s K) (s^2 * B)) :
    ∀ q, M.Demand src z q := by
  have high : M.Fair src z (Size.budget s + 1) := by
    exact ⟨n,w,a,Word.reduce w src z sep (Nat.mul_pos (Nat.pow_pos sp) bp)
      (Nat.mul_pos bp (Size.ratio_pos s K kp)) (Size.thin kp) big⟩
  have unbounded : ¬ ∃ b, ∀ m, M.Fair src z m → m ≤ b := by
    intro bounded
    have u := (external s M src z sp v l inj sep bounded _ high).trans (Size.pump_le s sp)
    omega
  intro q
  push Not at unbounded
  obtain ⟨m,f,r⟩ := unbounded (∑ c, q c)
  apply M.trim src z f q
  intro c
  exact le_trans (single_le_sum (f:=q) (fun _ _ => Nat.zero_le _) (mem_univ c)) r.le

end Cutoff.Network
end
#print axioms Cutoff.Network.Machine.trim
#print axioms Cutoff.Network.pump
