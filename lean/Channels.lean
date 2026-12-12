import Program
import Recording

noncomputable section
open scoped Classical
open Finset
namespace Cutoff.Network
variable {S T V : Type} [Fintype T] {H : ℕ}

lemma positive_edge {m : MatrixCap V} {x y : T → V} (h : Load H m x y)
    (t : T) : m (x t) (y t) ≠ some 0 := by
  intro no
  have p := h _ _ _ no
  have c : (1:ℤ) ≤ ∑ u, if x u=x t ∧ y u=y t then (1:ℤ) else 0 := by
    have l := single_le_sum (f:=fun u => if x u=x t ∧ y u=y t then (1:ℤ) else 0)
      (fun _ _ => by split <;> simp) (mem_univ t)
    simpa using l
  simp only [Nat.cast_zero,mul_zero] at p;omega

def permit (r : V → V → Prop) : MatrixCap V := fun u v => if r u v then none else some 0

lemma permit_iff (r : V → V → Prop) (x y : T → V) :
    Load H (permit r) x y ↔ ∀ t, r (x t) (y t) := by
  constructor
  · intro h t
    by_contra q
    exact positive_edge h t (by simp [permit,q])
  · intro a u v k cap
    have bad : ¬r u v := by intro b;simp [permit,b] at cap
    have no (t : T) : ¬ (x t=u ∧ y t=v) := by
      rintro ⟨rfl,rfl⟩; exact bad (a t)
    simp [no,mul_nonneg]

namespace Program

def diagonal (D L : Set S) : MatrixCap (Option S) := fun u v =>
  if ∃ s ∈ D, u = some s ∧ v = some s then none
  else if ∃ s ∈ L, u = some s ∧ v = some s then some 1 else some 0

def mark (x : T → S) := fun t => some (x t)

lemma diagonal_iff (D L : Set S) (sep : Disjoint D L) (x : T → S) (y : T → Option S) :
    Load H (diagonal D L) (mark x) y ↔
      y = mark x ∧ (∀ t, x t ∈ D ∪ L) ∧ ∀ s ∈ L, pop x s ≤ H := by
  constructor
  · intro h
    have ok (t : T) : y t = some (x t) ∧ x t ∈ D ∪ L := by
      have b := positive_edge h t
      by_cases q : y t = some (x t)
      · refine ⟨q,?_⟩
        by_contra no
        have u : x t ∉ D := fun v => no (Or.inl v)
        have v : x t ∉ L := fun w => no (Or.inr w)
        simp [diagonal,mark,q,u,v] at b
      · simp [diagonal,mark,q] at b
    have eq : y = mark x := funext fun t => (ok t).1
    subst y
    refine ⟨rfl,fun t => (ok t).2,?_⟩
    intro s l
    have outside : s ∉ D := fun a => Set.disjoint_left.mp sep a l
    have k := h (some s) (some s) 1 (by simp [diagonal,l,outside])
    simpa [mark,pop] using k
  · rintro ⟨rfl,sites,low⟩ u v k c
    by_cases used : ∃ t, mark x t=u ∧ mark x t=v
    · obtain ⟨t,rfl,rfl⟩ := used
      have out : x t ∉ D := by intro b;simp [diagonal,mark,b] at c
      have l := (sites t).resolve_left out
      have one : k = 1 := by simpa [diagonal,mark,l,out] using c.symm
      subst k
      simpa [mark,pop] using low (x t) l
    · push Not at used
      have no (t : T) : ¬(mark x t = u ∧ mark x t=v) := fun a => used t a.1 a.2
      simp [no,mul_nonneg]

lemma one_per_site {L : Set S} {x : T → S} (cap : ∀ i ∈ L, pop x i ≤ 1)
    (t u : T) (l : x t ∈ L) (eq : x t = x u) : t = u := by
  exact Finset.card_le_one.mp (cap _ l) t (mem_filter.mpr ⟨mem_univ _,rfl⟩) u
    (mem_filter.mpr ⟨mem_univ _,eq.symm⟩)

end Program
end Cutoff.Network
end
#print axioms Cutoff.Network.permit_iff
#print axioms Cutoff.Network.Program.diagonal_iff
#print axioms Cutoff.Network.Program.one_per_site
