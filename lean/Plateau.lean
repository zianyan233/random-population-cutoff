import Scale
import Mathlib.Data.Fintype.BigOperators

noncomputable section
open scoped Classical
open Finset
namespace Cutoff

namespace Size

private lemma label_digits (s : ℕ) : s+1 ≤ 2^(s+2) :=
  (show s+1 ≤ 2*(s+1) by omega).trans (two_pow_succ s)

theorem pattern_count {s : ℕ} {P S : Type} [Fintype P] [Fintype S]
    (p : Fintype.card P ≤ s^2) (q : Fintype.card S ≤ s) :
    Fintype.card ((P → S) × Set S × (S → Fin (s+1))) ≤ labels s := by
  simp only [Fintype.card_prod, Fintype.card_set, Fintype.card_fun, Fintype.card_fin]
  have a : Fintype.card S ≤ 2^(s+2) :=
    (q.trans (Nat.le_succ _)).trans (label_digits s)
  have e := Nat.pow_pos (n:=s+2) (show 0<2 by decide)
  apply le_trans (b:= (2^(s+2))^(s^2) * (2^s * (2^(s+2))^s))
  · exact Nat.mul_le_mul ((Nat.pow_le_pow_left a _).trans (Nat.pow_le_pow_right e p))
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) q)
        ((Nat.pow_le_pow_left (label_digits s) _).trans (Nat.pow_le_pow_right e q)))
  rw [←pow_mul,←pow_mul,←pow_add,←pow_add]
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show _ ≤ width s by unfold width;nlinarith)

theorem automaton_count {s m k : ℕ}
    (p : m ≤ s^(s^2)) (a : k ≤ 2^(s^2)) : m + m*k + 1 ≤ labels s := by
  have e : m ≤ (2^(s+2))^(s^2) := p.trans (Nat.pow_le_pow_left
    ((Nat.le_succ s).trans (label_digits s)) _)
  rw [←pow_mul] at e
  have b := Nat.mul_le_mul e a
  rw [←pow_add] at b
  have f := e.trans (Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_add_right _ (s^2)))
  let w := (s+2)*s^2+s^2
  have g : 2^(w+2) ≤ labels s := Nat.pow_le_pow_right (by decide : 0<2)
    (show w+2 ≤ width s by unfold w width;nlinarith)
  rw [pow_add] at g
  have h : 1 ≤ 2^w := Nat.pow_pos (by decide)
  change m ≤ 2^w at f
  change m*k ≤ 2^w at b
  omega

variable {X : Type} [Fintype X]

lemma stationary {n : ℕ} (boundX : Fintype.card X ≤ n)
    (G : ℕ → Finset X) (anti : Antitone G) :
    ∃ j ≤ n, G j = G (j+1) := by
  by_contra! no
  have drop (k : ℕ) (hk : k ≤ n+1) : (G k).card + k ≤ (G 0).card := by
    induction k with
    | zero => simp
    | succ k ih =>
      have h : (G (k+1)).card < (G k).card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨anti (Nat.le_succ k), (no k (by omega)).symm⟩)
      specialize ih (by omega)
      omega
  have h := drop (n+1) le_rfl
  have b := (card_le_univ (G 0)).trans boundX
  omega

def good (V : X → ℕ → ℝ) (B : ℕ) : Finset X :=
  univ.filter fun x => 1 - 1 / (B:ℝ) ≤ V x B

lemma good_anti {V : X → ℕ → ℝ} (mono : ∀ x, Antitone (V x))
    {a b : ℕ} (ha : 0<a) (ab : a ≤ b) : good V b ⊆ good V a := by
  intro x hx
  simp only [good,mem_filter,mem_univ,true_and] at hx ⊢
  have inv := one_div_le_one_div_of_le (show (0:ℝ)<a by exact_mod_cast ha)
    (show (a:ℝ) ≤ b by exact_mod_cast ab)
  exact (sub_le_sub_left inv _).trans (hx.trans (mono x ab))

theorem plateau {s i : ℕ} (cnt : Fintype.card X ≤ labels s)
    (V : X → ℕ → ℝ) (mono : ∀ x, Antitone (V x)) :
    ∃ B : ℕ, budget s ≤ B ∧
      good V B = good V (B * ratio s (bound s i)) ∧
      good V (bound s (i+1)) ⊆ good V B := by
  let R := ratio s (bound s i)
  have hr : 0 < R := ratio_pos _ _ (bound_pos _ _)
  let u (j : ℕ) := budget s * R^j
  have pos (j : ℕ) : 0 < u j := Nat.mul_pos (budget_pos s) (Nat.pow_pos hr)
  have inc : Monotone u := fun _ _ h => Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hr h)
  obtain ⟨j,hj,e⟩ := stationary cnt (fun j => good V (u j))
    (fun _ _ h => good_anti mono (pos _) (inc h))
  refine ⟨u j, ?_, ?_, ?_⟩
  · simpa [u] using inc (Nat.zero_le j)
  · simpa only [u, pow_succ,←mul_assoc] using e
  · rw [step]
    exact good_anti mono (pos j) (inc (hj.trans (Nat.le_succ _)))

end Size
end Cutoff
end
#print axioms Cutoff.Size.pattern_count
#print axioms Cutoff.Size.automaton_count
#print axioms Cutoff.Size.plateau
