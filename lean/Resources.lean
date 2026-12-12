import Scale

noncomputable section
open scoped Classical
open Finset
namespace Cutoff

namespace Size

lemma digits (s : ℕ) : s+1 ≤ 2^(s+2) :=
  (show s+1 ≤ 2*(s+1) by omega).trans (two_pow_succ s)

theorem reserve (s : ℕ) : 64*(s+1)^2 ≤ budget s := by
  apply le_trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left (digits s) 2))
  rw [←pow_mul, show 64=(2:ℕ)^6 by decide,←pow_add]
  apply Nat.pow_le_pow_right (by decide : 0<2)
  exact (show 6+(s+2)*2 ≤ (s+2)^4 by nlinarith [Nat.zero_le (s^4),Nat.zero_le (s^3),Nat.zero_le (s^2),Nat.zero_le s]).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 4≤24))

theorem coverage (s : ℕ) : 4 * s^(s^2+2*s) ≤ budget s := by
  apply le_trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left
    ((Nat.le_succ s).trans (digits s)) _))
  rw [←pow_mul, show 4=(2:ℕ)^2 by decide,←pow_add]
  apply Nat.pow_le_pow_right (by decide : 0<2)
  exact (show 2+(s+2)*(s^2+2*s) ≤ (s+2)^4 by nlinarith).trans
    (Nat.pow_le_pow_right (by omega) (by decide : 4≤24))

lemma square {s K : ℕ} (k : 1≤K) : (budget s)^2*K^2 ≤ ratio s K := by
  rw [←mul_pow]
  exact Nat.pow_le_pow_right (Nat.mul_pos (budget_pos _) k) (by decide : 2≤4)

lemma ratio_ge {s K : ℕ} (k : 1≤K) : budget s ≤ ratio s K := by
  exact (le_self_pow₀ (budget_pos _) (by decide : (2:ℕ)≠0)).trans
    ((Nat.le_mul_of_pos_right _ (Nat.pow_pos k)).trans (square k))

theorem bundles {s K : ℕ} : K ∣ ratio s K := by
  exact dvd_pow (dvd_mul_left K (budget s)) (by decide : (4:ℕ) ≠ 0)

theorem spill {s q n K : ℕ} (k : 1≤K) (qs : q ≤ s) (ns : n ≤ s) :
    2*(2*q+1)*n*K^2 + 8*K ≤ ratio s K := by
  have h : 2*(2*q+1)*n + 8 ≤ (budget s)^2 := by
    apply le_trans _ (le_self_pow₀ (budget_pos _) (by decide : (2:ℕ) ≠ 0))
    apply le_trans _ (reserve s)
    nlinarith only [ns,Nat.mul_le_mul qs ns]
  apply le_trans _ (square k)
  apply le_trans _ (Nat.mul_le_mul_right (K^2) h)
  nlinarith only [show K ≤ K^2 by exact le_self_pow₀ k (by decide)]

theorem thin {s K B : ℕ} (k : 1≤K) :
    s^2 * B * (budget s + 1) ≤ B * ratio s K := by
  have h : s^2 * (budget s + 1) ≤ (budget s)^2 := by
    have b : 2*s^2 ≤ budget s := le_trans (by nlinarith [Nat.zero_le (s^2),Nat.zero_le s]) (reserve s)
    have c : budget s+1 ≤ 2*budget s := by have := budget_pos s;omega
    nlinarith only [Nat.mul_le_mul b c]
  have r := (Nat.le_mul_of_pos_right _ (Nat.pow_pos (n:=2) k)).trans (square (s:=s) k)
  nlinarith only [Nat.mul_le_mul_left B (h.trans r)]

end Size
end Cutoff
end
#print axioms Cutoff.Size.coverage
#print axioms Cutoff.Size.bundles
#print axioms Cutoff.Size.spill
#print axioms Cutoff.Size.thin
