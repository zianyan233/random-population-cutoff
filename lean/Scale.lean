import Contact

noncomputable section
open scoped Classical
open Finset
namespace Cutoff

namespace Size

def degree (s : ℕ) := (s+2)^24
def width (s : ℕ) := 4*(s+2)^3
def budget (s : ℕ) := 2^(degree s)
def labels (s : ℕ) := 2^(width s)
def ratio (s K : ℕ) := (budget s * K)^4
def exponent (s : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => degree s + 4 * (labels s + 1) * (degree s + exponent s i)

def bound (s i : ℕ) := 2^(exponent s i)
def cutoff (s : ℕ) := bound s (s+1)
def quartic (s : ℕ) := 24*(s+2)+(4+width s)*(s+1)

lemma budget_pos (s : ℕ) : 0 < budget s := by unfold budget; positivity
lemma bound_pos (s i : ℕ) : 0 < bound s i := by unfold bound; positivity
lemma ratio_pos (s K : ℕ) (k : 0 < K) : 0 < ratio s K := by
  exact Nat.pow_pos (Nat.mul_pos (budget_pos s) k)

theorem step (s i : ℕ) :
    bound s (i+1) = budget s * ratio s (bound s i)^(labels s+1) := by
  simp only [bound,ratio,budget,←pow_add,←pow_mul,exponent]
  congr 1;ring

lemma order (s i : ℕ) : degree s + exponent s i ≤ 2^(24*(s+2)+(4+width s)*i) := by
  induction i with
  | zero =>
    simp only [exponent, mul_zero,add_zero,degree,mul_comm 24,pow_mul]
    exact Nat.pow_le_pow_left (Nat.lt_pow_self (by decide : 1 < 2)).le _
  | succ i ih =>
    have p : 2^(4+width s) = 16*labels s := by rw [pow_add];rfl
    rw [Nat.mul_succ (4+width s) i,←add_assoc,pow_add,p,exponent]
    apply le_trans _ (Nat.mul_le_mul_right (16*labels s) ih)
    have h : 1 ≤ labels s := Nat.pow_pos (show 0<2 by decide)
    have w := Nat.mul_le_mul_right (degree s + exponent s i) h
    nlinarith only [w,show 0 ≤ exponent s i by omega]

theorem cutoff_le (s : ℕ) : cutoff s ≤ 2^2^(quartic s) := by
  apply Nat.pow_le_pow_right (by decide : 0<2)
  exact (Nat.le_add_left _ _).trans (order s (s+1))

/-- Parameter bound for the fair-flow pumping threshold.
Replace ceil(log₂ m) by width s and |V| by s+1. -/
def pump (s : ℕ) := (2*(s+1))^((170*width s+835)*(s+1)^12)

lemma two_pow_succ (s : ℕ) : 2*(s+1) ≤ 2^(s+2) := by
  rw [pow_succ,mul_comm]
  exact Nat.mul_le_mul_right _ (Nat.lt_pow_self (by decide : 1<2)).le

theorem pump_le (s : ℕ) (hs : 1 ≤ s) : pump s ≤ budget s := by
  unfold pump budget
  apply le_trans (Nat.pow_le_pow_left (two_pow_succ s) _)
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0<2)
  have h : 170*width s+835 ≤ (s+2)^11 := by
    unfold width
    rw [show 11=3+8 by decide,pow_add]
    have k : 1 ≤ (s+2)^3 := Nat.pow_pos (show 0<s+2 by omega)
    have v : 6561 ≤ (s+2)^8 := Nat.pow_le_pow_left (show 3 ≤ s+2 by omega) 8
    have q : 835 ≤ 835*(s+2)^3 := Nat.le_mul_of_pos_right _ k
    nlinarith only [q,Nat.mul_le_mul_left ((s+2)^3) v]
  calc
    _ ≤ (s+2)*((s+2)^11*(s+2)^12) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h (Nat.pow_le_pow_left (by omega) 12))
    _ = _ := by unfold degree;ring

end Size
end Cutoff
end
#print axioms Cutoff.Size.step
#print axioms Cutoff.Size.cutoff_le
#print axioms Cutoff.Size.pump_le
