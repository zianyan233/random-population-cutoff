import Recovery
import Resources
import Plateau

noncomputable section
open scoped Classical
open Finset
namespace Cutoff

namespace Recovery

variable {T P S J C : Type}

def qualified (v : Value P S) (B : ℕ) : Good P S :=
  fun p D y => 1 - 1/(B:ℝ) ≤ v p (trial B D y)

/-- Monotone symbolic tests, with *integer* capacities selected before
the incoming pattern is known. -/
theorem select {s i : ℕ} [Fintype P] [Fintype S]
    (p : Fintype.card P ≤ s^(s^2)) (q : Fintype.card S ≤ s)
    (v : Value P S) (mono : ∀ a, Antitone (v a)) :
    ∃ B : ℕ, Size.budget s ≤ B ∧
      (∀ a D y, (∀ u, y u ≤ s) → qualified v B a D y →
        qualified v (B*Size.ratio s (Size.bound s i)) a D y) ∧
      (∀ a D y, (∀ u, y u ≤ s) → qualified v (Size.bound s (i+1)) a D y →
        qualified v B a D y) := by
  let X := P × Set S × (S → Fin (s+1))
  have cap : Fintype.card X ≤ Size.labels s := by
    have cnt := Size.pattern_count (s:=s) (P:=Fin (s^2)) (S:=Fin s)
      (by simp) (by simp)
    simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_set,Fintype.card_fin] at cnt
    simp only [X,Fintype.card_prod,Fintype.card_fun,Fintype.card_set,Fintype.card_fin]
    exact (Nat.mul_le_mul p (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) q)
      (Nat.pow_le_pow_right (by omega) q))).trans cnt
  let V (z : X) (b : ℕ) := v z.1 (trial b z.2.1 (fun u => (z.2.2 u).val))
  have h (z) : Antitone (V z) := by
    intro b c h
    apply mono z.1
    intro u
    unfold trial
    split <;> simp [h]
  obtain ⟨B,l,eq,sub⟩ := Size.plateau (i:=i) cap V h
  have test (a D y) (hy : ∀ u, y u ≤ s) (n : ℕ) :
      qualified v n a D y ↔ (a,D,fun u => (⟨y u,Nat.lt_succ_of_le (hy u)⟩:Fin (s+1)))
          ∈ Size.good V n := by simp only [Size.good,mem_filter,mem_univ,true_and];rfl
  refine ⟨B,l,?_,?_⟩
  · intro a D y hy t
    rw [test _ _ _ hy,←eq]
    exact (test _ _ _ hy _).mp t
  · intro a D y hy t
    exact (test _ _ _ hy _).mpr (sub ((test _ _ _ hy _).mp t))

variable [Fintype T] [Fintype P] [Fintype S] [Fintype J] [Nonempty J] [Fintype C]

/-- A complete finite-horizon recovery estimate. The two hypotheses about
the policy are a small total failure mass and the usual continuation bound
at each of the stopped histories. No independence of the stopping
experiment from past failures is needed. -/
theorem transfer {s B K R H : ℕ}
    (goal safe : Aim P S) (gd : Down goal) (sd : Down safe)
    (v : Value P S) (mono : ∀ p, Antitone (v p)) (Q : Finset T)
    (owner : T → J) (visible : J → Finset T)
    (owned : ∀ j u, u ∈ visible j → owner u = j)
    (D : Dist (History H T S P)) (L : Law T S P) (law : D.w = L.weight)
    (c : History H T S P → C)
    (ns : Fintype.card S ≤ s) (qs : Q.card ≤ s)
    (bpos : 1 ≤ B) (kpos : 1 ≤ K) (r : R = Size.ratio s K)
    (size : Fintype.card J * K = B * R)
    (rare : D.prob (fun x => ¬reaches goal safe x) ≤ 2/((B:ℝ)*R))
    (cont : ∀ x, 0 < D.w x → reaches goal safe x →
      let k := halt goal safe B Q x
      D.prob (fun y => c y = c x) * (1 - v (named x k) (pop (obs x k))) ≤
        D.prob (fun y => c y = c x ∧ ¬reaches goal safe y)) :
    ∃ j, D.prob (fun x => ¬recovers goal safe (qualified v B) Q (visible j) x) ≤ 1/(K:ℝ) := by
  subst R
  obtain ⟨j,hj⟩ := isolate D L law B _ K Q (halt goal safe B Q)
    owner c _ bpos kpos (Size.ratio_pos s K kpos) size
    (Size.spill kpos qs ns) rare
  refine ⟨j,?_⟩
  by_contra! h
  obtain ⟨x,w,bad,free⟩ := D.gain (hj.trans_lt h)
  push Not at free
  obtain ⟨win,cheap,clear⟩ := free
  apply bad
  refine clean goal safe B Q gd sd _ x win ?_ ?_
  · intro u hu hit
    exact clear (mem_image.mpr ⟨u,hit,owned j u hu⟩)
  · intro k U Z _ del
    have bp : (0:ℝ)<B := by exact_mod_cast bpos
    exact (D.posterior c _ w bp cheap (cont x w win)).trans (mono (named x k) del)

end Recovery
end Cutoff
end
#print axioms Cutoff.Recovery.select
#print axioms Cutoff.Recovery.transfer
