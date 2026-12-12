import Observe
import Conclusion
import Mathlib.Data.Fintype.Sigma

/-! Only single-population Bellman facts and finite-horizon policies are
needed. The monotonicity, projected observation, initial viability and
value-one implications in the cutoff proof are derived below. -/
noncomputable section
open scoped Classical
open Finset
namespace Cutoff.Levels
open Packing Recovery Subroll Network

variable {A S P T : Type} {r : Rule A S} [Fintype S]

structure FiniteDP (r : Rule A S) where
  val : {P : Type} → [Fintype P] → Aim (P → S) S → Aim (P → S) S → Value (P → S) S
  super : ∀ {P : Type} [Fintype P] (g h : Aim (P → S) S), Super r g h (val g h)
  near : ∀ {P T : Type} [Fintype P] [Fintype T] (g h : Aim (P → S) S)
    (p : P → S) (x : T → S) (ε : ℝ), 0 < ε →
    ∃ H, ∃ plan : Plan g h r (val g h) p x H,
    plan.F.prob (trouble g h) ≤ 1 - val g h p (pop x) + ε

namespace FiniteDP

abbrev Labels (m : S → ℕ) := Σ s,Fin (m s)
def loc (m : S → ℕ) : Labels m → S := Sigma.fst

lemma counting (m : S → ℕ) : pop (loc m) = m := by
  funext a
  conv_rhs => rw [←Fintype.card_fin (m a),←card_univ]
  symm
  apply card_bij (fun i _ => (⟨a,i⟩ : Labels m))
  · exact fun i _ => mem_filter.mpr ⟨mem_univ _,rfl⟩
  · intro i _ j _ eq
    exact eq_of_heq (Sigma.mk.inj eq).2
  · rintro ⟨u,i⟩ h
    have e : u=a := (mem_filter.mp h).2
    subst u;exact ⟨i,mem_univ _,rfl⟩

def includeLabels {m n : S → ℕ} (le : m ≤ n) : Labels m ↪ Labels n :=
  Function.Embedding.sigmaMap (β:=fun s => Fin (m s)) (β':=fun s => Fin (n s))
    (Function.Embedding.refl S) (fun s => ⟨fun i => ⟨i.val,i.isLt.trans_le (le s)⟩,
      fun _ _ h => Fin.ext (congrArg (fun j : Fin (n s) => j.val) h)⟩)

def keep (P : Type) {W : Type} (i : W ↪ T) : P ⊕ W ↪ P ⊕ T :=
  Function.Embedding.sumMap (Function.Embedding.refl P) i

omit [Fintype S] in
lemma discard [Fintype T] {W : Type} [Fintype W] (i : W ↪ T)
    (g : Aim (P → S) S) (gd : Down g)
    (x : State P T S) (hit : atState g x) :
    atState g (see (keep P i) x) := by
  refine gd _ _ _ ?_ hit
  rintro _ ⟨t,_,rfl⟩
  exact ⟨i t,mem_univ _,rfl⟩

variable (V : FiniteDP r) [Fintype P] [Fintype T]

theorem viable (g h : Aim (P → S) S) (p : P → S) (x : T → S)
    (pos : 0 < V.val g h p (pop x)) : g p (sites univ x) ∨ h p (sites univ x) := by
  obtain ⟨H,plan,low⟩ := V.near g h p x _ (half_pos pos)
  obtain ⟨u,w,ok⟩ := plan.F.find_cheap (trouble g h) (by linarith)
  obtain ⟨i,_,hit,safe⟩ := (not_not.mp ok : reaches g h u)
  obtain ⟨a,b⟩ := plan.start u w
  rw [←a,←b]
  cases i with
  | zero => exact Or.inl hit
  | succ i => exact Or.inr (safe 0 (by omega))

theorem restricted {W : Type} [Fintype W] (g h : Aim (P → S) S) (gd : Down g)
    (hd : Down h) (p : P → S) (x : T → S) (i : W ↪ T) :
    V.val g h p (pop x) ≤ V.val g h p (pop (x ∘ i)) := by
  by_contra! gap
  obtain ⟨H,plan,low⟩ := V.near g h p x _ (half_pos (sub_pos.mpr gap))
  have small := plan.project (keep P i) (V.super g h)
  have sub : 1 - plan.F.prob (trouble g h) ≤ V.val g h p (pop (x ∘ i)) := by
    change 1 - plan.F.prob (fun u => ¬reaches g h u) ≤ _
    rw [plan.F.complement (reaches g h)]
    refine le_trans ?_ small
    apply plan.F.prob_mono
    rintro u ⟨j,lt,hit,safe⟩
    refine ⟨j,Nat.zero_le _,lt,discard i g gd (sample j u) hit,?_⟩
    exact fun k _ b => discard i h hd (sample k u) (safe k b)
  linarith only [sub,low,gap]

theorem mono (g h : Aim (P → S) S) (gd : Down g) (hd : Down h) (p : P → S) :
    Antitone (V.val g h p) := by
  intro m n le
  have a := V.restricted g h gd hd p (loc n) (includeLabels le)
  have eq : loc n ∘ includeLabels le = loc m := rfl
  rw [eq,counting,counting] at a
  exact a

end FiniteDP

def Values.ofBellman (D : FiniteDP r) : Values r where
  val := D.val
  mono := D.mono
  viable := D.viable
  near := D.near
  observe := fun _ _ _ _ _ plan e V apart g' h' => plan.observe e V apart (D.super g' h')

namespace FiniteDP
variable (V : FiniteDP r)

lemma mem_rolls [Fintype T] {R : S → S → Prop} {x y : T → S} :
    y ∈ rolls R x ↔ legal R x y := by simp [rolls]

theorem ordinary_step (F : Set S) : Bellman (Values.ofBellman V) F := by
  intro n
  have z := V.super (together F) always
  refine ⟨fun x => z.cap x,fun x t => z.top x t,?_⟩
  intro x a
  have e : univ.filter ((game r always).edge x a) = Subroll.next (r a) x := by
    refine Finset.ext (fun y => ?_)
    constructor
    · intro t
      obtain ⟨l,u⟩ := (mem_filter.mp t).2
      exact mem_product.mpr ⟨mem_rolls.mpr l,mem_rolls.mpr u⟩
    · intro t
      obtain ⟨l,u⟩ := mem_product.mp t
      exact mem_filter.mpr ⟨mem_univ _,mem_rolls.mp l,mem_rolls.mp u⟩
  rw [e,sum_const,nsmul_eq_mul]
  exact z.step x a trivial

variable [Fintype A] {s : ℕ}
include V

/-- A single quantitative test. The only interfaces are an external
regular-flow theorem and the finite-population Bellman specification. -/
theorem cutoff (external : RegularBound) (o : S) (F : Set S) (sp : 1 ≤ s)
    (ns : Fintype.card S ≤ s) (na : Fintype.card A ≤ 2^(s^2))
    (loss : ∃ n, ¬Wins r o F n) :
    ∃ n ≤ 2^2^(Size.quartic s), ¬Wins r o F n :=
  Levels.cutoff (Values.ofBellman V) external o F sp ns na (V.ordinary_step F) loss

end FiniteDP
end Cutoff.Levels
end
#print axioms Cutoff.Levels.FiniteDP.viable
#print axioms Cutoff.Levels.FiniteDP.mono
#print axioms Cutoff.Levels.Values.ofBellman
#print axioms Cutoff.Levels.FiniteDP.ordinary_step
#print axioms Cutoff.Levels.FiniteDP.cutoff
