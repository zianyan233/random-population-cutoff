import FiniteLaw
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Uniform labelled successors commute with selecting and renaming labels.
We prove the finite-sum identity by swapping the selected coordinates between
a full and a projected roll. No independence assumption is made on a policy. -/
noncomputable section
open scoped Classical
open Finset
namespace Cutoff.Levels
open Packing Recovery

variable {A S P T U W : Type}

namespace Subroll

def flat (x : State P T S) : P ⊕ T → S := Sum.elim x.1 x.2

def pair (y : P ⊕ T → S) : State P T S := (fun p => y (.inl p),fun t => y (.inr t))

lemma flat_pair (y : P ⊕ T → S) : flat (pair y) = y := by
  funext j;cases j <;>rfl

lemma ext {x y : State P T S} (h : ∀ j,flat x j = flat y j) : x=y :=
  Prod.ext (funext fun j => h (.inl j)) (funext fun j => h (.inr j))

variable (e : U ⊕ W ↪ P ⊕ T)

def see (x : State P T S) : State U W S := pair (flat x ∘ e)

lemma get (x : State P T S) (j : U ⊕ W) : flat (see e x) j = flat x (e j) := by
  rw [see,flat_pair];rfl

def put (x : State P T S) (v : State U W S) : State P T S :=
  pair (Function.extend e (flat v) (flat x))

lemma inside (x : State P T S) (v : State U W S) (j : U ⊕ W) :
    flat (put e x v) (e j) = flat v j := by
  rw [put,flat_pair,e.injective.extend_apply]

lemma outside (x : State P T S) (v : State U W S) (j : P ⊕ T) (h : ¬∃ k,e k=j) :
    flat (put e x v) j = flat x j := by
  rw [put,flat_pair,Function.extend_apply' _ _ _ h]

def exchange (z : State P T S × State U W S) : State P T S × State U W S :=
  (put e z.1 z.2,see e z.1)

lemma twice (z : State P T S × State U W S) : exchange e (exchange e z) = z := by
  apply Prod.ext
  · refine ext (fun j => ?_)
    change flat (put e (put e z.1 z.2) (see e z.1)) j = _
    by_cases h : ∃ k,e k=j
    · obtain ⟨i,rfl⟩ := h
      rw [inside,get]
    · rw [outside _ _ _ _ h,outside _ _ _ _ h]
  · refine ext (fun j => ?_)
    change flat (see e (put e z.1 z.2)) j = _
    rw [get,inside]

variable [Fintype P] [Fintype T] [Fintype S] [Fintype U] [Fintype W]

def next (R : S → S → Prop) (x : State P T S) :=
  (rolls R x.1) ×ˢ (rolls R x.2)

lemma valid {R : S → S → Prop} {x y : State P T S} :
    y ∈ next R x ↔ ∀ j, R (flat x j) (flat y j) := by
  simp only [next,mem_product,rolls,mem_filter,mem_univ,true_and]
  exact ⟨fun h => Sum.rec h.1 h.2, fun h => ⟨fun p => h (.inl p),fun t => h (.inr t)⟩⟩

lemma remains {R : S → S → Prop} {x y : State P T S} (h : y ∈ next R x) :
    see e y ∈ next R (see e x) := by
  refine valid.mpr (fun j => ?_)
  rw [get,get];exact valid.mp h (e j)

lemma exchange_ok {R : S → S → Prop} {x : State P T S}
    {z : State P T S × State U W S} (h : z ∈ next R x ×ˢ next R (see e x)) :
    exchange e z ∈ next R x ×ˢ next R (see e x) := by
  obtain ⟨a,b⟩ := mem_product.mp h
  refine mem_product.mpr ⟨valid.mpr ?_,remains e a⟩
  intro j
  change R _ (flat (put e z.1 z.2) j)
  by_cases h : ∃ k,e k=j
  · obtain ⟨i,rfl⟩ := h
    rw [inside,←get e x];exact valid.mp b i
  · rw [outside _ _ _ _ h];exact valid.mp a _

theorem uniform (R : S → S → Prop) (x : State P T S) (f : State U W S → ℝ) :
    (#(next R (see e x)):ℝ) * ∑ y ∈ next R x, f (see e y) =
    (#(next R x):ℝ) * ∑ z ∈ next R (see e x), f z := by
  let b := next R x ×ˢ next R (see e x)
  have s : ∑ z ∈ b, f (see e z.1) = ∑ z ∈ b, f z.2 :=
    sum_bij' (fun z _ => exchange e z) (fun z _ => exchange e z)
      (fun _ h => exchange_ok e h) (fun _ h => exchange_ok e h)
      (fun z _ => twice e z) (fun z _ => twice e z) (fun _ _ => rfl)
  simpa only [b,sum_product,sum_const,nsmul_eq_mul,← mul_sum] using s

end Subroll

open Subroll
variable [Fintype U] [Fintype S] [Fintype P] [Fintype T] [Fintype W]

def score (v : Value (P → S) S) (y : State P T S) := v y.1 (pop y.2)

/-- A bounded nonnegative supersolution for the uniform one-step law.
All boundary conditions and inequalities are local. -/
structure Super (r : Rule A S) (g h : Aim (U → S) S) (v : Value (U → S) S) : Prop where
  nonneg : ∀ {W : Type} [Fintype W] (y : State U W S), 0 ≤ score v y
  cap : ∀ {W : Type} [Fintype W] (y : State U W S), score v y ≤ 1
  top : ∀ {W : Type} [Fintype W] (y : State U W S), atState g y → score v y = 1
  step : ∀ {W : Type} [Fintype W] (y : State U W S) (a : A), atState h y →
    ∑ z ∈ next (r a) y, score v z ≤ (#(next (r a) y):ℝ) * score v y

theorem Super.lift {r : Rule A S} {g h : Aim (U → S) S} {v : Value (U → S) S}
    (ev : Super r g h v) (e : U ⊕ W ↪ P ⊕ T) (x : State P T S)
    (a : A) (legal : (next (r a) x).Nonempty) (good : atState h (see e x)) :
    ∑ y ∈ next (r a) x, score v (see e y) ≤
      (#(next (r a) x):ℝ) * score v (see e x) := by
  obtain ⟨y,hy⟩ := legal
  have nz : 0 < (#(next (r a) (see e x)):ℝ) := by
    exact_mod_cast card_pos.mpr ⟨_,remains e hy⟩
  apply le_of_mul_le_mul_left _ nz
  rw [uniform,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (ev.step _ a good) (by positivity)

end Cutoff.Levels
end
#print axioms Cutoff.Levels.Subroll.uniform
#print axioms Cutoff.Levels.Super.lift
