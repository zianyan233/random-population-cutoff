import Select

noncomputable section
open scoped Classical
open Finset
namespace Cutoff

namespace Packing
open Recovery

variable {T S P Ω C : Type} [Fintype S]

/-- What the automaton checks before taking a movement letter. The test does
not refer to a population size or to the probability of accidental moves. -/
def Accepts (safe : Aim (P → S) S) (good : Good (P → S) S)
    (p : P → S) (D L : Set S) (r : S → S → Prop) :=
  safe p (D ∪ L) ∧ ∀ (p' : P → S) (U : Finset S) (f : S → S),
    legal r p p' → (∀ u ∈ U, u ∈ L ∧ r u (f u)) →
      good p' (dest r D) (hist U f)

variable [Fintype T] [Fintype P] [Fintype Ω] [Fintype C]

/-- Uniform successor mass and the continuation inequality are expressed
without division. c labels the next history, prev restricts it to the
one-step descendants of the prefix of interest. -/
theorem letter {B R s : ℕ} (safe : Aim (P → S) S)
    (v : Value (P → S) S) (mono : ∀ p, Antitone (v p))
    (p : P → S) (x : T → S) (D L : Set S) (r : S → S → Prop)
    (b : 1 ≤ B) (sp : 1 ≤ s) (rp : Size.budget s < R)
    (ns : Fintype.card S ≤ s) (ps : Fintype.card P ≤ s^2)
    (secure : safe p (D ∪ L))
    (heavy : ∀ a ∈ D, s^2*B ≤ pop x a) (light : ∀ a ∈ L, a ∉ D ∧ a ∈ sites univ x)
    (F : Dist Ω) (c : Ω → C) (prev : C → Prop) (fail : Ω → Prop)
    (q : C → P → S) (y : C → T → S)
    (mass : 0 < F.prob (fun u => prev (c u)))
    (npos : 0 < (rolls r p).card * (rolls r x).card)
    (uniform : ∀ p' Y, legal r p p' → Y ⊆ rolls r x →
      F.prob (fun u => prev (c u)) * Y.card =
      F.prob (fun u => prev (c u) ∧ q (c u)=p' ∧ y (c u) ∈ Y) *
        ((rolls r p).card * ((rolls r x).card:ℝ)))
    (cont : ∀ u, 0 < F.w u → prev (c u) →
      F.prob (fun z => c z = c u) * (1 - v (q (c u)) (pop (y (c u)))) ≤
        F.prob (fun z => c z = c u ∧ fail z))
    (risk : F.prob (fun u => prev (c u) ∧ fail u) * ((B:ℝ)*R/4) ≤
        F.prob (fun u => prev (c u))) :
    Accepts safe (qualified v B) p D L r := by
  refine ⟨secure,?_⟩
  intro p' U f move send
  let need := trial B (dest r D) (hist U f)
  let Y := (rolls r x).filter fun z => need ≤ pop z
  let hit (h : C) := prev h ∧ q h = p' ∧ y h ∈ Y
  have count : 4 * ((rolls r p).card * ((rolls r x).card:ℝ)) ≤
      (Size.budget s:ℝ) * Y.card := by
    exact_mod_cast (prescribe (p:=p) (r:=r) U f ns sp b ps heavy (fun a ha =>
      ⟨(light a (send a ha).1).1,(light a (send a ha).1).2,(send a ha).2⟩))
  have u := uniform p' Y move (filter_subset _ _)
  have bound : 4 * F.prob (fun u => prev (c u)) ≤
      (Size.budget s:ℝ) * F.prob (fun u => hit (c u)) := by
    apply le_of_mul_le_mul_right _
      (show 0 < (rolls r p).card * ((rolls r x).card:ℝ) by exact_mod_cast npos)
    rw [mul_assoc (Size.budget s:ℝ),←u]
    linarith only [mul_le_mul_of_nonneg_left count mass.le]
  have bp : (0:ℝ) < B := by exact_mod_cast b
  obtain ⟨z,w,h,low⟩ := F.force _ c hit fail (by exact_mod_cast Size.budget_pos s)
    bp (by exact_mod_cast rp) mass risk (fun _ e => e.1) bound
  have hq := F.posterior c fail w bp low (cont z w h.1)
  rw [h.2.1] at hq
  exact hq.trans (mono p' (mem_filter.mp h.2.2).2)


def extras (D : Set S) (x : T → S) := univ.filter (fun t => x t ∉ D)

def witness (good : Good (P → S) S) (k : ℕ) (p : P → S) (x : T → S) :=
  ∃ D : Set S, (extras D x).card=k ∧ good p D (hist (extras D x) x)

omit [Fintype P] in
/-- Off-path closure for *any* realization respecting the diagonal capacities.
Discard all light labels whose actual destinations are already in dest r D. -/
theorem all_moves {s : ℕ} {safe : Aim (P → S) S} {good : Good (P → S) S}
    {p p' : P → S} {x y : T → S} {D L : Set S} {r : S → S → Prop}
    (ns : Fintype.card S ≤ s) (a : Accepts safe good p D L r)
    (scope : ∀ t, x t ∈ D ∪ L)
    (cap : ∀ t u, x t ∈ L → x t=x u → t=u)
    (mv : legal r p p') (step : legal r x y) :
    ∃ k ≤ s, witness good k p' y := by
  let J := extras (dest r D) y
  have low (t : T) (h : t ∈ J) : x t ∈ L := by
    have out : y t ∉ dest r D := (mem_filter.mp h).2
    exact (scope t).resolve_left (fun e => out ⟨x t,e,step t⟩)
  have inj : Set.InjOn x J :=
    fun t ht u _ eq => cap t u (low t ht) eq
  let U := J.image x
  let f (a : S) := if h : ∃ t ∈ J, x t=a then y (Classical.choose h) else a
  have onJ (t) (h : t ∈ J) : f (x t)=y t := by
    have e : ∃ u ∈ J, x u=x t := ⟨t,h,rfl⟩
    rw [show f (x t)=_ from dif_pos e]
    exact congrArg y (inj (Classical.choose_spec e).1 h (Classical.choose_spec e).2)
  have lab (u) (h : u ∈ U) : u ∈ L ∧ r u (f u) := by
    obtain ⟨t,v,rfl⟩ := mem_image.mp h
    exact ⟨low t v,by rw [onJ t v];exact step t⟩
  have table : hist J y = hist U f := by
    funext d
    apply card_bij (fun t _ => x t)
    · intro t h
      obtain ⟨m,e⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨mem_image.mpr ⟨t,m,rfl⟩,(onJ t m).trans e⟩
    · intro t h u k e
      exact inj (mem_filter.mp h).1 (mem_filter.mp k).1 e
    · intro v h
      obtain ⟨m,e⟩ := mem_filter.mp h
      obtain ⟨t,g,rfl⟩ := mem_image.mp m
      exact ⟨t,mem_filter.mpr ⟨g,(onJ t g).symm.trans e⟩,rfl⟩
  have b : J.card ≤ s := by
    rw [←card_image_of_injOn inj]
    exact (card_le_univ U).trans ns
  refine ⟨J.card,b,dest r D,rfl,?_⟩
  rw [show hist (extras (dest r D) y) y = _ from table]
  exact a.2 p' U f mv lab

end Packing
end Cutoff
end
#print axioms Cutoff.Packing.letter
#print axioms Cutoff.Packing.all_moves
