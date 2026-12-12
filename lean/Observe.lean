import Stopping

noncomputable section
open scoped Classical
open Finset
namespace Cutoff.Levels
open Packing Recovery Subroll

variable {A S P T U W : Type} {H : ℕ}

def sample (i : ℕ) (x : Hist H P T S) : State P T S := x (idx H i)

lemma now (i : ℕ) {x y : Hist H P T S} (e : pref i x = pref i y) :
    sample i x = sample i y := (pref_eq i x y).mp e i le_rfl

lemma refine_history (i : ℕ) (x y : Hist H P T S) :
    pref (i+1) x=pref (i+1) y ↔ pref i x=pref i y ∧ sample (i+1) x=sample (i+1) y := by
  constructor
  · exact fun h => ⟨nested i _ x y i.le_succ h,now _ h⟩
  · rintro ⟨h,e⟩
    apply (pref_eq _ _ _).mpr
    intro j b
    by_cases a : j=i+1
    · rw [a];exact e
    · exact (pref_eq _ _ _).mp h j (by omega)

def visibleLabels (P : Type) (e : U ↪ T) (V : Finset T) (apart : ∀ i,e i ∉ V) :
    (P ⊕ U) ⊕ ↥V ↪ P ⊕ T where
  toFun := Sum.elim (Sum.elim Sum.inl (fun j => Sum.inr (e j))) (fun t => Sum.inr t.val)
  inj' := by
    rintro ((p|j)|t) ((q|k)|u) h <;> simp only [Sum.elim_inl,Sum.elim_inr,
      Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq,EmbeddingLike.apply_eq_iff_eq] at h ⊢ <;>
      try exact h
    · exact apart j (h.symm ▸ u.property)
    · exact apart k (h ▸ t.property)
    · exact Subtype.ext h

lemma selected (e : U ↪ T) (V : Finset T) (apart : ∀ i,e i ∉ V) (x : State P T S) :
    see (visibleLabels P e V apart) x = (view e x.1 x.2,fun v => x.2 v.val) := by
  apply Prod.ext
  · funext j; cases j <;>rfl
  · rfl

lemma hist_sub (V : Finset T) (x : T → S) :
    pop (fun t : V => x t.val) = hist V x := by
  funext a
  apply card_bij (fun t _ => t.val)
  · exact fun t h => mem_filter.mpr ⟨t.property,(mem_filter.mp h).2⟩
  · exact fun _ _ _ _ e => Subtype.ext e
  · intro t h
    exact ⟨⟨t,(mem_filter.mp h).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩,rfl⟩

lemma sites_sub (V : Finset T) (x : T → S) :
    sites univ (fun t : V => x t.val) = sites V x := by
  ext a
  exact ⟨fun ⟨v,_,h⟩ => ⟨v.val,v.property,h⟩,
    fun ⟨t,h,u⟩ => ⟨⟨t,h⟩,mem_univ _,u⟩⟩

variable [Fintype P] [Fintype T] [Fintype S]
  {r : Rule A S} {g h : Aim (P → S) S} {v : Value (P → S) S}
  {p : P → S} {x : T → S}

namespace Plan

variable (plan : Plan g h r v p x H)

lemma succ_mem (i : ℕ) (lt : i < H) (u y : Hist H P T S)
    (wy : 0 < plan.F.w y) (e : pref i y=pref i u) :
    sample (i+1) y ∈ Subroll.next (r (plan.act i u)) (sample i u) := by
  rw [←plan.adapted i _ _ e,←now i e]
  obtain ⟨a,b⟩ := plan.path y wy i lt
  exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,a⟩,mem_filter.mpr ⟨mem_univ _,b⟩⟩

lemma uniform_succ (i : ℕ) (lt : i < H) (u : Hist H P T S) (w : 0 < plan.F.w u)
    (k : State P T S) (ok : k ∈ Subroll.next (r (plan.act i u)) (sample i u)) :
    plan.F.prob (fun y => pref i y=pref i u) =
      plan.F.prob (fun y => pref i y=pref i u ∧ sample (i+1) y=k) *
        (↑(Subroll.next (r (plan.act i u)) (sample i u)).card:ℝ) := by
  obtain ⟨a,b⟩ := mem_product.mp ok
  have h := plan.cylinder u w i lt k.1 {k.2} (mem_filter.mp a).2 (singleton_subset_iff.mpr b)
  have eq (y : Hist H P T S) : sample (i+1) y=k ↔
      named y (i+1)=k.1 ∧ obs y (i+1)=k.2 := Prod.ext_iff
  simp only [card_singleton,Nat.cast_one,mul_one,mem_singleton] at h
  simp only [eq,Subroll.next,card_product,Nat.cast_mul]
  exact h

variable [Fintype U] [Fintype W]

/-- A projection may keep arbitrary labels, permute them, or change
which are named. The full controller still observes its full history. -/
theorem project (e : U ⊕ W ↪ P ⊕ T)
    {g' h' : Aim (U → S) S} {v' : Value (U → S) S} (super : Super r g' h' v') :
    plan.F.prob (Dist.ahead H sample (atState g' ∘ see e) (atState h' ∘ see e) 0)
    ≤ score v' (see e (p,x)) := by
  have one := plan.F.dominate H sample pref (atState g' ∘ see e) (atState h' ∘ see e)
    (score v' ∘ see e) (fun i _ _ => now i) refine_history
    (fun t => super.nonneg _) (fun _ z => super.top _ z)
  obtain ⟨u,w⟩ := plan.F.present
  have mv := one (by
    intro i lt z wz ok
    let n := Subroll.next (r (plan.act i z)) (sample i z)
    have h : n.Nonempty := ⟨_,plan.succ_mem i lt z z wz rfl⟩
    exact ⟨n,h,plan.succ_mem i lt z,plan.uniform_succ i lt z wz,
      super.lift e _ _ h ok⟩) 0 (Nat.zero_le _) u w
  let event := Dist.ahead H (sample (H:=H)) (atState g' ∘ see e) (atState h' ∘ see e) 0
  have first (z) (wz : 0 < plan.F.w z) : sample 0 z=(p,x) :=
    Prod.ext (plan.start z wz).1 (plan.start z wz).2
  have eq : plan.F.prob event ≤ plan.F.prob (fun y => pref 0 y=pref 0 u ∧ event y) := by
    by_contra! l
    obtain ⟨z,wz,t,n⟩ := plan.F.gain l
    apply n
    refine ⟨(pref_eq _ _ _).mpr ?_,t⟩
    intro j le
    rw [show j=0 by omega]
    exact (first z wz).trans (first u w).symm
  refine eq.trans (mv.trans ?_)
  rw [Function.comp_apply,first u w]
  exact mul_le_of_le_one_left (super.nonneg _) (plan.F.under_one _)

omit [Fintype W] in
theorem observe (e : U ↪ T) (V : Finset T) (apart : ∀ i,e i ∉ V)
    {g' h' : Aim (P ⊕ U → S) S} {v' : Value (P ⊕ U → S) S} (super : Super r g' h' v') :
    1 - plan.F.prob (fun u => ¬observed e V g' h' u) ≤ v' (view e p x) (hist V x) := by
  rw [plan.F.complement (observed e V g' h')]
  apply le_trans _ (le_of_eq (show score v' (see (visibleLabels P e V apart) (p,x)) =
      v' (view e p x) (hist V x) by rw [selected];simp only [score,hist_sub]))
  apply le_trans _ (plan.project (visibleLabels P e V apart) super)
  apply plan.F.prob_mono
  rintro y ⟨j,lt,done,safe⟩
  refine ⟨j,Nat.zero_le _,lt,?_,?_⟩
  · rw [Function.comp_apply,selected,atState,sites_sub]
    exact done
  intro i _ h
  rw [Function.comp_apply,selected,atState,sites_sub]
  exact safe _ h

end Plan
end Cutoff.Levels
end
#print axioms Cutoff.Levels.Plan.uniform_succ
#print axioms Cutoff.Levels.Plan.project
#print axioms Cutoff.Levels.Plan.observe
