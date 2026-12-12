import FiniteLaw

noncomputable section
open scoped Classical
open Finset
namespace Cutoff

namespace Levels
open Packing Recovery
variable {P T W S : Type} (Q : Finset T) (e : ↥Q ↪ W)

/-- The same exceptional group in a relabelled finite experiment. -/
def fresh := univ.map e

lemma fresh_card : (fresh Q e).card = Q.card := by simp [fresh]

lemma place_get (o : S) (p : P → S) (x : W → S) (u : ↥Q) :
    place o Q (view e p x) u.val = x (e u) := by
  simp [place,view]

lemma same_sites (o : S) (p : P → S) (x : W → S) :
    sites Q (place o Q (view e p x)) = sites (fresh Q e) x := by
  ext a
  constructor
  · rintro ⟨t,h,rfl⟩
    exact ⟨e ⟨t,h⟩,mem_map.mpr ⟨⟨t,h⟩,mem_univ _,rfl⟩,(place_get Q e o p x ⟨t,h⟩).symm⟩
  · rintro ⟨w,h,rfl⟩
    obtain ⟨t,_,rfl⟩ := mem_map.mp h
    exact ⟨t.val,t.property,place_get Q e o p x t⟩

lemma same_labels (o : S) (p : P → S) (x : W → S) (f : S → Prop) [DecidablePred f] :
    #(Q.filter fun t => f (place o Q (view e p x) t)) =
    #((fresh Q e).filter fun u => f (x u)) := by
  apply card_bij (fun t h => e ⟨t,(mem_filter.mp h).1⟩)
  · intro t h
    obtain ⟨q,hx⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨mem_map.mpr ⟨⟨t,q⟩,mem_univ _,rfl⟩,
      (place_get Q e o p x ⟨t,q⟩) ▸ hx⟩
  · intro t _ u _ h; exact congrArg Subtype.val (e.injective h)
  · intro w h
    obtain ⟨m,hx⟩ := mem_filter.mp h
    obtain ⟨t,_,rfl⟩ := mem_map.mp m
    exact ⟨t.val,mem_filter.mpr ⟨t.property,by rw [place_get Q e o p x t];exact hx⟩,rfl⟩

lemma observation {H : ℕ} [Fintype W] (o : S)
    (g h : Aim (P → S) S) (b : Good (P → S) S) (V : Finset W)
    (u : Hist H P W S) (z : recovers g h b (fresh Q e) V u) :
    observed e V (plus o Q g b) (guarded o Q h) u := by
  obtain ⟨i,hi,last,safe⟩ := z
  refine ⟨i,hi,?_,?_⟩
  · let a := named u i
    let x := obs u i
    let y := place o Q (view e a x)
    change child g b Q a y (sites V x)
    rcases last with hg|⟨D,d,l,qual⟩
    · exact Or.inl (by rw [show sites Q y = _ from same_sites Q e o a x]; exact hg)
    right
    have counts := same_labels Q e o a x (fun z => z ∉ D)
    rw [fresh_card] at l
    refine ⟨D,d,counts.trans_lt l,?_⟩
    have tab : hist (Q.filter fun t => y t ∉ D) y =
        hist ((fresh Q e).filter fun t => x t ∉ D) x := by
      funext d
      simp only [hist,filter_filter]
      exact same_labels Q e o a x (fun z => z ∉ D ∧ z=d)
    rw [tab]
    exact qual
  · intro j hj
    unfold guarded
    rw [same_sites]
    exact safe _ hj


section Bundle
variable (C : Set S) (J : Type) (K : ℕ)

abbrev Full := ↥Q ⊕ J × ↥C × Fin K

def group : ↥Q ↪ Full Q C J K := ⟨Sum.inl,fun _ _ t => Sum.inl.inj t⟩

def located (x : T → S) : Full Q C J K → S := Sum.elim (fun u => x u.val) (fun a => a.2.1.val)

def owner [Nonempty J] : Full Q C J K → J :=
  Sum.elim (fun _ => Classical.arbitrary J) Prod.fst

def slot (j : J) : (↥C × Fin K) ↪ Full Q C J K :=
  ⟨fun a => Sum.inr (j,a), fun _ _ eq => (Prod.mk.inj (Sum.inr.inj eq)).2⟩

variable [Fintype J] [Fintype S]

def visible (j : J) := univ.map (slot Q C J K j)

omit [Fintype J] in
lemma apart (j : J) (i : ↥Q) : group Q C J K i ∉ visible Q C J K j := by
  simp [visible,group,slot]

omit [Fintype J] in
lemma owns [Nonempty J] (j : J) (a) (m : a ∈ visible Q C J K j) :
    owner Q C J K a = j := by
  obtain ⟨t,_,rfl⟩ := mem_map.mp m
  rfl

omit [Fintype J] [Fintype S] in
lemma initial (x : T → S) (p : P → S) :
    view (group Q C J K) p (located Q C J K x) = mark Q p x := rfl

omit [Fintype J] in
lemma block (j : J) (x : T → S) :
    hist (visible Q C J K j) (located Q C J K x) = trial K C 0 := by
  funext u
  unfold trial
  by_cases hu : u ∈ C
  · rw [if_pos hu]
    conv_rhs => rw [←Fintype.card_fin K,←card_univ]
    symm
    apply card_bij (fun i _ => slot Q C J K j (⟨u,hu⟩,i))
    · intro i _
      exact mem_filter.mpr ⟨mem_map.mpr ⟨_,mem_univ _,rfl⟩,rfl⟩
    · intro i _ i' _ h
      exact (Prod.mk.inj ((slot Q C J K j).injective h)).2
    · intro w h
      obtain ⟨m,r⟩ := mem_filter.mp h
      obtain ⟨⟨v,i⟩,_,rfl⟩ := mem_map.mp m
      change v.val = u at r
      subst u
      exact ⟨i,mem_univ _,rfl⟩
  · rw [if_neg hu]
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro w h
    obtain ⟨m,r⟩ := mem_filter.mp h
    obtain ⟨⟨v,i⟩,_,rfl⟩ := mem_map.mp m
    exact hu (r ▸ v.property)

lemma total (x : T → S) (out : ∀ t ∈ Q, x t ∉ C) :
    pop (located Q C J K x) = trial (Fintype.card J*K) C (hist Q x) := by
  funext u
  unfold trial
  by_cases hu : u ∈ C
  · rw [if_pos hu]
    conv_rhs => rw [←Fintype.card_fin K,←Fintype.card_prod,←card_univ]
    symm
    apply card_bij (fun z _ => Sum.inr (z.1,⟨u,hu⟩,z.2))
    · intro z _
      exact mem_filter.mpr ⟨mem_univ _,rfl⟩
    · intro i _ i' _ e
      obtain ⟨s,t⟩ := Prod.mk.inj (Sum.inr.inj e)
      exact Prod.ext s (Prod.mk.inj t).2
    · rintro (v|⟨j,v,i⟩) h
      · exact (out v.val v.property (by rw [show x v.val=u from (mem_filter.mp h).2];exact hu)).elim
      · have eq : v.val = u := (mem_filter.mp h).2
        subst u
        exact ⟨(j,i),mem_univ _,rfl⟩
  · rw [if_neg hu]
    symm
    apply card_bij (fun t h => Sum.inl ⟨t,(mem_filter.mp h).1⟩)
    · intro t ht
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩
    · intro t _ v _ eq
      exact congrArg Subtype.val (Sum.inl.inj eq)
    · rintro (v|⟨j,v,i⟩) h
      · exact ⟨v.val,mem_filter.mpr ⟨v.property,(mem_filter.mp h).2⟩,rfl⟩
      · have eq : v.val = u := (mem_filter.mp h).2
        exact (hu (eq ▸ v.property)).elim
end Bundle



theorem Plan.obtain_visible {A J : Type} [Fintype S] [Fintype P] [Fintype W]
    [Fintype J] [Nonempty J] {r : Rule A S} (M : Values r)
    {g h : Aim (P → S) S} (gd : Down g) (sd : Down h)
    {s B K H : ℕ} (ns : Fintype.card S ≤ s) (bp : 1 ≤ B) (kp : 1 ≤ K)
    {p : P → S} {a : W → S}
    (plan : Plan g h r (M.val g h) p a H) (Z : Finset W) (own : W → J)
    (vis : J → Finset W) (d : ∀ j u, u ∈ vis j → own u = j)
    (few : Z.card ≤ s) (size : Fintype.card J*K = B * Size.ratio s K)
    (rare : plan.F.prob (trouble g h) ≤ 2/((B:ℝ)*Size.ratio s K)) :
    ∃ u, plan.F.prob (fun z => ¬recovers g h (qualified (M.val g h) B) Z (vis u) z)
        ≤ 1/(K:ℝ) :=
  transfer g h gd sd _ (M.mono g h gd sd) Z own vis d plan.F plan.L plan.law
    (stopped g h B Z) ns few bp kp rfl size rare (fun z w _ => plan.at_halt B Z z w)


theorem Plan.visible_value {A : Type} [Fintype S] [Fintype P] [Fintype W]
    {r : Rule A S} (M : Values r) {g h : Aim (P → S) S}
    {B K H : ℕ} {p : P → S} {a : W → S} (o : S)
    (plan : Plan g h r (M.val g h) p a H) (V : Finset W) (apart : ∀ i, e i ∉ V)
    (low : plan.F.prob (fun z => ¬recovers g h (qualified (M.val g h) B) (fresh Q e) V z) ≤
      1/(K:ℝ)) :
    1 - 1/(K:ℝ) ≤ M.val (plus o Q g (qualified (M.val g h) B)) (guarded o Q h)
      (view e p a) (hist V a) := by
  apply le_trans _ (M.observe g h p a H plan e V apart _ _)
  exact sub_le_sub_left ((plan.F.prob_mono (fun z => mt (observation Q e o g h _ _ z))).trans low) 1

/-- Quantitative increase from K to BR is traded for one additional
distinguished group. The visible subfamily is fixed at time zero. -/
theorem upgrade {A : Type} [Fintype S] [Fintype P] {r : Rule A S} (M : Values r)
    {g h : Aim (P → S) S} (gd : Down g) (sd : Down h) (o : S)
    {s B K : ℕ} (ns : Fintype.card S ≤ s) (bp : 1 ≤ B) (kp : 1 ≤ K)
    (p : P → S) (x : T → S) (C : Set S) (small : Q.card ≤ s)
    (out : ∀ t ∈ Q, x t ∉ C)
    (test : qualified (M.val g h) (B * Size.ratio s K) p C (hist Q x)) :
    qualified (M.val (plus o Q g (qualified (M.val g h) B)) (guarded o Q h))
      K (mark Q p x) C 0 := by
  let R := Size.ratio s K
  have pos : 0 < B*R := Nat.mul_pos bp (Size.ratio_pos s K kp)
  obtain ⟨j,hj⟩ : K ∣ B*R := dvd_mul_of_dvd_right Size.bundles _
  let J := Fin j
  have jpos : 0 < j := Nat.pos_of_mul_pos_left (by rw [←hj];exact pos : 0 < K*j)
  let _ : Nonempty J := ⟨⟨0,jpos⟩⟩
  have sz : Fintype.card J * K = B*R := by
    change Fintype.card (Fin j) * K = _
    rw [Fintype.card_fin,mul_comm,hj]
  let a := located Q C J K x
  have big : pop a = trial (B*R) C (hist Q x) := by rw [←sz];exact total Q C J K x out
  have vt : 1-1/(↑(B*R):ℝ) ≤ M.val g h p (pop a) := by rw [big];exact test
  obtain ⟨H,plan,rare⟩ := M.from_test pos vt
  let i := group Q C J K
  let Z := fresh Q i
  have few : Z.card ≤ s := by rw [fresh_card];exact small
  rw [Nat.cast_mul] at rare
  obtain ⟨u,low⟩ := Plan.obtain_visible M gd sd ns bp kp plan Z
    (owner Q C J K) (visible Q C J K) (owns Q C J K) few sz rare
  have bound := Plan.visible_value Q i M o plan _ (apart Q C J K u) low
  rw [show hist (visible Q C J K u) a = trial K C 0 from block Q C J K u x] at bound
  exact bound

end Levels
end Cutoff
end
#print axioms Cutoff.Levels.observation
#print axioms Cutoff.Levels.block
#print axioms Cutoff.Levels.total
#print axioms Cutoff.Levels.upgrade
