import Contact

noncomputable section
open scoped Classical
open Finset
namespace Cutoff

/-- Positive edges and seclusion. A final vertex needs no outgoing commit. -/
structure Game (X A : Type) where
  safe : X → Prop
  edge : X → A → X → Prop

namespace Game
variable {X Y A : Type} (G : Game X A)

/-- Positive finite path with every off-path successor remaining inside W.
At an endpoint reaching the target takes priority over safety. -/
inductive Path (W target : X → Prop) : X → Prop where
  | stop {x} (last : target x) : Path W target x
  | step {x a y} (ok : G.safe x) (closed : ∀ z, G.edge x a z → W z)
      (actual : G.edge x a y) (rest : Path W target y) : Path W target x

/-- Graph form of almost-sure reachability with almost-sure safety until then.
For finite arenas the equivalence uses the winning-arena lemma. -/
def Hits (target : X → Prop) (x : X) :=
  ∃ W : X → Prop, W x ∧ ∀ y, W y → G.Path W target y

variable {G} {W U target final : X → Prop} {x : X}

theorem Path.extend (p : G.Path W target x) (allowed : ∀ z, W z → U z)
    (next : ∀ y, target y → G.Path U final y) : G.Path U final x := by
  induction p with
  | stop last => exact next _ last
  | step ok closed actual _ ih =>
    exact .step ok (fun z h => allowed z (closed z h)) actual ih

theorem Hits.openPath (p : G.Hits target x)
    (wide : ∀ z, G.Hits target z → U z) : G.Path U target x := by
  obtain ⟨V,h,progress⟩ := p
  exact (progress x h).extend (fun z v => wide z ⟨V,v,progress⟩) (fun _ a => .stop a)

/-- Lifting edges in both directions is essential: forwarding only the
selected transitions would not account for accidental off-path outcomes. -/
structure Projects (H : Game Y A) (G : Game X A) (f : Y → X) : Prop where
  safe : ∀ y, H.safe y → G.safe (f y)
  forward : ∀ y a z, H.edge y a z → G.edge (f y) a (f z)
  lift : ∀ y a x, G.edge (f y) a x → ∃ z, H.edge y a z ∧ f z = x

theorem project {H : Game Y A} {f : Y → X} {child : Y → Prop} {y : Y}
    (rel : Projects H G f) (ends : ∀ z, child z → target (f z))
    (win : H.Hits child y) : G.Hits target (f y) := by
  obtain ⟨V,w,progress⟩ := win
  refine ⟨fun x => ∃ z, V z ∧ f z=x, ⟨y,w,rfl⟩, ?_⟩
  rintro _ ⟨z,v,rfl⟩
  have p := progress z v
  clear v
  induction p with
  | stop h => exact .stop (ends _ h)
  | @step u a b ok closed act _ ih =>
    refine .step (rel.safe _ ok) ?_ (rel.forward _ _ _ act) ih
    intro x e
    obtain ⟨z,l,r⟩ := rel.lift u a x e
    exact ⟨z,closed _ l,r⟩

variable (G) (goal : X → Prop) (ok : ℕ → X → Prop)

def earlier (q : ℕ) (x : X) : Prop := goal x ∨ ∃ r < q, ok r x

def base (x : X) : Prop := goal x ∨ ∃ r, ok r x

/-- Recovering states need not themselves be realizations of good patterns. -/
theorem close
    (pure : ∀ x, ok 0 x → G.Path (base goal ok) goal x)
    (recover : ∀ q x, 0 < q → ok q x → G.Hits (earlier goal ok q) x) :
    ∀ x, base goal ok x → G.Hits goal x := by
  let U (x) := base goal ok x ∨ ∃ q, G.Hits (earlier goal ok q) x
  have start (q : ℕ) (x : X) (h : ok q x) : G.Path U goal x := by
    induction q using Nat.strong_induction_on generalizing x with
    | h q ih =>
      by_cases a : q=0
      · subst q
        exact (pure x h).extend (fun _ hz => Or.inl hz) (fun _ t => .stop t)
      have p := (recover q x (by omega) h).openPath (U:=U) (fun _ v => Or.inr ⟨q,v⟩)
      apply p.extend (fun _ w => w)
      rintro z (e|⟨r,lt,b⟩)
      · exact .stop e
      · exact ih r lt z b
  intro x h
  refine ⟨U,Or.inl h,?_⟩
  rintro z ((a|⟨q,b⟩)|⟨q,hz⟩)
  · exact .stop a
  · exact start q z b
  · have p := hz.openPath (U:=U) (fun _ v => Or.inr ⟨q,v⟩)
    apply p.extend (fun _ w => w)
    rintro t (a|⟨r,_,b⟩)
    · exact .stop a
    · exact start r t b

end Game
end Cutoff
end
#print axioms Cutoff.Game.project
#print axioms Cutoff.Game.close
