import Transit

/-! Exact bridge between a capacity word, finite token trajectories,
and the associated time-expanded directed network. A missing numeric
capacity denotes infinity. -/
noncomputable section
open scoped Classical
open Finset
namespace Cutoff.Network

variable {V C : Type} {n : ℕ}

abbrev Word (V : Type) (n : ℕ) := Fin n → V → V → Option ℕ
abbrev Node (V : Type) (n : ℕ) := Fin (n+1) × V
abbrev Edge (V : Type) (n : ℕ) := Fin n × V × V
abbrev Path (V : Type) (n : ℕ) := Fin (n+1) → V

namespace Word
variable (w : Word V n)

def cap (e : Edge V n) : Option ℕ := w e.1 e.2.1 e.2.2
def net (M : ℕ) : Net (Node V n) (Edge V n) where
  tail e := (e.1.castSucc,e.2.1)
  head e := (e.1.succ,e.2.2)
  cap e := (cap w e).getD M

def uses (p : Path V n) (e : Edge V n) : Prop :=
  p e.1.castSucc = e.2.1 ∧ p e.1.succ = e.2.2

def prefixLoad (p : Path V n) (d : Fin (n+1)) (e : Edge V n) : ℤ :=
  if e.1.val < d.val ∧ uses p e then 1 else 0

lemma final_load (p : Path V n) (e : Edge V n) :
    prefixLoad p (Fin.last n) e = if uses p e then 1 else 0 := by
  simp [prefixLoad]

lemma add_load (p : Path V n) (e : Edge V n) (a : uses p e) :
    prefixLoad p e.1.succ = Net.change (prefixLoad p e.1.castSucc) e 1 := by
  funext f
  by_cases ef : e=f
  · subst f; simp [prefixLoad,Net.change,a]
  simp only [Net.change,if_neg ef,add_zero,prefixLoad,Fin.val_succ,Fin.val_castSucc]
  have q : f.1.val < e.1.val + 1 ∧ uses p f ↔ f.1.val < e.1.val ∧ uses p f := by
    refine ⟨fun h => ⟨?_,h.2⟩,fun h => ⟨Nat.lt_succ_of_lt h.1,h.2⟩⟩
    have ne : f.1.val ≠ e.1.val := by
      intro b
      have u : f.1 = e.1 := Fin.ext b
      have v := h.2
      unfold uses at a v
      rw [u] at v
      exact ef (Prod.ext u.symm (Prod.ext (a.1.symm.trans v.1) (a.2.symm.trans v.2)))
    omega
  simp only [q]

lemma build (M : ℕ) (p : Path V n) (d : Fin (n+1)) :
    (net w M).Walk (0,p 0) (d,p d) (prefixLoad p d) := by
  induction d using Fin.induction with
  | zero =>
    rw [show prefixLoad p 0 = fun _ => 0 by funext; simp [prefixLoad]]
    exact Net.Walk.start _
  | succ i ih =>
    let e : Edge V n := (i,p i.castSucc,p i.succ)
    have a : uses p e := ⟨rfl,rfl⟩
    have b := add_load p e a
    change prefixLoad p i.succ = _ at b
    rw [b]
    exact Net.Walk.more e ih

lemma read {M : ℕ} {a b : Node V n} {h : Edge V n → ℤ}
    (r : (net w M).Walk a b h) (init : a.1 = 0) :
    ∃ p : Path V n, p 0 = a.2 ∧ p b.1 = b.2 ∧ h = prefixLoad p b.1 := by
  induction r with
  | start =>
    refine ⟨fun _ => a.2,rfl,rfl,?_⟩
    funext; simp [prefixLoad,init]
  | @more f e _ ih =>
    obtain ⟨p,u,v,rfl⟩ := ih
    change p e.1.castSucc = e.2.1 at v
    let p' : Path V n := fun j => if j = e.1.succ then e.2.2 else p j
    have diff : e.1.castSucc ≠ e.1.succ := by intro h; have r := congrArg Fin.val h; simp at r
    have h0 : p' 0 = a.2 := by
      have hne : (0 : Fin (n+1)) ≠ e.1.succ := by intro z; have t := congrArg Fin.val z; simp at t
      simp [p',u,hne]
    have a' : uses p' e := ⟨by simpa [p',diff] using v,by simp [p']⟩
    have before : prefixLoad p' e.1.castSucc = prefixLoad p e.1.castSucc := by
      funext g
      by_cases h : g.1.val < e.1.val
      · have lo : g.1.castSucc ≠ e.1.succ := by
          intro m;have u' := congrArg Fin.val m; simp only [Fin.val_castSucc,Fin.val_succ] at u';omega
        have hi : g.1.succ ≠ e.1.succ := by
          intro m;have u' := congrArg Fin.val m; simp only [Fin.val_succ] at u';omega
        simp [prefixLoad,uses,p',lo,hi]
      · simp [prefixLoad,h]
    refine ⟨p',h0,a'.2,?_⟩
    change Net.change (prefixLoad p e.1.castSucc) e 1 = prefixLoad p' e.1.succ
    rw [add_load p' e a',before]


variable [Fintype C]

def Carries (src : C → V) (z : V) (m H : ℕ) : Prop :=
  ∃ p : C × Fin m → Path V n,
    (∀ t, p t 0 = src t.1 ∧ p t (Fin.last n) = z) ∧
    ∀ e l, cap w e = some l →
      (∑ t, if uses (p t) e then (1 : ℤ) else 0) ≤ (H:ℤ)*l

lemma realize (src : C → V) (z : V) {m H : ℕ} (hp : 0 < H)
    (t : Carries w src z m H) :
    (net w (Fintype.card C * m)).Bundle (fun c => (0,src c)) (Fin.last n,z) m H := by
  obtain ⟨p,a,h⟩ := t
  refine ⟨fun t => prefixLoad (p t) (Fin.last n),?_,?_⟩
  · intro t
    have q := build w (Fintype.card C * m) (p t) (Fin.last n)
    rw [(a t).1,(a t).2] at q
    exact q
  · intro e
    simp_rw [final_load]
    cases c : cap w e with
    | some l => simpa [net,c] using h e l c
    | none =>
      have k : (∑ t, if uses (p t) e then (1:ℤ) else 0) ≤
          ∑ _ : C × Fin m, (1:ℤ) := sum_le_sum (by intro i _;split <;> simp)
      apply k.trans
      have le : Fintype.card C * m ≤ H * (Fintype.card C * m) := Nat.le_mul_of_pos_left _ hp
      simp only [net,c,Option.getD_none,sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,
        nsmul_eq_mul,mul_one]
      exact_mod_cast le

lemma extract (src : C → V) (z : V) {m H M : ℕ}
    (t : (net w M).Bundle (fun c => (0,src c)) (Fin.last n,z) m H) :
    Carries w src z m H := by
  obtain ⟨r,a,h⟩ := t
  choose p start finish shape using fun t => read w (a t) rfl
  refine ⟨p,fun t => ⟨start t,finish t⟩,?_⟩
  intro e l c
  have q := h e
  simp only [shape,final_load,net,c,Option.getD_some] at q
  exact q

theorem reduce [Fintype V] (src : C → V) (z : V) {m H q : ℕ}
    (sep : ∀ c, src c ≠ z) (hp : 0 < H)
    (mp : 0 < m) (scale : H*q ≤ m) (t : Carries w src z m H) :
    Carries w src z q 1 := by
  have b := realize w src z hp t
  refine extract w src z ((net w _).compress _ _ ?_ mp scale b)
  intro c e
  exact sep c (congrArg Prod.snd e)


end Word
end Cutoff.Network
end
#print axioms Cutoff.Network.Word.build
#print axioms Cutoff.Network.Word.read

#print axioms Cutoff.Network.Word.reduce
