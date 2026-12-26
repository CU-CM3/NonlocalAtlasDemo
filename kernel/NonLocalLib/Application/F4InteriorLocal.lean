module

public import NonLocalLib.Application.F4FurtherTruncate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, translating and reflecting viscosity inequalities

The lower operator on the negative equals the negative of the upper.
Translations and addition of constants preserve the full test inequality
including convergence of the exterior integral.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


open NonLocalLib.Kernel NonLocalLib.Kernel.Pucci NonLocalLib.Kernel.Fractional

variable {a b σ s C T r R t A B m : ℝ} {u v q : Space n → ℝ}
  {x y z : Space n} {Ω : Set (Space n)}

theorem reflect_mix (a b t : ℝ) : mix a b (-t) = -mix b a t := by
  simp [mix]

theorem reflect_integrand (a b σ : ℝ) (u : X → ℝ) (x z : X) :
    integrand a b σ (-u) x z = -integrand b a σ u x z := by
  have he : delta (-u) x z = -delta u x z := by simp only [delta_eq,Pi.neg_apply]; ring
  rw [integrand,integrand,he,reflect_mix,mul_neg]

theorem reflect_extremal (a b σ : ℝ) (u : X → ℝ) (x : X) :
    extremal a b σ (-u) x = -extremal b a σ u x := by
  unfold extremal
  simp_rw [reflect_integrand]
  rw [integral_neg,mul_neg]

theorem lower_reflected [NeZero n] (hs : 0 < σ) (hs' : σ < 2) (hu : Datum u)
    (hl : ∀ x ∈ Ω, UpperSemicontinuousAt u x)
    (h : UpperTests (extremal b a σ) u (fun _ => -C) Ω) :
    Lower a b σ C (-u) Ω := by
  have hd : Datum (-u) := by
    obtain ⟨M,hM,hm⟩ := hu.finite
    exact ⟨hu.meas.neg,M,hM,fun z => by simpa using hm z⟩
  refine lower_of_bounded hs hs' hd (fun _ hx => (hl _ hx).neg) ?_
  intro x hx r hr hr' q hq he ht
  have h' := h x hx r hr hr' (-q) hq.neg (by simp [he])
    (fun z hz hz' => by simpa using neg_lt_neg (ht z hz hz'))
  have heq : patch (-u) q x r = -patch u (-q) x r := by
    ext z
    simp [patch]
    split <;> simp
  rw [heq,reflect_extremal]
  exact neg_le.mp h'

def recenter (u : X → ℝ) (y : X) (m : ℝ) (z : X) := u (y+z)-m

theorem recenter_integrand (a b σ : ℝ) (u : X → ℝ) (x y z : X) (m : ℝ) :
    integrand a b σ (recenter u y m) x z = integrand a b σ u (y+x) z := by
  rw [integrand,integrand,delta_eq,delta_eq]
  simp only [recenter, add_assoc,add_sub_assoc]
  congr 2
  ring

theorem Lower.recentered (hu : Lower a b σ C u Ω)
    (hd : ball y R ⊆ Ω) (m : ℝ) :
    Lower a b σ C (recenter u y m) (ball (0:X) R) := by
  have hdom (w : X) (hw : w ∈ ball (0:X) R) : y+w ∈ Ω :=
    hd (by simpa using hw)
  refine ⟨(hu.meas.comp (measurable_const.add measurable_id)).sub measurable_const,?_,?_⟩
  · intro x hx
    have hg : ContinuousAt (fun z => y+z) x := by fun_prop
    have h' := (hu.lsc _ (hdom _ hx)).comp hg
    unfold recenter
    simp_rw [sub_eq_add_neg]
    exact h'.add continuousAt_const.lowerSemicontinuousAt
  intro x hx r hr hr' q hq he ht
  let p (w : X) := q (w-y)+m
  have hd' : MapsTo (fun w => w-y) (closedBall (y+x) r) (closedBall x r) := by
    intro w hw
    rw [mem_closedBall,← dist_add_left y,add_sub_cancel]
    exact hw
  have hb : closedBall (y+x) r ⊆ Ω := by
    intro w hw
    simpa using hdom _ (hr' (hd' hw))
  have hp : ContDiffOn ℝ 2 p (closedBall (y+x) r) :=
    (hq.comp (f := fun w => w-y) (by fun_prop) hd').add contDiffOn_const
  have hp' : p (y+x) = u (y+x) := by simp [p,he,recenter]
  have hp'' (w : X) (hw : dist w (y+x) < r) (hw' : w ≠ y+x) : p w < u w := by
    have hdist : dist (w-y) x < r := by
      rw [← dist_add_left y,add_sub_cancel]
      exact hw
    have hne : w-y ≠ x := fun h' => hw' (by rw [← h',add_sub_cancel])
    have hi := ht _ hdist hne
    rw [recenter,add_sub_cancel] at hi
    exact lt_sub_iff_add_lt.mp hi
  have heq : patch (recenter u y m) q x r = recenter (patch u p (y+x) r) y m := by
    ext w
    simp only [patch,recenter,dist_add_left,p,add_sub_cancel_left]
    split <;> ring
  obtain ⟨hi,h⟩ := hu.tests _ (hdom _ hx) _ hr hb p hp hp' hp''
  have hi' : integrand a b σ (patch (recenter u y m) q x r) x =
      integrand a b σ (patch u p (y+x) r) (y+x) := by
    ext z
    rw [heq,recenter_integrand]
  rw [extremal,hi']
  exact ⟨hi,h⟩

#print axioms lower_reflected
#print axioms Lower.recentered

end NonLocalLib.Application.F4.Weak
