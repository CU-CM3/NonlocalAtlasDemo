module

public import NonLocalLib.Application.E7FifthFrontSpeed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Comparison up to and beyond the zero set

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–25.
The strictly positive perturbation covers δ and μ simultaneously.
No contact exclusion at the zero set is assumed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {R l : ℝ} {S : Set E} {W : ℝ → E → ℝ}

variable {v g p q h w H ρ σ ℓ m : ℝ} {G : E → ℝ}

def damper (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] (L ρ C : ℝ) :=
  ρ*C+diffusionCost E L ρ+1

theorem front_impossible (hL : 0 < L) (hρ : 0 < ρ)
    (hC : Advances E s c k L ρ M C) (hU : Smooth s c k δ μ L U)
    (hM : (∫ x, U 0 x) ≤ M) (ht : 0 < t)
    (hh : 0 ≤ h) (hw : 0 < w) (hδ : δ ≤ w) (hμ : μ ≤ w)
    (hv : w ≤ U t x) (hG : Gradient (U t) x G)
    (hf : Front L (L*h+w) ρ (U t) x G)
    (hd : ∀ v, HasDerivAt (fun s => U s x) v t →
      2*L*h*ρ*C + damper E L ρ C*w ≤ v) : False := by
  obtain ⟨G',J,hG',hJ,hi,hd'⟩ := hU.eqn _ ht x
  have hGG : G' = G := funext (fun y => (hG' y).unique (hG y))
  subst G'
  have hp := hC.estimate _ _ _ _ _ ⟨hU.shift,hμ.trans hv⟩ hf (hU.space _ ht.le)
    ((hU.mass _ ht.le).trans hM) hi
  have hj := (mul_le_mul_of_nonneg_left (front_trace hL hρ (hw.trans_le hv) hf hJ)
    hU.visc.1).trans (mul_le_mul_of_nonneg_right hδ (by unfold diffusionCost; positivity))
  have hs := hd _ hd'
  unfold damper at hs
  have hc := hC.pos
  linarith only [hs,hj,hp,hw,show 0 ≤ L*h*ρ*C by positivity]

theorem front_comparison (hL : 0 < L) (hρ : 0 < ρ) (hη : 0 < η)
    (hC : Advances E s c k L ρ M C) (hU : Smooth s c k δ μ L U)
    (hM : (∫ x, U 0 x) ≤ M) (hδ : δ ≤ η) (hμ : μ ≤ η) (he : ‖e‖ ≤ 1)
    (h₀ : ∀ z, U 0 z ≤ parabola L ρ b C e 0 z)
    (hT : 0 ≤ T) (x : E) :
    U T x ≤ parabola L ρ b C e T x + pad ρ η x * exp (damper E L ρ C*T) := by
  let D := damper E L ρ C
  have hD : 0 ≤ D := by
    have hc := hC.pos
    unfold D damper diffusionCost
    positivity
  by_contra! hu
  obtain ⟨t,ht,z,m,hm,heq,hup⟩ :=
    front_max hL hρ hη hD hT hU.cont hU.bounded h₀ hu
  let w := (pad ρ η z+m)*exp (D*t)
  let h := ray ρ b C e t z
  have hh : 0 ≤ h := le_max_right _ _
  have hηw : η ≤ w := by
    have hi := (pad_nonneg hη ρ z).trans (le_add_of_nonneg_right hm.le)
    exact hi.trans (le_mul_of_one_le_right (hη.le.trans hi) (one_le_exp (mul_nonneg hD ht.le)))
  have hw := hη.trans_le hηw
  have hv : w ≤ U t z := by rw [heq]; exact le_add_of_nonneg_left (by unfold parabola; positivity)
  obtain ⟨G,_,hg,_⟩ := hU.eqn t ht z
  have hf : Front L (L*h+w) ρ (U t) z G := by
    let σ := η*exp (D*t)
    let m' := m*exp (D*t)
    have hd (y : E) : (pad ρ η y+m)*exp (D*t) = σ*(1+(ρ*‖y‖)^2)+m' := by
      unfold pad σ m'
      ring
    unfold h w
    rw [hd]
    apply front_space hL hρ he (by unfold σ; positivity) (by unfold m'; positivity)
      (hU.nonneg _ ht.le) (hU.bounded _ ht.le) hg
    · rw [heq,hd,add_assoc]
    intro y
    rw [add_assoc,← hd]
    exact hup t ⟨ht.le,le_rfl⟩ _
  apply front_impossible hL hρ hC hU hM ht hh hw (hδ.trans hηw) (hμ.trans hηw) hv hg hf
  intro v hd
  exact front_time hL ht heq (fun s hs => hup s hs z) hd

#print axioms front_comparison

end NonLocalLib.Application.E7Fifth
