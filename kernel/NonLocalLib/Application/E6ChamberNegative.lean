module

public import NonLocalLib.Application.E6ChamberDomination
public import NonLocalLib.Application.E6ChamberCorrection
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The negative correction vanishes in the boundary jump norm
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E5Harmonic E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω

open E6Mild E6MildTests E5Tests
variable {L : Approximation W w}

def removed (L : Approximation W w) (δ : ℝ) (n : ℕ) :=
  partTest (L.a n) δ (L.d n)

theorem negative_trace (hδ : 0 < δ) (hw : ∀ᵐ x, 0 ≤ w x) (L : Approximation W w)
    {V : ℕ → Sobolev E hσ} (hv : ∀ n, Represents (foot (removed L δ n).val) (V n)) :
    Tendsto (fun n => ‖inverse E hσ (V n)‖) atTop (𝓝 0) := by
  have he : Tendsto (fun n => inverse E hσ (L.B n)) atTop (𝓝 (inverse E hσ W)) :=
    ((inverse E hσ).continuous.tendsto W).comp (trace_converges L.tend L.trace)
  let G := fun (n : ℕ) x => foot (L.a n).val x + L.d n
  have hc : ∀ᵐ x, Tendsto (fun n => debt δ (G n x)) atTop (𝓝 0) := by
    filter_upwards [L.point,hw] with x hx hy
    rw [← debt_zero hδ hy]
    exact ((debt_smooth δ).continuous.tendsto _).comp hx
  have hd (n : ℕ) : ∀ᵐ z ∂bond E σ,
      inverse E hσ (V n) z = debt δ (G n z.1) - debt δ (G n z.2) := by
    filter_upwards [(hv n).lift.rep] with z hz
    rw [hz]
    change debt δ (G n z.1) - debt δ (L.d n) - (debt δ (G n z.2) - debt δ (L.d n)) = _
    ring
  apply dominated he
  · have hκ : bond E σ ≪ volume.prod volume := withDensity_absolutelyContinuous _ _
    filter_upwards [ae_all_iff.mpr hd,E6TraceGraph.pairwise hκ hc] with z hz hx
    have ht := hx.1.sub hx.2
    rw [sub_zero] at ht
    exact ht.congr' (Eventually.of_forall fun n => (hz n).symm)
  intro n
  filter_upwards [hd n,(L.rep n).lift.rep] with z hz hy
  rw [hz,hy]
  have h := (debt_lipschitz δ).dist_le_mul (G n z.1) (G n z.2)
  rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] at h
  unfold G at *
  rw [add_sub_add_right_eq_sub] at h
  exact h

end NonLocalLib.Application.E6Cylinder.Trajectories
