module

public import NonLocalLib.Application.E6LocalOrderFlux
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Mass of the local resolvent, including critical fast diffusion
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue.Spectral.LocalOrder
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff RealInnerProductSpace
open E6TimePairing E6Dissipation E6Coercivity E6EulerSpatial
open Variation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r m a b h p q K B s d δ ε A D : ℝ} {φ ψ w v u g f : E → ℝ} {ξ z : E}
    {S M H : ℕ → ℝ} {V : ℕ → E → ℝ}

variable [Nontrivial E] {P Q : Energy (bond E σ)}
    {J : Resolver (volume : Measure E)} {R : ℕ → Resolver (volume : Measure E)}
    {x y : bounded (volume : Measure E)}

open NonLocalLib.Kernel.Cutoff

theorem Approach.dimension (t : Approach m h M S H R) : (finrank ℝ E:ℝ)*(1-m) ≤ 2 := by
  have hd : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  have h (n : ℕ) : (finrank ℝ E:ℝ)*(1 - M n) ≤ S n := by
    have hx := (le_max_left _ _).trans ((div_le_iff₀ hd).mp (t.term n).lower)
    linarith only [hx]
  exact le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul (tendsto_const_nhds.sub t.exponents)) t.orders (Eventually.of_forall h)

theorem LocalStep.mass (t : LocalStep m h w f) (hm : 0 < m)
    (hd : (finrank ℝ E:ℝ)*(1-m) ≤ 2) (hf : Integrable f) :
    (∫ x, w x) = ∫ x, f x := by
  let β : ContDiffBump (0:E) := ⟨1,2,zero_lt_one,one_lt_two⟩
  let D := fun x => h * localOp β x
  obtain ⟨K,hK⟩ := local_bound β.contDiff β.hasCompactSupport
  have hD : Integrable D := (local_int β.contDiff β.hasCompactSupport).const_mul _
  have hC (x : E) : |D x| ≤ |h| * K := by
    unfold D
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hK x) (abs_nonneg _)
  have hF := t.finite.comp_fst (Measure.dirac (0:ℝ))
  rcases lt_or_ge m 1 with hm'|hm'
  · exact E6.criticalMass t.finite hf (exhaust β volume) radius_ge radius_top
      (by norm_num : (0:ℝ) < 2) hm hm' hd hC hD hF.abs (fun z => abs_nonneg _)
        (t.flux hm hf β)
  · obtain ⟨M,_,hM⟩ := t.cap
    exact E6.integrablePowerMass t.finite hf (exhaust β volume) radius_ge radius_top
      (by norm_num : (0:ℝ) < 2) hC hD
      (power_int hm' hF (Measure.quasiMeasurePreserving_fst.ae hM)) (t.flux hm hf β)

end NonLocalLib.Application.E6Continue.Spectral.LocalOrder
