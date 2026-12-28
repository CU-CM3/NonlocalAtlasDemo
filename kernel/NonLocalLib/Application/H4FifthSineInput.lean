module

public import NonLocalLib.Application.H4FifthSineBasis
public import NonLocalLib.Application.H4FifthContinuousSource
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# The source assumptions on the open interval and their closed representatives
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H4.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.InverseClock
open NonLocalLib.Application H6Laplace H6Generator H6Memory H6Slope H6Expectation
open Real Modes NonLocalLib.Application.H4.Fifth.Unique
namespace Interval
namespace Sine
variable {M : ℝ} {ν : Measure (Icc 0 M)} [IsFiniteMeasure ν]

/-- Continuous initial data, continuous first derivative to the ends,
and continuous second derivative inside (0,M). The source belongs to
L² and its sine expansion converges absolutely and uniformly. -/
structure Datum (hM : 0 < M) (ν : Measure (Icc 0 M)) (g : C(Icc 0 M,ℝ))
    (v : Icc 0 M → ℝ) : Prop where
  measure : ν = domain hM
  initial : InteriorProfile 0 M hM (fun _ => 1) g v
  source : ContinuousOn v {z : Icc 0 M | z.val ∈ Ioo 0 M}
  squared : MemLp v 2 ν
  absolute : ∃ A : Icc 0 M → ℝ, TendstoUniformly (fun k z =>
    ∑ n ∈ Finset.range k, |(∫ w, mode M n w * v w ∂ν) * mode M n z|) A atTop

namespace Datum

variable {hM : 0 < M} {g : C(Icc 0 M,ℝ)} {v : Icc 0 M → ℝ} (d : Datum hM ν g v)
include d

-- claim: H4-t4-1@1
/-- The initial Laplacian obtains a continuous representative with
zero endpoint values from its series. All Hilbert basis and modal
identities are derived for the full normalized sine family. -/
theorem prepare : ∃ B : HilbertBasis ℕ ℝ (Lp ℝ 2 ν), ∃ y : C(Icc 0 M,ℝ),
    Spectrum.Regular (spectrum hM) B g y ∧
    (∀ z : Icc 0 M, z.val ∈ Ioo 0 M → y z = v z) ∧
    y (projIcc 0 M hM.le 0) = 0 ∧ y (projIcc 0 M hM.le M) = 0 := by
  let : ν.IsOpenPosMeasure := d.measure.symm ▸ domain_support hM
  obtain ⟨B,hB⟩ := complete_basis hM d.measure
  let w := d.squared.toLp v
  have hw : ⇑w =ᵐ[ν] v := d.squared.coeFn_toLp
  have hc (n : ℕ) : ⟪B n,w⟫ = ∫ z, mode M n z * v z ∂ν := hB.measurement n w v hw
  have ha : ∃ A : Icc 0 M → ℝ, TendstoUniformly
      (fun k z => ∑ n ∈ Finset.range k, |⟪B n,w⟫ * mode M n z|) A atTop := by
    simp_rw [hc]
    exact d.absolute
  obtain ⟨y,hy,hz⟩ := hB.extension w ha
  have hy' : ⇑y =ᵐ[ν] v := by
    have hi : ⇑(embed ν y) =ᵐ[ν] y := ContinuousMap.coeFn_toLp ν y
    rw [hy] at hi
    exact hi.symm.trans hw
  have he : EqOn y v {z : Icc 0 M | z.val ∈ Ioo 0 M} :=
    Measure.eqOn_open_of_ae_eq (ae_restrict_of_ae hy')
      (isOpen_Ioo.preimage continuous_subtypeVal) y.continuous.continuousOn d.source
  refine ⟨B,y,⟨d.measure,hB,gap hM,?_,?_⟩,fun z h => he h,?_,?_⟩
  · obtain ⟨hl,hr,p,hp,hd,hi⟩ := d.initial
    refine ⟨hl,hr,p,hp,hd,fun z h => ?_⟩
    have hm : (projIcc 0 M hM.le z).val ∈ Ioo 0 M := by
      rw [projIcc_of_mem _ (Ioo_subset_Icc_self h)]
      exact h
    exact (hi z h).congr_deriv (he hm).symm
  · have hh (n : ℕ) : coefficient B n y = ⟪B n,w⟫ := by
      change ⟪B n,embed ν y⟫ = _
      rw [hy]
    simp_rw [hh]
    exact ha
  · exact hz _ (fun n => by rw [unclamp hM n (left_mem_Icc.mpr hM.le),wave,mul_zero,
      sin_zero,mul_zero])
  exact hz _ (fun n => by rw [unclamp hM n (right_mem_Icc.mpr hM.le),wave,right_sin hM,mul_zero])

#print axioms prepare

end Datum
end Sine
end Interval

end NonLocalLib.Application.H4.Fifth
