module

public import NonLocalLib.Application.H7FifthUniform
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H7 · An integrable half-line correlation for fractional weak coercivity
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H7.Fifth
open NonLocalLib.Application.H7.OneSided
open Real Filter Topology Set MeasureTheory
open scoped RealInnerProductSpace ComplexConjugate NNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {T U : E →ₗ[ℂ] E} {f g u v : E} {z w : ℂ} {K d θ α τ t R r φ : ℝ}
open NonLocalLib.Application.H9Continue
open NonLocalLib.Kernel.SectorIntegral
open Direction Power UnitGrid
open NonLocalLib.Application.H7Continue (b)
variable {X H Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [FiniteDimensional ℝ Y]
  {a : X →ₗ[ℝ] X →ₗ[ℝ] ℝ} {i : X →ₗ[ℝ] H} {V : Submodule ℝ X}
  {B s c F : ℝ} {m : X →ₗ[ℝ] X}
variable {Z : Coordinates H E} {P : Response a i V}
open Slide
variable [CompleteSpace H] {L : Direction i m}
  {Rgt : Direction i (LinearMap.id-m)} {e k : H}
  {m' : X →ₗ[ℝ] X} {M : Direction i m'}
variable {N : ℕ} {h : ℝ} {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {p q a₀ b₀ r₀ : ℝ}


namespace Energy

def profile (q x : ℝ) := x^(q-1) * (x+1)^(q-1)

def cost (q : ℝ) := ∫ x in Ioi (0:ℝ), profile q x

theorem profile_pos (q : ℝ) {x : ℝ} (hx : 0 < x) : 0 < profile q x := by
  unfold profile
  positivity

theorem profile_integrable (hq : q ∈ Ioo (0:ℝ) (1/2)) :
    IntegrableOn (profile q) (Ioi 0) := by
  have hm : Measurable (profile q) := by unfold profile; fun_prop
  have hn : q - 1 ≤ 0 := by linarith [hq.2]
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  apply IntegrableOn.union
  · apply Integrable.mono' ((kernel_int hq.1 0 1).1) hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_of_nonneg (profile_pos q hx.1).le,profile]
    exact mul_le_of_le_one_right (Real.rpow_nonneg hx.1.le _)
      (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [hx.1]) hn)
  apply Integrable.mono' (integrableOn_Ioi_rpow_of_lt
    (show q-1+(q-1) < -1 by linarith [hq.2]) one_pos) hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  have hp : 0 < x := one_pos.trans hx
  rw [Real.norm_of_nonneg (profile_pos q hp).le,profile,Real.rpow_add hp]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp (by linarith) hn)
    (Real.rpow_nonneg hp.le _)

theorem cost_pos (hq : q ∈ Ioo (0:ℝ) (1/2)) : 0 < cost q := by
  have h : 0 ≤ᵐ[volume.restrict (Ioi (0:ℝ))] profile q :=
    (ae_restrict_mem measurableSet_Ioi).mono fun _ hx => (profile_pos q hx).le
  apply (integral_pos_iff_support_of_nonneg_ae h (profile_integrable hq)).mpr
  have hs : Ioi 0 ⊆ Function.support (profile q) := fun _ hx => (profile_pos q hx).ne'
  apply lt_of_lt_of_le _ (measure_mono hs)
  rw [Measure.restrict_apply measurableSet_Ioi,inter_self,Real.volume_Ioi]
  exact ENNReal.zero_lt_top

def lag (q x y : ℝ) := if y < x then (x-y)^(q-1) else 0

theorem lag_nonneg (q x y : ℝ) : 0 ≤ lag q x y := by
  rw [lag]
  split
  · exact Real.rpow_nonneg (by linarith) _
  · exact le_rfl

theorem lag_strict (q : ℝ) {x y : ℝ} (hy : y < x) : 0 < lag q x y := by
  rw [lag,ite_eq_left hy]
  exact Real.rpow_pos_of_pos (sub_pos.mpr hy) _

#print axioms cost_pos

end Energy

end NonLocalLib.Application.H7.Fifth
