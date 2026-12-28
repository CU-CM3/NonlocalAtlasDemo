module

public import NonLocalLib.Application.H5PathGenerator
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Generator commutation implies semigroup commutation

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1710–1711.
DOI 10.1214/13-AOP905.
The generator domain is dense by the orbit-average argument. This
step uses neither a resolvent representation nor an inverse Laplace theorem.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    {r s t u h : ℝ} {x y : B}

namespace Action
variable [CompleteSpace B] (A : Action B) {G : B →L[ℝ] B}

def orbit (x : B) (t : ℝ) := A.T (max t 0) x

def primitive (x : B) (r : ℝ) := ∫ u in (0:ℝ)..r, A.orbit x u

omit [CompleteSpace B] in
theorem orbit_cont (x : B) : Continuous (A.orbit x) :=
  (A.cont x).comp_continuous (continuous_id.max continuous_const) fun _ => le_max_right _ _

theorem primitive_deriv (x : B) (r : ℝ) :
    HasDerivAt (A.primitive x) (A.orbit x r) r :=
  intervalIntegral.integral_hasDerivAt_right ((A.orbit_cont x).intervalIntegrable _ _)
    ((A.orbit_cont x).stronglyMeasurableAtFilter _ _) (A.orbit_cont x).continuousAt

theorem primitive_shift (x : B) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    A.T s (A.primitive x r) = A.primitive x (s+r) - A.primitive x s := by
  have hc := (A.orbit_cont x).intervalIntegrable (μ:=volume)
  unfold primitive
  rw [← (A.T s).intervalIntegral_comp_comm (hc _ _),
    intervalIntegral.integral_interval_sub_left (hc 0 (s+r)) (hc 0 s)]
  have he := intervalIntegral.integral_comp_add_left (a:=0) (b:=r) (A.orbit x) s
  rw [add_zero] at he
  rw [← he]
  apply intervalIntegral.integral_congr
  intro u hu
  have hu' : 0 ≤ u := (uIcc_of_le hr ▸ hu : u ∈ Icc 0 r).1
  simp only [orbit,max_eq_left hu',max_eq_left (add_nonneg hs hu'),A.add hs hu']

theorem primitive_graph (x : B) (hr : 0 ≤ r) :
    A.Graph (A.primitive x r) (A.orbit x r - A.orbit x 0) := by
  have ht := ((A.primitive_deriv x r).tendsto_slope_zero.sub
    (A.primitive_deriv x 0).tendsto_slope_zero).mono_left (nhdsGT_le_nhdsNE 0)
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have h0 : A.primitive x 0 = 0 := by simp [primitive]
  rw [A.primitive_shift x hr (le_of_lt hh),h0,zero_add,add_comm r h,
    sub_zero,← smul_sub,sub_right_comm]

theorem commute (hG : A.Intertwines G) (ht : 0 ≤ t) (x : B) :
    G (A.T t x) = A.T t (G x) := by
  have ha : Tendsto (fun r : ℝ => r⁻¹ • A.primitive x r) (𝓝[>] 0) (𝓝 x) := by
    have h0 : A.primitive x 0 = 0 := by simp [primitive]
    simpa only [h0,sub_zero,zero_add,orbit,max_self,A.unit] using
      (A.primitive_deriv x 0).tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE 0)
  refine tendsto_nhds_unique_of_eventuallyEq
    (G.continuous.continuousAt.tendsto.comp ((A.T t).continuous.continuousAt.tendsto.comp ha))
    ((A.T t).continuous.continuousAt.tendsto.comp (G.continuous.continuousAt.tendsto.comp ha)) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  simp only [Function.comp_apply,map_smul,A.commute_domain hG ht (A.primitive_graph x (le_of_lt hr))]

#print axioms commute

end Action

end NonLocalLib.Application.H5Path
