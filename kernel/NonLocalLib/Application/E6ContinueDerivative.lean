module

public import NonLocalLib.Application.E6ContinueFubini
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The derivative in the norm topology of L¹

The derivative has a Bochner primitive on every bounded interval
contained in the positive half-line. This also proves that the
distributional derivative has no singular component.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {a b L : ℝ}
    {U Q : ℝ → Lp ℝ 1 μ}

/-- Definition 6.1, including the primitive identity to exclude singular parts. -/
def HasVelocity (μ : Measure X) (a : ℝ) (U : ℝ → Lp ℝ 1 μ) :=
  ∃ Q : ℝ → Lp ℝ 1 μ, MemLp Q ⊤ (volume.restrict (Ioi a)) ∧
    (∀ b ≥ a, U b = U a + ∫ t in a..b, Q t) ∧
    ∀ᵐ t ∂volume.restrict (Ioi a), HasDerivAt U (Q t) t

theorem ray_integrable (hQ : MemLp Q ⊤ (volume.restrict (Ioi a))) (b : ℝ) :
    Integrable Q (volume.restrict (Ioc a b)) :=
  (hQ.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)).integrable le_top

theorem velocity_of_primitive (hQ : MemLp Q ⊤ (volume.restrict (Ioi a)))
    (h : ∀ b ≥ a, U b = U a + ∫ t in a..b, Q t) :
    HasVelocity μ a U := by
  refine ⟨Q,hQ,h,ae_ray ?_⟩
  intro b hb
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).mpr (ray_integrable hQ b)
  rw [ae_restrict_iff' measurableSet_Ioc]
  filter_upwards [hi.ae_hasDerivAt_integral] with t ht h'
  have ht' : t ∈ uIcc a b := by rw [uIcc_of_le hb]; exact Ioc_subset_Icc_self h'
  have hd := ht ht' a left_mem_uIcc
  apply (hd.const_add (U a)).congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds h'.1] with r hr
  exact h r (le_of_lt hr)

theorem Regular.velocity [SigmaFinite μ] [IsSeparable μ] (h : Regular μ a L U) :
    HasVelocity μ a U := by
  obtain ⟨u,q,_,hq,hU,hb,hi⟩ := h
  have he := Sections.essential hq hb
  apply velocity_of_primitive he
  intro b hab
  rw [intervalIntegral.integral_of_le hab,← sub_eq_iff_eq_add']
  obtain ⟨hi',hu⟩ := hi b hab
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (U b) (U a),hU b hab,hU a le_rfl,hu,
    Sections.fubini hi' (ray_integrable he b)] with x hsub hb' ha' hx heq
  have h' := hx.2 b right_mem_uIcc
  rw [intervalIntegral.integral_of_le hab,hb',ha'] at h'
  rw [hsub,Pi.sub_apply,heq,h',add_sub_cancel_left]

#print axioms Regular.velocity

end NonLocalLib.Application.E6Continue
