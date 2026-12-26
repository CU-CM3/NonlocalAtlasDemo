module

public import NonLocalLib.Application.E5HarmonicResults
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · The L¹-valued derivative and its representative

We use a single representative on the entire positive half-line.
Its Bochner primitive recovers every increment. The chosen value at
exceptional times, where classical differentiability is not asserted,
is given by Lean's zero convention for deriv.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Velocity
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace

open E5Harmonic

open E6Continue E6Continue.Spectral E6TimePairing Module FourierTransform
open scoped ContDiff ComplexConjugate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b r s : ℝ} {φ ψ : E → ℝ} {ξ z : E}
    {f g : State E} {U V : ℝ≥0 → State E}
    {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}


/-- The representative of the distributional derivative used in (5.7). -/
def velocity (U : ℝ≥0 → State E) (t : ℝ) := deriv (fun s => U s.toNNReal) t

omit [Nontrivial E] in
/-- At every differentiability time, the derivative is bounded by
a one-sided bound on increments from that very time. -/
theorem right_bound {F : ℝ → State E} {L t : ℝ} (hL : 0 ≤ L)
    (hi : ∀ r ≥ t, ‖F r - F t‖ ≤ L*(r-t)) :
    ‖deriv F t‖ ≤ L := by
  by_cases hd : DifferentiableAt ℝ F t
  · have hl := hd.hasDerivAt.tendsto_slope.mono_left
      (show 𝓝[>] t ≤ 𝓝[≠] t from nhdsWithin_mono _ (fun _ h => ne_of_gt h))
    apply le_of_tendsto hl.norm
    filter_upwards [self_mem_nhdsWithin] with r hr
    have ht : t < r := hr
    rw [slope_def_module,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (sub_pos.mpr ht)),inv_mul_le_iff₀ (sub_pos.mpr ht),mul_comm]
    exact hi r ht.le
  rw [deriv_zero_of_not_differentiableAt hd,norm_zero]
  exact hL

theorem estimate (hm : 0 < m) (hn : m ≠ 1) (hu : Boundary m f U) (t : ℝ) (ht : 0 < t) :
    ‖velocity U t‖ ≤ 2 * ‖f‖ / (|m-1| * t) := by
  obtain ⟨_,T,hT,h⟩ := nonlinear_increment (volume : Measure E) oneOrder
    (coefficient_pos (E := E) oneOrder) hm hn
  apply right_bound (by positivity)
  intro r hr
  simp only [hu.identify hm hT]
  exact (h f).2 t t r ht le_rfl hr

/-- One velocity serves all intervals, with no singular part. -/
def Derivative (U : ℝ≥0 → State E) (Q : ℝ → State E) :=
  ∀ a > (0:ℝ),
    MemLp Q ⊤ (volume.restrict (Ioi a)) ∧
    (∀ b ≥ a, U b.toNNReal = U a.toNNReal + ∫ t in a..b, Q t) ∧
    ∀ᵐ t ∂volume.restrict (Ioi a), HasDerivAt (fun r => U r.toNNReal) (Q t) t

theorem derivative (hm : 0 < m) (hu : Boundary m f U) : Derivative U (velocity U) := by
  obtain ⟨P,hP⟩ := hu.input
  intro a ha
  obtain ⟨_,hr⟩ := hP.regular oneOrder (coefficient_pos oneOrder) hm ha
  obtain ⟨Q,hQ,hi,hd⟩ := hr.velocity
  have he : Q =ᵐ[volume.restrict (Ioi a)] velocity U :=
    hd.mono fun _ h => h.deriv.symm
  refine ⟨hQ.ae_eq he,?_,?_⟩
  · intro b hb
    refine (hi b hb).trans ?_
    rw [intervalIntegral.integral_of_le hb,intervalIntegral.integral_of_le hb]
    exact congrArg (U a.toNNReal + ·) (integral_congr_ae
      (he.filter_mono (ae_mono (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl))))
  filter_upwards [he,hd] with t h h'
  rw [← h]
  exact h'

#print axioms derivative
#print axioms estimate

end NonLocalLib.Application.E5Velocity
