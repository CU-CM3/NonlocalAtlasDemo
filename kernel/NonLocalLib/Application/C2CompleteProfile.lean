module

public import NonLocalLib.Application.C2CompleteSobolev
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# C2 · The radial profile and the L² realization

Equations (5.8)–(5.10) and Proposition 5.6, PDF pp. 26–29.
We allow arbitrary positive horizons, including radii larger
than one. The centered operator acts on an H¹ input by a
Bochner integral of translated L² differences.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C2Complete.Sobolev
open MeasureTheory FourierTransform TemperedDistribution Filter Topology Function Real
open NonLocalLib.Kernel NonLocalLib.Kernel.RadialDerivative
open scoped SchwartzMap LineDeriv RealInnerProductSpace

variable {n : ℕ} {k : ℝ → ℝ} {ε s t : ℝ} {φ : ℝ → ℝ}

/-- Truncate a radial function to the open interaction ball. -/
def restrictProfile (ε : ℝ) (φ : ℝ → ℝ) (r : ℝ) := if r < ε then φ r else 0

/-- The normalization and measurability needed to use (5.8). -/
structure Normalized (n : ℕ) (ε : ℝ) (φ : ℝ → ℝ) : Prop where
  radius : 0 < ε
  measurable : Measurable φ
  nonneg : ∀ r, 0 ≤ r → r < ε → 0 ≤ φ r
  mass : (∫ z in Metric.ball (0 : R n) ε, φ ‖z‖ * ‖z‖^2) = n

/-- A positive dimension ensures that the mass identity itself
forces integrability of the second moment. -/
structure SecondMoment (n : ℕ) (k : ℝ → ℝ) : Prop where
  measurable : Measurable k
  nonneg : ∀ r, 0 ≤ r → 0 ≤ k r
  finite : Integrable (fun z : R n => k ‖z‖ * ‖z‖^2)
  mass : (∫ z : R n, k ‖z‖ * ‖z‖^2) = n

theorem cut_integrand (ε : ℝ) (φ : ℝ → ℝ) (u : R n → ℝ) :
    (fun z => restrictProfile ε φ ‖z‖ * u z) =
      (Metric.ball (0 : R n) ε).indicator (fun z => φ ‖z‖ * u z) := by
  funext z
  simp [Set.indicator, restrictProfile, ite_mul]

theorem Normalized.second (H : Normalized n ε φ) (hn : 0 < n) :
    SecondMoment n (restrictProfile ε φ) := by
  have mass : (∫ z : R n, restrictProfile ε φ ‖z‖ * ‖z‖^2) = n := by
    rw [cut_integrand ε φ (fun z => ‖z‖^2), integral_indicator measurableSet_ball, H.mass]
  refine ⟨Measurable.ite (measurableSet_lt measurable_id measurable_const) H.measurable
    measurable_const, ?_, ?_, mass⟩
  · intro r hr
    unfold restrictProfile
    split
    · exact H.nonneg r hr ‹_›
    · exact le_rfl
  · by_contra h
    rw [integral_undef h] at mass
    exact (Nat.cast_pos.mpr hn : (0:ℝ) < n).ne mass

theorem Normalized.moment (_H : Normalized n ε φ)
    (h : IntegrableOn (fun z : R n => φ ‖z‖ * ‖z‖^((1:ℝ)+s)) (Metric.ball 0 ε)) :
    Integrable (moment (E := R n) (restrictProfile ε φ) s) := by
  unfold RadialDerivative.moment
  rw [cut_integrand ε φ (fun z : R n => ‖z‖^((1:ℝ)+s))]
  exact h.integrable_indicator measurableSet_ball

theorem SecondMoment.order_one (H : SecondMoment n k) :
    Integrable (moment (E := R n) k 1) := by
  unfold moment
  simpa only [one_add_one_eq_two, Real.rpow_two] using H.finite

theorem shrinking {Φ : ℝ → ℝ → ℝ} (hn : 0 < n) (h : ∀ ε > 0, Normalized n ε (Φ ε)) :
    Shrinking (R n) (fun ε => restrictProfile ε (Φ ε)) := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ) < 1 by norm_num))] with δ hδ hδ'
  have H := (h δ hδ).second hn
  have stop : ∀ r, δ ≤ r → restrictProfile δ (Φ δ) r = 0 :=
    fun r hr => ite_eq_right (not_lt.mpr hr)
  exact ⟨⟨H.measurable,H.nonneg,fun r hr => stop r (le_trans hδ'.le hr.le),
    H.finite,by simpa [R] using H.mass⟩,stop⟩

/-- The actual maps (5.10), in L². Forward denotes the centered
realization, and the negative map acts on reversed differences. -/
def forward (k : ℝ → ℝ) (i : Fin n) : H n 1 →L[ℂ] Data (R n) :=
  fourierInvCLM ℂ (Data (R n)) ∘L orderMap k (frame n i) 1 ∘L
    (coord n 1).toContinuousLinearEquiv.toContinuousLinearMap

def localDerivative (i : Fin n) : H n 1 →L[ℂ] Data (R n) :=
  fourierInvCLM ℂ (Data (R n)) ∘L localComponent (frame n i) ∘L
    (coord n 1).toContinuousLinearEquiv.toContinuousLinearMap

theorem local_dist (u : H n 1) (i : Fin n) :
    (localDerivative i u : 𝓢'(R n, ℂ)) = ∂_{frame n i} u.dist := by
  have h := realize_local (1:ℝ) ((frame n).orthonormal.1 i) (coord n 1 u)
  rw [sub_self, realize_zero, on_coord] at h
  exact h

theorem forward_dist (k : ℝ → ℝ) (i : Fin n) (u : H n 1) :
    (forward k i u : 𝓢'(R n, ℂ)) = (nonlocalDerivative 1 1 k i u).dist := by
  rw [nonlocalDerivative, transport_dist, sub_self, realize_zero]
  rfl

theorem forward_limit {K : ℝ → ℝ → ℝ} (h : Shrinking (R n) K) (i : Fin n) (u : H n 1) :
    Tendsto (fun δ => forward (K δ) i u) (𝓝[>] 0) (𝓝 (localDerivative i u)) := by
  have he := (frame n).orthonormal.1 i
  have ht := moving_limit h he
    (tendsto_const_nhds (x := coord n 1 u) (f := 𝓝[>] (0:ℝ)))
  refine ((fourierInvCLM ℂ (Data (R n))).continuous.continuousAt.tendsto.comp ht).congr' ?_
  filter_upwards [h] with δ hδ
  change 𝓕⁻ (component (K δ) _ _) = 𝓕⁻ (orderMap (K δ) _ _ _)
  rw [RadialDerivative.order_one hδ.1]
  rfl

/-- Pointwise estimates used to integrate the physical and
Fourier rows under the same moment condition. -/
theorem odd_bound (H : SecondMoment n k) (i : Fin n) (z : R n) :
    ‖oddWeight k (frame n i) z‖ ≤ k ‖z‖ * ‖z‖ := by
  have hp := H.nonneg _ (norm_nonneg z)
  rw [oddWeight, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hp]
  exact mul_le_mul_of_nonneg_left
    (by simpa only [(frame n).orthonormal.1 i, one_mul] using
      abs_real_inner_le_norm (frame n i) z) hp

theorem odd_measurable (H : SecondMoment n k) (i : Fin n) :
    Measurable (oddWeight k (frame n i)) := by
  have := H.measurable
  unfold oddWeight
  fun_prop

theorem physical_integrable (H : SecondMoment n k) (i : Fin n) (u : Data (R n)) :
    Integrable (row k (frame n i) u) := by
  apply (H.finite.mul_const (2 * π * ‖u‖)).mono'
    ((odd_measurable H i).aestronglyMeasurable.smul
      (continuous_step u).aestronglyMeasurable)
  filter_upwards with z
  change ‖row k (frame n i) u z‖ ≤ _
  rw [row, norm_smul]
  refine (mul_le_mul (odd_bound H i z) (step_norm z u) (norm_nonneg _)
    ((norm_nonneg _).trans (odd_bound H i z))).trans_eq ?_
  ring

#print axioms forward_limit
#print axioms physical_integrable

end NonLocalLib.Application.C2Complete.Sobolev
