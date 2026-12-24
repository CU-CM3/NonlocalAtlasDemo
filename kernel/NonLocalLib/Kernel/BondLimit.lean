module

public import NonLocalLib.Kernel.BondWeak
public import NonLocalLib.Kernel.Convergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# First derivatives of cluster points

We use the distributional characterization by L² representatives of
the directional derivatives on compactly supported smooth tests. The
ambient volume is fixed, including for the zero extension of an interval
function. A limit may be constrained both by its support and by a mean.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Metric Set Filter Topology
open scoped ContDiff Classical RealInnerProductSpace

namespace NonLocalLib.Kernel.BondScale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K S : Set E} {w : ℕ → E → ℝ} {δ : ℕ → ℝ} {φ : E → ℝ} {B : ℝ}
    {g : Lp ℝ 2 (volume : Measure E)}

local notation "L²" => Lp ℝ 2 (volume : Measure E)

/-- An ambient L² function has L² weak derivatives on S. Unit directions
include every vector of every orthonormal basis. The two integrals are
over the full space because the test and its derivative vanish off S. -/
def FirstOrder (S : Set E) (g : L²) : Prop :=
  ∀ e : E, ‖e‖ ≤ 1 → ∃ d : L², ∀ φ : E → ℝ, ContDiff ℝ ∞ φ →
    HasCompactSupport φ → tsupport φ ⊆ S →
    (∫ x, d x * φ x) = -(∫ x, g x * fderiv ℝ φ x e)

theorem test_lp (g : L²) (test : Square φ) :
    ⟪g, test.asLp⟫ = ∫ x, g x * φ x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [test.coe_asLp] with x hx
  rw [hx, Real.inner_apply, mul_comm]

theorem limit_test (hw : ∀ n, Square (w n)) (lim : Tendsto (fun n => (hw n).asLp) atTop (𝓝 g))
    (test : Square φ) :
    Tendsto (fun n => ∫ x, w n x * φ x) atTop (𝓝 (∫ x, g x * φ x)) := by
  have ht := lim.inner (𝕜 := ℝ) (tendsto_const_nhds (x := test.asLp))
  simpa only [Square.test, test_lp g test] using ht

/-- The support restriction is closed in the strong L² topology. -/
theorem limit_outside (hw : ∀ n, Square (w n)) (lim : Tendsto (fun n => (hw n).asLp) atTop (𝓝 g))
    (meas : MeasurableSet K) (out : ∀ n x, x ∉ K → w n x = 0) :
    ∀ᵐ x ∂volume, x ∉ K → g x = 0 := by
  let v := Kᶜ.indicator (fun x => g x)
  have hv : Square v := by
    have m : Measurable v := (Lp.stronglyMeasurable g).measurable.indicator meas.compl
    exact ⟨m, (memLp_two_iff_integrable_sq m.aestronglyMeasurable).mp
      ((Lp.memLp g).indicator meas.compl.nullMeasurableSet)⟩
  have zero (n : ℕ) : (∫ x, w n x * v x) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards with x
    by_cases hx : x ∈ K
    · simp [v, hx]
    · simp [out n x hx]
  have gone : (∫ x, g x * v x) = 0 :=
    tendsto_nhds_unique (limit_test hw lim hv) (by simp_rw [zero]; exact tendsto_const_nhds)
  have sq : ‖hv.asLp‖ ^ 2 = 0 := by
    rw [hv.norm_sq, mass, ← gone]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ K <;> simp [v, hx, sq]
  have eq : hv.asLp = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp sq)
  have zeroLp : ⇑hv.asLp =ᵐ[volume] (0 : E → ℝ) := by
    rw [eq]
    exact Lp.coeFn_zero _ _ _
  have aezero := hv.coe_asLp.symm.trans zeroLp
  filter_upwards [aezero] with x hx
  intro h
  simpa only [v, indicator_of_mem (show x ∈ Kᶜ from h), Pi.zero_apply] using hx

/-- A mean over a finite-measure region is a continuous L² test. -/
theorem limit_mean (hw : ∀ n, Square (w n)) (lim : Tendsto (fun n => (hw n).asLp) atTop (𝓝 g))
    (meas : MeasurableSet K) (finite : volume K ≠ ⊤) (zero : ∀ n, (∫ x in K, w n x) = 0) :
    (∫ x in K, g x) = 0 := by
  let v := K.indicator (fun _ => (1 : ℝ))
  have hv : Square v := by
    refine ⟨measurable_const.indicator meas, ?_⟩
    apply ((integrableOn_const (C := (1 : ℝ)) finite).integrable_indicator meas).congr
    filter_upwards with x
    by_cases h : x ∈ K <;> simp [v, h]
  have eq (u : E → ℝ) : (∫ x, u x * v x) = ∫ x in K, u x := by
    rw [← integral_indicator meas]
    apply integral_congr_ae
    filter_upwards with x
    by_cases h : x ∈ K <;> simp [v, h]
  have tested := limit_test hw lim hv
  simp_rw [eq, zero] at tested
  exact tendsto_nhds_unique tested tendsto_const_nhds

private theorem difference_test (hw : ∀ n, Square (w n))
    (lim : Tendsto (fun n => (hw n).asLp) atTop (𝓝 g))
    (finite : volume K ≠ ⊤) (out : ∀ n x, x ∉ K → w n x = 0)
    (mass_bound : ∀ n, mass (w n) ≤ B) (pos : ∀ n, 0 < δ n)
    (shrinks : Tendsto δ atTop (𝓝 0)) (o : IsOpen S)
    (smooth : ContDiff ℝ ∞ φ) (supp : HasCompactSupport φ) (inside : tsupport φ ⊆ S)
    {e : E} (he : ‖e‖ ≤ 1) :
    Tendsto (fun n => ∫ x, quotient S (w n) (δ n) e x * φ x) atTop
      (𝓝 (-(∫ x, g x * fderiv ℝ φ x e))) := by
  obtain ⟨σ, collar⟩ := Regional.margin o supp inside
  obtain ⟨M, b⟩ := Horizon.bounds smooth supp
  have test := square_of_compact smooth.continuous supp
  have der : Square (fun x => fderiv ℝ φ x e) := square_of_compact
    ((smooth.continuous_fderiv (by simp)).clm_apply continuous_const) (supp.fderiv_apply ℝ e)
  have small : Tendsto (fun n => (∫ x, quotient S (w n) (δ n) e x * φ x) +
      ∫ x, w n x * fderiv ℝ φ x e) atTop (𝓝 0) := by
    apply squeeze_zero_norm' (a := fun n => (volume.real K + B) * (M * δ n))
    · filter_upwards [shrinks.eventually (gt_mem_nhds zero_lt_one),
        shrinks.eventually (gt_mem_nhds (half_pos collar.pos))] with n h₁ h₂
      rw [Real.norm_eq_abs]
      apply (abs_test_error (hw n) finite (out n) b collar he (pos n) h₁.le
        (by linarith only [h₂]) test der).trans
      exact mul_le_mul_of_nonneg_right (add_le_add_right (mass_bound n) _)
        (mul_nonneg b.nonneg (pos n).le)
    · simpa only [mul_zero] using (shrinks.const_mul M).const_mul (volume.real K + B)
  simpa only [add_sub_cancel_right, zero_sub] using small.sub (limit_test hw lim der)

/-- Weak derivative witnesses obtained from bounded nonlocal energies.
No bound on local derivatives of the approximants is assumed. -/
theorem first_order (hw : ∀ n, Square (w n)) (lim : Tendsto (fun n => (hw n).asLp) atTop (𝓝 g))
    (finite : volume K ≠ ⊤) (out : ∀ n x, x ∉ K → w n x = 0)
    (mass_bound : ∀ n, mass (w n) ≤ B) (pos : ∀ n, 0 < δ n)
    (shrinks : Tendsto δ atTop (𝓝 0)) (o : IsOpen S) (conv : Convex ℝ S)
    {k : ℝ → ℝ} {a c P : ℝ} (core : Core k a c)
    (hi : ∀ n, FiniteEnergy S (w n) k (δ n)) (upper : ∀ n, energy S (w n) k (δ n) ≤ P) :
    FirstOrder S g := by
  intro e he
  let Q (n : ℕ) := (hw n).quotient S (δ n) e
  let C := 4 * (4 / a) ^ (finrank ℝ E + 2) / c / volume.real (ball (0 : E) 1)
  have nonneg : 0 ≤ C := by
    have ha := core.radius
    have hc := core.lower
    have hv := ball_pos (0 : E) zero_lt_one
    unfold C
    positivity
  have bounded (n : ℕ) : ‖(Q n).asLp‖ ≤ Real.sqrt (C * P) := by
    rw [← Real.sqrt_sq (norm_nonneg (Q n).asLp), (Q n).norm_sq]
    apply Real.sqrt_le_sqrt
    exact (quotient_bound core (pos n) he (hw n) o.measurableSet conv (hi n)).trans
      (mul_le_mul_of_nonneg_left (upper n) nonneg)
  obtain ⟨d, _, repr⟩ := realize bounded
  refine ⟨d, ?_⟩
  intro φ smooth supp inside
  have test := square_of_compact smooth.continuous supp
  rw [← test_lp d test]
  apply repr
  simp_rw [Square.test]
  exact difference_test hw lim finite out mass_bound pos shrinks o smooth supp inside he

/-- Converting compact closure and cluster-point information into the
pathwise compactness interface. The first index map need not be monotone. -/
theorem along {X : Type*} [MetricSpace X] {f : ℕ → X} {D : Set X}
    (closed : IsCompact (closure (range f)))
    (limits : ∀ x, MapClusterPt x atTop f → x ∈ D) : CompactAlong f D := by
  have h : CompactAlong f (closure (range f)) :=
    CompactAt.of_isCompact closed (Eventually.of_forall fun n => subset_closure (mem_range_self n))
  intro ψ hψ
  obtain ⟨χ, x, hχ, _, hx⟩ := h ψ hψ
  exact ⟨χ, x, hχ, limits x (MapClusterPt.of_comp (hψ.comp hχ) hx.mapClusterPt), hx⟩

theorem uniform_of_eventual {f : ℕ → ℝ} {B : ℝ} (h : ∀ᶠ n in atTop, f n ≤ B) :
    ∃ C : ℝ, ∀ n, f n ≤ C := by
  obtain ⟨N, large⟩ := eventually_atTop.1 h
  obtain ⟨C, initial⟩ := ((finite_Iio N).image f).bddAbove
  exact ⟨max B C, fun n => (le_or_gt N n).elim
    (fun hn => (large n hn).trans (le_max_left _ _))
    (fun hn => (initial (mem_image_of_mem f hn)).trans (le_max_right _ _))⟩

theorem core_of_profile [Nontrivial E] {k : ℝ → ℝ}
    (p : Isotropic.Profile E k) (mono : AntitoneOn k (Ioc 0 1)) : ∃ a c, Core k a c :=
  core_of_moment (E := E) p.nonneg p.cutoff mono
    (by rw [p.normalized]; exact Nat.cast_pos.mpr (finrank_pos (R := ℝ) (M := E)))

/-- Relative compactness plus the distributional first derivatives
and support restriction of every cluster point along the sequence. -/
theorem compact_first {κ : ℝ} (reg : Regular S K κ) (o : IsOpen S) (conv : Convex ℝ S)
    {k : ℝ → ℝ} {a c : ℝ} (core : Core k a c) (pos : ∀ n, 0 < δ n)
    (lim : Tendsto δ atTop (𝓝 0)) (hw : ∀ n, Square (w n)) (out : ∀ n x, x ∉ K → w n x = 0)
    (finite : ∀ n, FiniteEnergy S (w n) k (δ n))
    {P : ℝ} (mass_bound : ∀ᶠ n in atTop, mass (w n) ≤ B)
    (bound : ∀ n, energy S (w n) k (δ n) ≤ P) :
    IsCompact (closure (range (fun n => (hw n).asLp))) ∧
      ∀ g, MapClusterPt g atTop (fun n => (hw n).asLp) →
        FirstOrder S g ∧ ∀ᵐ x ∂volume, x ∉ K → g x = 0 := by
  obtain ⟨C, all⟩ := uniform_of_eventual mass_bound
  refine ⟨compact reg conv core pos lim hw out finite all bound, ?_⟩
  intro g cluster
  obtain ⟨ψ, hψ, converges⟩ := cluster.tendsto_subseq
  have data : ∀ n, Square ((w ∘ ψ) n) := fun n => hw (ψ n)
  have outside : ∀ n x, x ∉ K → (w ∘ ψ) n x = 0 := fun n => out (ψ n)
  exact ⟨first_order data converges reg.bounded.measure_lt_top.ne outside (fun n => all (ψ n))
      (δ := δ ∘ ψ) (fun n => pos (ψ n)) (lim.comp hψ.tendsto_atTop) o conv core
      (fun n => finite (ψ n)) (fun n => bound (ψ n)),
    limit_outside data converges reg.measurable outside⟩

end NonLocalLib.Kernel.BondScale
