module

public import NonLocalLib.Application.G5FirstDifferences
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# G5, approximation by finitely many cells

On a fixed partition the coarse signals range over a bounded family of finitely many cell values. Control the error by local oscillations.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)

theorem sample_point (hu : SummableField u) (hv : SummableField v) (s : MeasurableSet S)
    (meas : MeasurableSet A) (finite : volume A ≠ ⊤) (size : L ≤ volume.real A)
    (hx : x ∈ S) (sub : A ⊆ S) (near : A ⊆ closedBall x R)
    (sample : |(∫ y in A, u y) - ∫ y in A, v y| ≤ R * L) :
    L * |u x - v x| ≤ oscillation S u R x + oscillation S v R x + L * R := by
  have bound (w : E → ℝ) (hw : SummableField w) :
      |(∫ y in A, w y) - volume.real A * w x| ≤ oscillation S w R x := by
    have hh := norm_integral_le_integral_norm (μ:=volume.restrict A) (fun y => w y - w x)
    simp only [Real.norm_eq_abs,integral_sub (f:=w) (g:=fun _ => w x) hw.finite.integrableOn
      (integrableOn_const finite),setIntegral_const,smul_eq_mul] at hh
    exact hh.trans (cell hw s meas hx sub near)
  refine (mul_le_mul_of_nonneg_right size (abs_nonneg _)).trans ?_
  rw [← abs_of_nonneg (measureReal_nonneg (μ:=volume) (s:=A)),← abs_mul,mul_sub]
  have hb := abs_sub_le (volume.real A*u x) (∫ y in A, u y) (volume.real A*v x)
  have hc := abs_sub_le (∫ y in A, u y) (∫ y in A, v y) (volume.real A*v x)
  rw [abs_sub_comm (volume.real A*u x) (∫ y in A, u y)] at hb
  linarith only [hb,hc,sample,bound u hu,bound v hv]

theorem sample_global (reg : Regular S K κ) (hr : R ∈ Ioc (0 : ℝ) 1)
    {T : Set E} (centers : T ⊆ K) (cover : K ⊆ ⋃ y ∈ T, ball y (R / 2))
    (hu : SummableField u) (hv : SummableField v) (ou : ∀ x ∉ K, u x = 0) (ov : ∀ x ∉ K, v x = 0)
    (sample : ∀ y ∈ T, |(∫ z in tests S R y, u z) - ∫ z in tests S R y, v z| ≤
      R * (κ * R ^ finrank ℝ E)) :
    (κ * R ^ finrank ℝ E) * total (fun x => u x - v x) ≤
      scatter S u R + scatter S v R + volume.real K * (κ * R ^ finrank ℝ E * R) := by
  let C := κ * R ^ finrank ℝ E
  let W := K.indicator (fun _ => C * R)
  have bd (x : E) : C * |u x - v x| ≤
      oscillation S u R x + oscillation S v R x + W x := by
    by_cases hx : x ∈ K
    · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (cover hx)
      have near : tests S R y ⊆ closedBall x R := by
        intro z hz
        exact mem_closedBall.mpr ((dist_triangle z y x).trans (by
          rw [dist_comm y x]
          linarith only [mem_ball.mp hxy, mem_ball.mp hz.2]))
      rw [show W x = C * R from indicator_of_mem hx _]
      exact sample_point hu hv reg.region (reg.region.inter measurableSet_ball)
        (tests_finite _ _ _) (reg.thick y (centers hy) R hr) (reg.inside hx)
        inter_subset_left near (sample y hy)
    rw [ou x hx, ov x hx, show W x = 0 from indicator_of_notMem hx _]
    simp only [sub_zero, abs_zero, mul_zero, add_zero]
    exact add_nonneg (oscillation_nonneg _ _ _ _) (oscillation_nonneg _ _ _ _)
  have first := oscillation_integrable hu reg.region R
  have second := oscillation_integrable hv reg.region R
  have last : Integrable W := (integrableOn_const
    (C := C * R) reg.bounded.measure_lt_top.ne).integrable_indicator reg.measurable
  have result := integral_mono (((hu.finite.sub hv.finite).abs).const_mul C)
    ((first.add second).add last) bd
  change (∫ x, C * |u x - v x|) ≤ ∫ x, oscillation S u R x + oscillation S v R x + W x at result
  rw [integral_const_mul, integral_add (f:=fun x => oscillation S u R x + oscillation S v R x) (first.add second) last,
    integral_add first second, ← scatter_eq hu reg.region, ← scatter_eq hv reg.region] at result
  unfold W at result
  rw [integral_indicator reg.measurable, setIntegral_const, smul_eq_mul] at result
  exact result

def SummableField.asLp (hu : SummableField u) : Lp ℝ 1 vol :=
  (memLp_one_iff_integrable.mpr hu.finite).toLp u

theorem SummableField.coe_asLp (hu : SummableField u) :
    ⇑hu.asLp =ᵐ[volume] u := (memLp_one_iff_integrable.mpr hu.finite).coeFn_toLp

theorem dist_eq_total (hu : SummableField u) (hv : SummableField v) :
    dist hu.asLp hv.asLp = total (fun x => u x - v x) := by
  rw [dist_eq_norm, L1.norm_eq_integral_norm, total]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub hu.asLp hv.asLp, hu.coe_asLp, hv.coe_asLp] with x h h₁ h₂
  rw [h, Pi.sub_apply, h₁, h₂, Real.norm_eq_abs]

theorem sample_bound (hu : SummableField u) (A : Set E) :
    |∫ x in A, u x| ≤ total u := by
  refine (show |∫ x in A, u x| ≤ ∫ x in A, |u x| from ?_).trans
    (setIntegral_le_integral hu.finite.abs (Eventually.of_forall fun _ => abs_nonneg _))
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ:=volume.restrict A) u

#print axioms sample_point
#print axioms sample_global
#print axioms SummableField.coe_asLp
#print axioms dist_eq_total
#print axioms sample_bound

end NonLocalLib.Application.G5.Variation

namespace NonLocalLib.Application.G5.Variation
open MeasureTheory Filter Topology Set Metric Module
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open NonLocalLib.Kernel.BondScale (increment Regular tests tests_finite)
open NonLocalLib.Application.G6.Physical
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D S K A : Set E} {ρ : E → ℝ}
    {a b c : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
    {V : Finset E} {R δ L B M r κ : ℝ} {x h k : E} {u v : E → ℝ}

local notation "vol" => (volume : Measure E)

theorem resolution (reg : Regular S K κ) (hr : R ∈ Ioc (0 : ℝ) 1)
    {T : Set E} (centers : T ⊆ K) (cover : K ⊆ ⋃ y ∈ T, ball y (R / 2))
    (hu : SummableField u) (hv : SummableField v) (ou : ∀ x ∉ K, u x = 0) (ov : ∀ x ∉ K, v x = 0)
    (sample : ∀ y ∈ T, |(∫ z in tests S R y, u z) - ∫ z in tests S R y, v z| ≤
      R * (κ * R ^ finrank ℝ E)) {P : ℝ}
    (left : scatter S u R ≤ P * R ^ (finrank ℝ E + 1))
    (right : scatter S v R ≤ P * R ^ (finrank ℝ E + 1)) :
    dist hu.asLp hv.asLp ≤ (2 * P / κ + volume.real K) * R := by
  have pos := reg.pos
  have rp := hr.1
  rw [dist_eq_total]
  apply le_of_mul_le_mul_left _ (mul_pos pos (pow_pos rp (finrank ℝ E)))
  apply (sample_global reg hr centers cover hu hv ou ov sample).trans
  refine (add_le_add_left (add_le_add left right) _).trans ?_
  rw [pow_succ]
  apply le_of_eq
  field_simp
  ring

/-- Compactness from the macroscopic estimates. For each R the coarse
bound need only hold eventually. A finite initial segment is harmless. -/
theorem precompact (reg : Regular S K κ) {w : ℕ → E → ℝ}
    (hw : ∀ n, SummableField (w n)) (out : ∀ n x, x ∉ K → w n x = 0)
    {B P : ℝ} (mass_bound : ∀ n, total (w n) ≤ B)
    (coarse : ∀ R ∈ Ioc (0 : ℝ) 1, ∀ᶠ n in atTop,
      scatter S (w n) R ≤ P * R ^ (finrank ℝ E + 1)) :
    IsCompact (closure (range (fun n => (hw n).asLp))) := by
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  apply totallyBounded_iff.mpr
  intro ε hε
  have idlim : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  let C := 2 * P / κ + volume.real K
  have lim : Tendsto (fun t => C * t) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using idlim.const_mul C
  have unit : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨r, hr, small⟩ := (unit.and
    (lim.eventually (gt_mem_nhds hε))).exists
  obtain ⟨N, large⟩ := eventually_atTop.1 (coarse r hr)
  obtain ⟨T, centers, finite, cover⟩ := finite_approx_of_totallyBounded
    (reg.bounded.isCompact_closure.totallyBounded.subset subset_closure) _ (half_pos hr.1)
  let : Fintype T := finite.fintype
  let F (n : ℕ) (i : T) := ∫ x in tests S r i.val, w n x
  let bound (_i : T) := B
  have bounded : TotallyBounded (F '' Ici N) := by
    apply (isCompact_univ_pi (s := fun i => Icc (-(bound i)) (bound i))
      (fun _ => isCompact_Icc)).totallyBounded.subset
    rintro _ ⟨n, _, rfl⟩ i _
    exact abs_le.mp ((sample_bound (hw n) _).trans (mass_bound n))
  let η := r * (κ * r ^ finrank ℝ E)
  have pos : 0 < η := mul_pos hr.1 (mul_pos reg.pos (pow_pos hr.1 _))
  obtain ⟨Y, sub, fin, net⟩ := finite_approx_of_totallyBounded bounded _ pos
  have reps : ∀ y : Y, ∃ n, N ≤ n ∧ F n = y.val := fun y => sub y.property
  choose n hn eq using reps
  have : Finite Y := fin.to_subtype
  let U (j : ℕ) := (hw j).asLp
  refine ⟨U '' (Iio N ∪ range n), ((finite_Iio N).union (finite_range _)).image U, ?_⟩
  rintro _ ⟨j, rfl⟩
  by_cases early : j < N
  · exact mem_iUnion₂.mpr ⟨U j, mem_image_of_mem _ (Or.inl early), mem_ball_self hε⟩
  have late := le_of_not_gt early
  obtain ⟨y, hy, close⟩ := mem_iUnion₂.mp (net (mem_image_of_mem _ late))
  let i : Y := ⟨y, hy⟩
  refine mem_iUnion₂.mpr ⟨U (n i), mem_image_of_mem _ (Or.inr (mem_range_self _)), ?_⟩
  have meet : dist (F j) (F (n i)) < η := by rw [eq]; exact close
  have near (y : E) (hy : y ∈ T) : |(∫ x in tests S r y, w j x) -
      ∫ x in tests S r y, w (n i) x| ≤ η := by
    simpa only [Real.dist_eq] using ((dist_pi_lt_iff pos).mp meet ⟨y, hy⟩).le
  rw [mem_ball]
  exact (resolution reg hr centers cover (hw j) (hw (n i)) (out j) (out (n i))
    near (large j late) (large _ (hn i))).trans_lt small

#print axioms resolution
#print axioms precompact

end NonLocalLib.Application.G5.Variation
