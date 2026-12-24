module

public import NonLocalLib.Kernel.BondCells
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compactness in the common L² space

For each resolution choose finitely many balls independently of the
sequence. The vectors of local integrals are totally bounded. Nearby
vectors force nearby functions at that resolution, once the horizon
has become sufficiently small. This proves relative compactness
without a compactness assumption about the original functions.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Metric Set Filter Topology
open scoped RealInnerProductSpace Classical

namespace NonLocalLib.Kernel.BondScale

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S K A : Set E} {u v : E → ℝ} {R κ : ℝ}

theorem Square.memLp (hu : Square u) : MemLp u 2 :=
  (memLp_two_iff_integrable_sq hu.measurable.aestronglyMeasurable).mpr hu.finite

/-- The common pivot space uses the ambient volume measure. -/
def Square.asLp (hu : Square u) : Lp ℝ 2 (volume : Measure E) := hu.memLp.toLp u

theorem Square.coe_asLp (hu : Square u) : ⇑hu.asLp =ᵐ[volume] u := hu.memLp.coeFn_toLp

theorem dist_sq (hu : Square u) (hv : Square v) :
    dist hu.asLp hv.asLp ^ 2 = mass (fun x => u x - v x) := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def, mass]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub hu.asLp hv.asLp, hu.coe_asLp, hv.coe_asLp] with x h h₁ h₂
  rw [real_inner_self_eq_norm_sq, h, Pi.sub_apply, h₁, h₂, Real.norm_eq_abs, sq_abs]

theorem mass_on (s : MeasurableSet K) (out : ∀ x ∉ K, u x = 0) :
    mass u = ∫ x in K, u x ^ 2 := by
  rw [← integral_indicator s, mass]
  apply integral_congr_ae
  filter_upwards with x
  by_cases h : x ∈ K
  · simp [h]
  · simp [h, out x h]

private theorem sample_bound (hu : Square u) (finite : volume A ≠ ⊤) :
    |∫ x in A, u x| ≤ volume.real A + mass u := by
  have pos : 0 ≤ᵐ[volume] fun x => u x ^ 2 := Eventually.of_forall fun _ => sq_nonneg _
  have one : IntegrableOn (fun _ : E => (1 : ℝ)) A := integrableOn_const finite
  have h : IntegrableOn (fun x => 1 + u x ^ 2) A := one.add hu.finite.integrableOn
  rw [← Real.norm_eq_abs]
  apply le_trans (norm_integral_le_of_norm_le h (Eventually.of_forall fun x => ?_))
  · rw [integral_add one hu.finite.integrableOn, setIntegral_const, smul_eq_mul, mul_one]
    exact add_le_add_right (setIntegral_le_integral hu.finite pos) _
  · rw [Real.norm_eq_abs]
    exact abs_le.mpr ⟨by linarith only [sq_nonneg (u x + 1 / 2)],
      by linarith only [sq_nonneg (u x - 1 / 2)]⟩

private theorem resolution (reg : Regular S K κ) (hr : R ∈ Ioc (0 : ℝ) 1)
    {T : Set E} (centers : T ⊆ K) (cover : K ⊆ ⋃ y ∈ T, ball y (R / 2))
    (hu : Square u) (hv : Square v) (ou : ∀ x ∉ K, u x = 0) (ov : ∀ x ∉ K, v x = 0)
    (sample : ∀ y ∈ T, |(∫ z in tests S R y, u z) - ∫ z in tests S R y, v z| ≤
      R * (κ * R ^ finrank ℝ E)) {P : ℝ}
    (left : scatter S u R ≤ P * R ^ (finrank ℝ E + 2))
    (right : scatter S v R ≤ P * R ^ (finrank ℝ E + 2)) :
    dist hu.asLp hv.asLp ^ 2 ≤ (8 * P / κ + 4 * volume.real K) * R ^ 2 := by
  have pos := reg.pos
  have rp := hr.1
  rw [dist_sq]
  apply le_of_mul_le_mul_left _ (mul_pos pos (pow_pos rp (finrank ℝ E)))
  apply (sample_global reg hr centers cover hu hv ou ov sample).trans
  apply le_trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (add_le_add left right) (by norm_num : (0 : ℝ) ≤ 4)) _)
  rw [pow_add]
  apply le_of_eq
  field_simp
  ring

/-- Compactness from the macroscopic estimates. For each R the coarse
bound need only hold eventually. A finite initial segment is harmless. -/
theorem precompact (reg : Regular S K κ) {w : ℕ → E → ℝ}
    (hw : ∀ n, Square (w n)) (out : ∀ n x, x ∉ K → w n x = 0)
    {B P : ℝ} (mass_bound : ∀ n, mass (w n) ≤ B)
    (coarse : ∀ R ∈ Ioc (0 : ℝ) 1, ∀ᶠ n in atTop,
      scatter S (w n) R ≤ P * R ^ (finrank ℝ E + 2)) :
    IsCompact (closure (range (fun n => (hw n).asLp))) := by
  apply TotallyBounded.isCompact_of_isClosed _ isClosed_closure
  apply TotallyBounded.closure
  apply totallyBounded_iff.mpr
  intro ε hε
  have idlim : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  let C := 8 * P / κ + 4 * volume.real K
  have lim : Tendsto (fun t => C * t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa only [zero_pow (by decide : 2 ≠ 0), mul_zero] using (idlim.pow 2).const_mul C
  have unit : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨r, hr, small⟩ := (unit.and
    (lim.eventually (gt_mem_nhds (sq_pos_of_pos hε)))).exists
  obtain ⟨N, large⟩ := eventually_atTop.1 (coarse r hr)
  obtain ⟨T, centers, finite, cover⟩ := finite_approx_of_totallyBounded
    (reg.bounded.isCompact_closure.totallyBounded.subset subset_closure) _ (half_pos hr.1)
  let : Fintype T := finite.fintype
  let F (n : ℕ) (i : T) := ∫ x in tests S r i.val, w n x
  let bound (i : T) := volume.real (tests S r i.val) + B
  have bounded : TotallyBounded (F '' Ici N) := by
    apply (isCompact_univ_pi (s := fun i => Icc (-(bound i)) (bound i))
      (fun _ => isCompact_Icc)).totallyBounded.subset
    rintro _ ⟨n, _, rfl⟩ i _
    exact abs_le.mp ((sample_bound (hw n) (tests_finite S r i.val)).trans
      (add_le_add_right (mass_bound n) _))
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
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  exact (resolution reg hr centers cover (hw j) (hw (n i)) (out j) (out (n i))
    near (large j late) (large _ (hn i))).trans_lt small

/-- The common scale estimate is enough for precompactness along
every horizon sequence with a uniform finite energy bound. -/
theorem compact (reg : Regular S K κ) (conv : Convex ℝ S) {k : ℝ → ℝ} {a c : ℝ}
    (core : Core k a c) {δ : ℕ → ℝ} (pos : ∀ n, 0 < δ n) (lim : Tendsto δ atTop (𝓝 0))
    {w : ℕ → E → ℝ} (hw : ∀ n, Square (w n)) (out : ∀ n x, x ∉ K → w n x = 0)
    (finite : ∀ n, FiniteEnergy S (w n) k (δ n))
    {B M : ℝ} (mass_bound : ∀ n, mass (w n) ≤ B) (bound : ∀ n, energy S (w n) k (δ n) ≤ M) :
    IsCompact (closure (range (fun n => (hw n).asLp))) := by
  apply precompact reg hw out mass_bound (P := (2 / a) ^ (finrank ℝ E + 2) / c * M)
  intro r hr
  have small : Tendsto (fun n => a * δ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using lim.const_mul a
  filter_upwards [small.eventually (gt_mem_nhds hr.1)] with n hn
  have hp := core.radius
  have hc := core.lower
  have h := hr.1
  apply (compare core (pos n) hn.le (hw n) reg.region conv (finite n)).trans
  apply le_trans (mul_le_mul_of_nonneg_left (bound n) (by positivity))
  rw [mul_div_right_comm, mul_pow]
  exact le_of_eq (by ring)

end NonLocalLib.Kernel.BondScale
