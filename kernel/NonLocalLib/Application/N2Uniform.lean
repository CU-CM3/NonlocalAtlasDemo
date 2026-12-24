module

public import NonLocalLib.Application.N2Dirichlet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ : ℝ} {u v : E → ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

omit [Nontrivial E] in
/-- Subdividing every bond into m equal segments compares the full-space
energy with that at horizon δ/m, without changing the radial profile. -/
theorem divide_horizon (p : Profile E k) (h : 0 < δ)
    (hu : Interior Ω u) (m : ℕ) (hm : 0 < m) :
    energy univ u k δ ≤ energy univ u k (δ / m) := by
  have M : 0 < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨R, b⟩ := Horizon.bounds hu.smooth hu.compact
  let d := finrank ℝ E
  let F := fun z : E => scaled d k δ ‖z‖ * shift univ u z
  have L : Integrable F := smooth_finite p b h hu.compact
  have R := smooth_finite p b (div_pos h M) hu.compact
  have bound (z : E) : (m : ℝ) ^ d * F ((m : ℝ) • z) ≤
      scaled d k (δ / m) ‖z‖ * shift univ u z := by
    unfold F
    rw [← mul_assoc]
    have fs := shift_mul hu.square MeasurableSet.univ convex_univ hm z
    rw [← Nat.cast_smul_eq_nsmul ℝ m] at fs
    refine (mul_le_mul_of_nonneg_left fs
      (mul_nonneg (by positivity) (scaled_pos p h _))).trans_eq ?_
    rw [scaled, scaled, norm_smul, Real.norm_of_nonneg M.le,
        show (m : ℝ) * ‖z‖ / δ = ‖z‖ / (δ / m) by field_simp,
        div_pow, pow_add]
    field_simp
    rw [pow_add]
    ring
  have b := integral_mono ((L.comp_smul M.ne').const_mul ((m : ℝ) ^ d)) R bound
  rw [integral_const_mul, Measure.integral_comp_smul_of_nonneg volume F _ (hR := M.le),
    smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (by positivity : (m : ℝ) ^ d ≠ 0), one_mul] at b
  exact b

theorem smooth_full_bound (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1)) (h : 0 < δ) (hu : Interior Ω u) :
    energy univ u k δ ≤ localEnergy (jet hu) (jet hu) := by
  obtain ⟨a, c, core⟩ := core_of_profile p mono
  obtain ⟨σ, m⟩ := Regional.margin o hu.compact hu.inside
  obtain ⟨R, b⟩ := Horizon.bounds hu.smooth hu.compact
  let r (n : ℕ) := δ / ((n+1 : ℕ) : ℝ)
  have pos (n) : 0 < r n := by unfold r; positivity
  have lim : Tendsto r atTop (𝓝 0) := by
    simpa only [r, Nat.cast_add, Nat.cast_one, mul_one_div, mul_zero] using
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul δ
  rw [← interior_green o hu hu]
  apply ge_of_tendsto (smooth_pair core o bounded p pos lim hu hu)
  filter_upwards [lim.eventually (gt_mem_nhds m.pos)] with n hn
  have i := smooth_finite p b (pos n) hu.compact
  rw [source_eq_full o.measurableSet p m (pos n) hn hu.square hu.square i i,
    BondScale.diagonal, ← energy_eq_form MeasurableSet.univ hu.square core p.measurable (pos n) i]
  exact divide_horizon p h hu (n + 1) (Nat.succ_pos n)

variable {U V : Jet E}

/-- The same Poincaré constant controls the closed local energy space. -/
theorem dirichlet_poincare (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ U ∈ dirichlet Ω, ‖U.1‖ ^ 2 ≤ C * localEnergy U U := by
  obtain ⟨a, c, core⟩ := core_of_profile p mono
  obtain ⟨C, hC, est⟩ := volumePoincare o bounded p mono
  refine ⟨C, hC, fun U hU => ?_⟩
  obtain ⟨u, hu, lu⟩ := smooth_density hU
  apply le_of_tendsto_of_tendsto (lu.fst_nhds.norm.pow 2) ((energy_cont lu lu).const_mul C)
  filter_upwards with n
  obtain ⟨M, b⟩ := Horizon.bounds (hu n).smooth (hu n).compact
  let r (j : ℕ) := 1 / ((j : ℝ) + 1)
  have pos (j) : 0 < r j := by unfold r; positivity
  have lim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have l := smooth_pair core o bounded p pos lim (hu n) (hu n)
  rw [interior_green o (hu n) (hu n)] at l
  apply ge_of_tendsto (l.const_mul C)
  filter_upwards [lim.eventually (gt_mem_nhds zero_lt_one)] with j hj
  have z := smooth_trial o.measurableSet p b (pos j) (hu n).compact (hu n).inside
  rw [SourceForm.diagonal]
  change ‖(hu n).square.asLp‖ ^ 2 ≤ _
  rw [Square.norm_sq]
  exact est _ ⟨pos j, hj.le⟩ _ z.square z.outside z.finite

end NonLocalLib.Application.N2
