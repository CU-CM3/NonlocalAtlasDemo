module

public import NonLocalLib.Application.F5Minimum
public import NonLocalLib.Application.F5Stability
public import NonLocalLib.Application.F7Charts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F5 · Finiteness and attainment on a bounded Lipschitz domain

For a fixed small translation, the points leaving the domain lie
in Lipschitz strips. Their volume is linear in the translation length.
Together with the lattice argument this gives a finite minimum.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5Finite
open MeasureTheory NonLocalLib.Application.F5 NonLocalLib.Application.F5Stability NonLocalLib.Application.F7Charts
open Filter Topology Set Metric
open scoped ENNReal

variable {n : ℕ} [NeZero n] {Ω E : Set (Space n)} {s : ℝ}

local notation "vol" => (volume : Measure (Space n))

private def near (Ω : Set (Space n)) (c : Space n) (r : ℝ) (z : Space n) :=
  {x | x ∈ lost Ω z ∧ ∃ y ∈ ball c (r/2), dist x y ≤ ‖z‖}

omit [NeZero n] in
private theorem local_bound (hb : Bornology.IsBounded Ω) {c : Space n}
    (d : Chart Ω c) {r : ℝ} (hr : 0 < r) (hsub : ball c (2*r) ⊆ ball c d.R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ z, vol (near Ω c r z) ≤ ENNReal.ofReal (K * ‖z‖) := by
  let U := ball c (d.R + ‖d.v‖)
  have hv : 0 ≤ (vol).real U := ENNReal.toReal_nonneg
  let K := max ((d.L:ℝ) * (vol).real U) ((vol).real Ω / (r/2))
  refine ⟨K, (mul_nonneg (NNReal.coe_nonneg _) hv).trans (le_max_left _ _), fun z => ?_⟩
  by_cases hz : ‖z‖ ≤ r/2
  · have h : near Ω c r z ⊆ ball c d.R ∩ d.h ⁻¹' Icc 0 ((d.L:ℝ)*‖z‖) := by
      rintro x ⟨⟨hx,hz'⟩,y,hy,hxy⟩
      have hc : dist x c < r := by linarith only [hz, mem_ball.mp hy, hxy, dist_triangle x y c]
      have hx' : x ∈ ball c d.R := hsub (mem_ball.mpr (by linarith))
      have hcz : x + z ∈ ball c d.R := by
        apply hsub
        rw [mem_ball]
        have h := dist_triangle_left (x+z) c x
        rw [dist_self_add_right] at h
        linarith
      have h₁ := (d.local_graph x hx').mp hx
      have h₂ := le_of_not_gt (mt (d.local_graph (x+z) hcz).mpr hz')
      have h₃ := d.lip.dist_le_mul x (x+z)
      rw [Real.dist_eq, dist_self_add_right] at h₃
      exact ⟨hx', h₁.le, by linarith only [h₂, (abs_le.mp h₃).2]⟩
    refine (measure_mono h).trans ((d.strip vol _).trans ?_)
    change ENNReal.ofReal _ * vol U ≤ _
    rw [← ENNReal.ofReal_toReal (show vol U ≠ ∞ from measure_ball_lt_top.ne),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
  have hs : near Ω c r z ⊆ Ω := fun _ h => h.1.1
  refine (measure_mono hs).trans ?_
  rw [ENNReal.le_ofReal_iff_toReal_le hb.measure_lt_top.ne
    (mul_nonneg ((mul_nonneg (NNReal.coe_nonneg _) hv).trans (le_max_left _ _)) (norm_nonneg _))]
  change (vol).real Ω ≤ K * ‖z‖
  have h := (div_le_iff₀ (half_pos hr)).mp (show (vol).real Ω / (r/2) ≤ K from le_max_right _ _)
  exact h.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hz)
    ((mul_nonneg (NNReal.coe_nonneg _) hv).trans (le_max_left _ _)))

omit [NeZero n] in
theorem lost_bound (hb : Bornology.IsBounded Ω) (hΩ : LipschitzBoundary Ω) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z, vol (lost Ω z) ≤ ENNReal.ofReal (L * ‖z‖) := by
  classical
  obtain ⟨d,r,t,hr,hs,hcover⟩ := finite_cover hΩ
  choose K hk hbound using fun i => local_bound hb (d i) (hr i) (fun x hx => (hs i x hx).1)
  refine ⟨∑ i ∈ t, K i, Finset.sum_nonneg fun i _ => hk i, fun z => ?_⟩
  have hsub : lost Ω z ⊆ ⋃ i ∈ t, near Ω i.val (r i) z := by
    intro x hx
    obtain ⟨y,hy,hxy⟩ := crossing hx.1 hx.2
    obtain ⟨i,hi,hy'⟩ := hcover y hy
    rw [dist_self_add_right] at hxy
    exact mem_iUnion₂.mpr ⟨i,hi,hx,y,hy',hxy⟩
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hk i) (norm_nonneg _))]
  exact Finset.sum_le_sum fun i _ => hbound i z

theorem finite_seed (hs : 0 < s) (hs' : s < 1)
    (hb : Bornology.IsBounded Ω) (hΩ : LipschitzBoundary Ω) (ext : E ⊆ Ωᶜ) :
    perimeter s Ω E ≠ ∞ := by
  classical
  obtain ⟨L,hl,h⟩ := lost_bound hb hΩ
  have hv : 0 ≤ (vol).real Ω := ENNReal.toReal_nonneg
  have hp : perimeter s Ω Ω ≠ ∞ := by
    refine finite_perimeter hs hs' hΩ.1.measurableSet hl hv fun z => ?_
    split
    · exact h z
    refine (measure_mono (show lost Ω z ⊆ Ω from fun _ h => h.1)).trans ?_
    rw [ENNReal.le_ofReal_iff_toReal_le hb.measure_lt_top.ne (by positivity)]
    change (vol).real Ω ≤ 2 * _
    linarith
  refine ne_top_of_le_ne_top hp ?_
  unfold perimeter
  rw [← lintegral_prod_swap (pairs s Ω Ω)]
  refine lintegral_mono fun z => ?_
  by_cases hx : z.1 ∈ E
  · have hx' : z.1 ∉ Ω := ext hx
    by_cases hy : z.2 ∈ Ω
    · have hy' : z.2 ∉ E := fun h => ext h hy
      simp [pairs, indicator, hx, hx', hy, hy', norm_sub_rev z.2 z.1]
    simp [pairs, indicator, hx', hy]
  simp [pairs, indicator, hx]

-- claim: F5-t3-2@1
/-- Theorem 3.2 with finiteness. The exterior datum itself is a finite
competitor. An arbitrary measurable exterior phase on a bounded
Lipschitz domain therefore has a minimizer of finite perimeter. -/
theorem existence (hs : 0 < s) (hs' : s < 1) (hb : Bornology.IsBounded Ω)
    (hΩ : LipschitzBoundary Ω) (he : MeasurableSet E) (ext : E ⊆ Ωᶜ) :
    ∃ F : Set (Space n), MeasurableSet F ∧ F ∩ Ωᶜ = E ∧ perimeter s Ω F ≠ ∞ ∧
      perimeter s Ω F = sInf (perimeter s Ω '' {G | MeasurableSet G ∧ G ∩ Ωᶜ = E}) := by
  obtain ⟨F,hf,hx,hm,hfin⟩ := F5Minimum.existence s hΩ.1.measurableSet he ext
  exact ⟨F,hf,hx,hfin E he (inter_eq_self_of_subset_left ext) (finite_seed hs hs' hb hΩ ext),hm⟩

#print axioms existence

end NonLocalLib.Application.F5Finite
