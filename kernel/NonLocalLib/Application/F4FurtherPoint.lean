module

public import NonLocalLib.Application.F4FurtherDirections
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F4, point-to-measure for nonlocal viscosity supersolutions

Sliding the tilted Gaussian over the unit parameter ball gives
many low values in the spatial unit ball. This proof bypasses the
concave envelope and does not assume a level estimate.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F4.Weak
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical
open Viscosity

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {a b p σ s L c r R : ℝ} {x y : Space n} {u : Space n → ℝ}

def ceiling (p L : ℝ) := 2 + height p + L*height p*p

theorem ceiling_gt (hp : 0 < p) (hl : 0 < L) : 1 < ceiling p L := by
  have hh := height_pos p
  have ht := mul_pos (mul_pos hl hh) hp
  unfold ceiling
  linarith

def low (u : X → ℝ) (M : ℝ) := ball (0:X) 1 ∩ {z | u z ≤ M}

theorem low_meas (hu : Datum u) (M : ℝ) : MeasurableSet (low u M) :=
  measurableSet_ball.inter (measurableSet_le hu.meas measurable_const)

theorem low_finite (u : X → ℝ) (M : ℝ) : vol (low u M) ≠ ⊤ :=
  measure_ne_top_of_subset inter_subset_left measure_ball_ne_top

theorem Rich.spatial [NeZero n] (h : Rich p L u x y c r) (hc : Contact p u y c x)
    (hu : Datum u) (hp : 0 < p) (hl : 0 < L) (hp' : 32*L < p)
    (hr : 0 < r) (hr' : r ≤ 1) :
    mass n * (r/8)^n ≤ volume.real (low u (ceiling p L) ∩ ball x (r/8)) := by
  have hx := h.localize hc hr hp hp'
  obtain ⟨v,hv⟩ := exists_ne (0:X)
  let w := (5*r/64/‖v‖) • v
  have hw : ‖w‖ = 5*r/64 := by
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
  have hh := h w (norm_ball_ring hr hw.ge (by linarith))
  have hm := ((low_meas hu (ceiling p L)).inter (measurableSet_ball (x := x)
    (ε := r/8))).nullMeasurableSet (μ := vol)
  rw [← (measurePreserving_add_left vol x).measureReal_preimage hm]
  refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (show r/8 ≤ r by linarith) n) (mass_pos n).le) (hh.trans (measureReal_mono ?_ ?_))
  · intro z hz
    have hz' : ‖z‖ < r/8 := by
      linarith [dist_triangle z w 0,dist_zero_right z,dist_zero_right w,mem_ball.mp hz.1]
    have hlx := near_le hz.2 hp hl
    have hG := G_le hp.le (x+z)
    have he := height_pos p
    have hb := mul_le_mul_of_nonneg_left (show r^2 ≤ 1 by nlinarith)
      (show 0 ≤ L*height p*p by positivity)
    refine ⟨⟨mem_ball.mpr ?_,show u (x+z) ≤ ceiling p L from ?_⟩,mem_ball.mpr ?_⟩
    · rw [dist_zero_right]; linarith [norm_add_le x z]
    · unfold slide at hlx
      unfold ceiling
      linarith [hc.offset,sq_nonneg ‖x+z-y‖]
    · rw [dist_eq_norm,add_sub_cancel_left]
      exact hz'
  rw [(measurePreserving_add_left vol x).measure_preimage hm]
  exact measure_ne_top_of_subset inter_subset_right measure_ball_ne_top

def portion (n : ℕ) (p L : ℝ) := mass n / (1 + slope p L)^n

theorem portion_pos (n : ℕ) (hp : 0 < p) (hl : 0 < L) : 0 < portion n p L :=
  div_pos (mass_pos n) (pow_pos (add_pos one_pos (slope_pos hp hl)) _)

theorem point_cover [NeZero n] (hu : Datum u)
    (hp : 0 < p) (hl : 0 < L) (hp' : 32*L < p)
    (h : ∀ y ∈ ball (0:X) 1, ∃ x c r, Contact p u y c x ∧ r ∈ Ioc 0 1 ∧ Rich p L u x y c r) :
    portion n p L ≤ volume.real (low u (ceiling p L)) := by
  let Y := ball (0:X) 1
  choose x c r ht using fun y : Y => h y y.property
  have hr i : 0 < r i/8 := div_pos (ht i).2.1.1 (by norm_num)
  have hs i := (ht i).2.2.spatial (ht i).1 hu hp hl hp' (ht i).2.1.1 (ht i).2.1.2
  have hc : Y ⊆ ⋃ i : Y, ball (i : X) (1*(r i/8)) := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self (mul_pos one_pos (hr _))⟩
  have hv := family_cover measurableSet_ball (low_meas hu (ceiling p L))
    (low_finite _ _) one_pos (slope_pos hp hl) (mass_pos n) hr hs
    (fun i j _ h' => (ht j).2.2.separation (ht j).1 (ht i).1 hp hl (ht j).2.1.1 h') hc
  unfold portion
  have hsl := slope_pos hp hl
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ (V_pos n)).mp
  change mass n * V n ≤ _ at hv
  linarith

#print axioms point_cover

/-- Universal point-to-measure estimate on balls, proved directly for
the whole interval of orders. The low starting point may lie anywhere
in the closed ball of radius eleven. -/
theorem point_to_measure (n : ℕ) [NeZero n] (ha : 0 < a) (hab : a ≤ b) (hs : 0 < s) :
    ∃ M > (1:ℝ), ∃ d > (0:ℝ), ∀ σ ∈ Ico s 2, ∀ u : Space n → ℝ,
      Supersolution a b σ 1 12 u → (∃ z, ‖z‖ ≤ 11 ∧ u z ≤ 1) →
      d ≤ volume.real (low u M) := by
  have hb := ha.trans_le hab
  have hbudget := budget_pos n hb hs
  have hm := mass_pos n
  let L := 32*budget n b s/(a*mass n)
  have hl : 0 < L := by unfold L; positivity
  have hl' : 32*budget n b s ≤ a*L*mass n := by
    unfold L
    field_simp
    exact le_rfl
  let p := 32*L + 10
  have hp : 10 ≤ p := by unfold p; linarith
  have hp' : 0 < p := by linarith
  have hp'' : 32*L < p := by unfold p; linarith
  let R := Real.sqrt (1/(2*p))
  have hR : 0 < R := Real.sqrt_pos_of_pos (by positivity)
  have he : 2*p*R^2 = 1 := by
    unfold R
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  have hR' : R ≤ 1 := by
    by_contra! hh
    nlinarith [show 1 < R^2 by nlinarith]
  refine ⟨ceiling p L,ceiling_gt hp' hl,portion n p L,portion_pos _ hp' hl,?_⟩
  rintro σ ⟨hσ,hσ'⟩ u hu ⟨z,hz,hz'⟩
  refine point_cover hu.data hp' hl hp'' ?_
  intro y hy
  have hy' : ‖y‖ < 1 := by simpa using hy
  obtain ⟨x,c,hc⟩ := slide_contact hp hu.nonneg hu.lsc hz hz' hy'.le
  obtain ⟨r,hr,hh⟩ := hc.rich_scale hu ha hab hs hσ hσ' (by linarith) hR hR' he hl hl'
  exact ⟨x,c,r,hc,⟨hr.1,hr.2.trans hR'⟩,hh⟩

#print axioms point_to_measure

end NonLocalLib.Application.F4.Weak
