module

public import NonLocalLib.Application.E6Coercivity
public import NonLocalLib.Kernel.EGHLevelIteration
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# E1 · A support estimate inside a ball

Di Castro, Kuusi and Palatucci (2016), Theorem 1.1, PDF p. 3.
SHA256 465a018a97cdbc82d19867fef7d7066997676607fc7c044ae009bf435aea175d.
This auxiliary argument replaces the critical Sobolev step in §4.
It does not require sp < n. If the ball used to estimate the support
is larger than the gap to the boundary, its contribution is paid for
directly by the previous truncation. No extension across the boundary
and no uncontrolled exterior seminorm are needed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1InteriorSupport
open Real MeasureTheory Set Filter Metric Module E6Coercivity E12Energy
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {B : Set E}
    {p σ R h g l : ℝ} {w v : E → ℝ} {F : E × E → ℝ}

def dim (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] := (finrank ℝ E:ℝ)

omit [MeasurableSpace E] [BorelSpace E] in
theorem dim_pos : 0 < dim E := by
  unfold dim
  exact_mod_cast (finrank_pos (R := ℝ) (M := E))

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] [FiniteDimensional ℝ E] in
theorem one_point (hσ : 0 < σ) (hR : 0 < R) (hh : 0 < h) (hl : 0 < l)
    (x y : E) (hx : v x ≠ 0) (hw : 0 ≤ w y) (hz : w y < h → v y = 0)
    (hF : 0 ≤ F (x,y))
    (hK : l * density p (dim E+σ) v (x,y) ≤ F (x,y)) :
    (closedBall x R).indicator (fun _ => |v x|^p) y ≤
      (R^(dim E+σ) / l) * F (x,y) + (|v x|^p / h) * w y := by
  by_cases hin : y ∈ closedBall x R
  · rw [indicator_of_mem hin]
    rcases lt_or_ge (w y) h with hs|hs
    · have hy := hz hs
      have hn : 0 < ‖x-y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
        (fun e => hx (congrArg v e |>.trans hy)))
      have hb : ‖x-y‖ ≤ R := by simpa [mem_closedBall,dist_comm,dist_eq_norm] using hin
      have ha : 0 ≤ dim E + σ := add_nonneg (Nat.cast_nonneg _) hσ.le
      apply le_add_of_le_of_nonneg _ (by positivity)
      simp only [density,hy,sub_zero,radial,rpow_neg hn.le] at hK
      have he := mul_le_mul_of_nonneg_left hK
        (show 0 ≤ ‖x-y‖^(dim E+σ) / l by positivity)
      apply le_trans _ (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (rpow_le_rpow hn.le hb ha) hl.le) hF)
      refine le_trans (le_of_eq ?_) he
      have hd := rpow_pos_of_pos hn (dim E+σ)
      field_simp
    · apply le_add_of_nonneg_of_le (by positivity)
      exact (div_mul_cancel₀ (|v x|^p) hh.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left hs (by positivity))
  · rw [indicator_of_notMem hin]
    positivity

omit [Nontrivial E] in
/-- Local row bound with a loading term on the set where the previous
level has not been exceeded by h in p-th power. -/
theorem row_small (hσ : 0 < σ) (hR : 0 < R) (hh : 0 < h) (hl : 0 < l)
    (x : E) (hx : v x ≠ 0) (hin : closedBall x R ⊆ B)
    (hw : ∀ y, 0 ≤ w y) (hz : ∀ y, w y < h → v y = 0)
    (hF : ∀ z, 0 ≤ F z)
    (hK : ∀ᵐ y ∂μ.restrict B, l * density p (dim E+σ) v (x,y) ≤ F (x,y))
    (hi : Integrable w (μ.restrict B))
    (hf : Integrable (fun y => F (x,y)) (μ.restrict B))
    (he : 2 * (∫ y in B, w y ∂μ) = unitVol μ * R^(dim E) * h) :
    |v x|^p ≤ R^σ * (2 / (unitVol μ*l) * ∫ y in B, F (x,y) ∂μ) := by
  let c := R^(dim E+σ) / l
  let d := |v x|^p / h
  have h₁ : Integrable ((closedBall x R).indicator (fun _ => |v x|^p)) μ :=
    (integrableOn_const measure_closedBall_lt_top.ne).integrable_indicator
      measurableSet_closedBall
  have h₂ : Integrable (fun y => c * F (x,y) + d * w y) (μ.restrict B) :=
    (hf.const_mul c).add (hi.const_mul d)
  have h₃ := integral_mono_ae h₁.restrict h₂ (by
    filter_upwards [hK] with y hy
    exact one_point hσ hR hh hl x y hx (hw y) (hz y) (hF _) hy)
  rw [integral_indicator measurableSet_closedBall,Measure.restrict_restrict
    measurableSet_closedBall,inter_eq_left.mpr hin,setIntegral_const,smul_eq_mul,
    Measure.addHaar_real_closedBall μ x hR.le,integral_add (hf.const_mul c)
      (hi.const_mul d),integral_const_mul,integral_const_mul] at h₃
  let P := unitVol μ * R^(dim E)
  have hP : 0 < P := mul_pos (unit_pos μ) (rpow_pos_of_pos hR _)
  have h₄ : P * |v x|^p ≤ c * (∫ y in B, F (x,y) ∂μ) +
      d * (∫ y in B, w y ∂μ) := by
    dsimp only [P,dim]
    rw [rpow_natCast,mul_comm (unitVol μ)]
    exact h₃
  have h₅ : 2 * (d * (∫ y in B, w y ∂μ)) = P * |v x|^p := by
    rw [← mul_assoc,mul_comm (2:ℝ) d,mul_assoc,he]
    unfold P d
    field_simp
  apply (mul_le_mul_iff_right₀ hP).mp
  have h₆ : P * |v x|^p ≤ 2 * (c * (∫ y in B, F (x,y) ∂μ)) := by
    linarith only [h₄,h₅]
  refine h₆.trans_eq ?_
  unfold c P
  rw [rpow_add hR]
  have := unit_pos μ
  field_simp

omit [Nontrivial E] in
theorem support (hp : 0 < p) (hσ : 0 < σ) (hR : 0 < R) (hh : 0 < h)
    (hl : 0 < l) (hg : 0 < g)
    (hw : ∀ x, 0 ≤ w x) (hz : ∀ x, w x < h → v x = 0)
    (hv : ∀ x, |v x|^p ≤ w x) (hs : ∀ x, v x ≠ 0 → closedBall x g ⊆ B)
    (hF : ∀ z, 0 ≤ F z)
    (hK : ∀ᵐ z ∂(μ.restrict B).prod (μ.restrict B),
      l * density p (dim E+σ) v z ≤ F z)
    (hi : Integrable w (μ.restrict B))
    (hj : Integrable (fun x => |v x|^p) (μ.restrict B))
    (hf : Integrable F ((μ.restrict B).prod (μ.restrict B)))
    (he : 2 * (∫ y in B, w y ∂μ) = unitVol μ * R^(dim E) * h) :
    (∫ x in B, |v x|^p ∂μ) ≤ R^σ *
      (2 / (unitVol μ*l) * (∫ z, F z ∂(μ.restrict B).prod (μ.restrict B)) +
       g^(-σ) * (∫ y in B, w y ∂μ)) := by
  have hvol := unit_pos μ
  have h₁ : 0 ≤ 2 / (unitVol μ*l) * (∫ z, F z ∂(μ.restrict B).prod (μ.restrict B)) :=
    mul_nonneg (by positivity) (integral_nonneg hF)
  have h₂ : 0 ≤ g^(-σ) * (∫ y in B, w y ∂μ) :=
    mul_nonneg (by positivity) (integral_nonneg hw)
  rcases le_total R g with hrg|hgr
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h₂)
      (rpow_nonneg hR.le _))
    rw [integral_prod _ hf,← integral_const_mul,← integral_const_mul]
    refine integral_mono_ae hj ((hf.integral_prod_left.const_mul _).const_mul _) ?_
    filter_upwards [hf.prod_right_ae,Measure.ae_ae_of_ae_prod hK] with x hx hKx
    by_cases hz' : v x = 0
    · rw [hz',abs_zero,zero_rpow hp.ne']
      exact mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (integral_nonneg fun _ => hF _))
    exact row_small hσ hR hh hl x hz' ((closedBall_subset_closedBall hrg).trans
      (hs x hz')) hw hz hF hKx hi hx he
  · apply le_trans _ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left h₁)
      (rpow_nonneg hR.le _))
    apply (integral_mono hj hi hv).trans
    rw [← mul_assoc,rpow_neg hg.le]
    apply le_mul_of_one_le_left (integral_nonneg hw)
    rw [← div_eq_mul_inv,one_le_div (rpow_pos_of_pos hg _)]
    exact rpow_le_rpow hg.le hgr hσ.le

#print axioms support
end NonLocalLib.Application.E1InteriorSupport
