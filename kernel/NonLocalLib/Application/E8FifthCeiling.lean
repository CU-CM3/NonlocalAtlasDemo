module

public import NonLocalLib.Application.E8FifthPotential
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E8 · An absolute bound from a nonlinear Green inequality

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
Testing the excess over a constant gives an a priori upper bound.
This argument needs no boundedness assumption on the time slice.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {G : X → X → ℝ} {u : ℝ → X → ℝ} {f g S T : X → ℝ}
    {m a b c h t τ K M B A δ ε p q r x y z : ℝ}

def limitHeight (m K : ℝ) := ((K+1)/(m-1))^((m-1)⁻¹)

theorem limitHeight_pos (hm : 1 < m) (hK : 0 < K) : 0 < limitHeight m K := by
  have hp := sub_pos.mpr hm
  unfold limitHeight
  positivity

theorem threshold (hm : 1 < m) (hK : 0 < K) :
    (m-1)*(limitHeight m K)^(m-1) = K+1 := by
  have hp := sub_pos.mpr hm
  unfold limitHeight
  rw [Real.rpow_inv_rpow (by positivity) hp.ne',mul_div_cancel₀ _ hp.ne']

theorem power_floor (hm : 1 < m) (hK : 0 < K) (hx : limitHeight m K ≤ x) :
    (K+1)*x ≤ (m-1)*x^m := by
  have hp := sub_pos.mpr hm
  have hx₀ := (limitHeight_pos hm hK).trans_le hx
  calc
    _ = ((m-1)*(limitHeight m K)^(m-1))*x := by rw [threshold hm hK]
    _ ≤ ((m-1)*x^(m-1))*x := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (limitHeight_pos hm hK).le hx hp.le)
        hp.le) hx₀.le
    _ = _ := by rw [mul_assoc,Real.rpow_sub_one hx₀.ne',div_mul_cancel₀ _ hx₀.ne']

theorem Green.absolute (h : Green μ G K) (hm : 1 < m)
    (hf : Integrable f μ) (hfm : Measurable f) (hn : ∀ x, 0 ≤ f x)
    (hi : ∀ x, Integrable (fun y => G x y*f y) μ)
    (hp : ∀ x, (m-1)*f x^m ≤ potential μ G f x) :
    Box f (limitHeight m K) := by
  let M := limitHeight m K
  have hM : 0 < M := limitHeight_pos hm h.pos
  let v := fun x => max (f x-M) 0
  have hv : ∀ x, 0 ≤ v x := fun _ => le_max_right _ _
  have hvf (x : X) : v x ≤ f x := max_le (sub_le_self _ hM.le) (hn _)
  have hvm : Measurable v := (hfm.sub measurable_const).max measurable_const
  have hvi := hf.mono_nonneg hvm.aestronglyMeasurable
    (Eventually.of_forall hv) (Eventually.of_forall hvf)
  have he (x : X) : (K+1)*v x ≤ potential μ G v x := by
    by_cases hx : f x ≤ M
    · have hz : v x = 0 := max_eq_right (sub_nonpos.mpr hx)
      rw [hz,mul_zero]
      exact integral_nonneg fun y => mul_nonneg (h.nonneg x y) (hv _)
    have hx' := (not_le.mp hx).le
    have hpair : Integrable (fun y => G x y*v y) μ :=
      (hi x).mono_nonneg ((h.row x).aestronglyMeasurable.mul hvm.aestronglyMeasurable)
        (Eventually.of_forall fun y => mul_nonneg (h.nonneg _ _) (hv _))
        (Eventually.of_forall fun y => mul_le_mul_of_nonneg_left (hvf y) (h.nonneg _ _))
    have hup : potential μ G f x ≤ potential μ G v x + K*M := by
      have hc := (h.row x).mul_const M
      have hj : Integrable (fun y => G x y*v y + G x y*M) μ := hpair.add hc
      apply le_trans (b:=∫ y, G x y*v y + G x y*M ∂μ)
      · refine integral_mono (hi _) hj ?_
        intro y
        change G x y*f y ≤ G x y*v y + G x y*M
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mp (le_max_left _ _))
          (h.nonneg _ _)
      rw [integral_add hpair hc,integral_mul_const]
      exact add_le_add_right (mul_le_mul_of_nonneg_right (h.total _) hM.le) _
    rw [show v x = f x-M from max_eq_left (sub_nonneg.mpr hx')]
    linarith only [power_floor hm h.pos hx',hp x,hup,hM]
  have hh := integral_mono (hvi.const_mul (K+1)) (h.joint hvi hvm hv).integral_prod_left he
  change (∫ y, (K+1)*v y ∂μ) ≤ ∫ y, potential μ G v y ∂μ at hh
  rw [integral_const_mul] at hh
  have hz : (∫ y, v y ∂μ) = 0 := by
    linarith only [hh,h.mass hvi hvm hv,integral_nonneg (μ:=μ) (f:=v) hv]
  have ha : ∀ᵐ y ∂μ, f y ≤ M := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg hv hvi).mp hz] with y hy
    exact sub_nonpos.mp ((le_max_left (f y-M) 0).trans_eq hy)
  refine ⟨hfm,fun x => ⟨hn x,?_⟩⟩
  by_contra! hx
  have hk := h.ceiling (hi x) hM.le ha
  have hK := h.pos
  linarith only [power_floor hm h.pos hx.le,hp x,hk,hM,
    mul_lt_mul_of_pos_left hx (by positivity : 0 < K+1)]

#print axioms Green.absolute

end NonLocalLib.Application.E8Fifth
