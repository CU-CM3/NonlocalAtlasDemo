module

public import NonLocalLib.Application.F8
public import NonLocalLib.Kernel.CFBallCut
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set Module Metric NonLocalLib.Kernel.BallCut NonLocalLib.Kernel.Fractional
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.F8

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {s R : ℝ}

def exteriorEnergy (s R : ℝ) (u : E → ℝ) :=
  ∫⁻ x in ball (0:E) R, ∫⁻ y in (ball (0:E) R)ᶜ,
    ENNReal.ofReal (weight (2*s) (y-x) * (u x - u y)^2)

theorem exteriorUpper (hs : 0 < s) (hs' : s < 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : E → ℝ, (∀ x, |u x| ≤ 1) →
    ∀ R > 0, exteriorEnergy s R u ≤ ENNReal.ofReal (C * R^((finrank ℝ E:ℝ)-2*s)) := by
  obtain ⟨C,hC,h⟩ := ballInteraction (E:=E) (by positivity : 0 < 2*s) (by linarith)
  refine ⟨4*(C+1),by positivity,?_⟩
  intro u hu R hR
  unfold exteriorEnergy
  have hmono : ∀ x y : E, ENNReal.ofReal (weight (2*s) (y-x) * (u x - u y)^2) ≤
      ENNReal.ofReal (4:ℝ) * ENNReal.ofReal (weight (2*s) (y-x)) := by
    intro x y
    have hx := abs_le.mp (hu x)
    have hy := abs_le.mp (hu y)
    rw [← ENNReal.ofReal_mul (by norm_num),mul_comm 4]
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ (by unfold weight; positivity)
    nlinarith [mul_nonneg (show 0 ≤ 2-(u x-u y) by linarith)
      (show 0 ≤ 2+(u x-u y) by linarith)]
  apply le_trans (lintegral_mono fun x => lintegral_mono (hmono x))
  simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply (mul_le_mul_right (h 0 R hR) _).trans
  rw [← ENNReal.ofReal_mul (by norm_num),mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (by linarith : C ≤ C+1) (by positivity)) (by norm_num))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem capBounds {e : E} (he : ‖e‖ = 1) {a : ℝ}
    {x : E} (hx : x ∈ ball (a • e) (R/4)) :
    |⟪e,x⟫ - a| < R/4 ∧ ‖x‖ < R/4 + |a| := by
  rw [mem_ball,dist_eq_norm] at hx
  have h := abs_real_inner_le_norm e (x-a • e)
  rw [inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he,one_pow,
    mul_one,one_mul] at h
  have h' := norm_sub_norm_le x (a • e)
  rw [norm_smul,he,mul_one,Real.norm_eq_abs] at h'
  exact ⟨h.trans_lt hx,by linarith⟩

omit [Nontrivial E] in
theorem capInteraction {e : E} (he : ‖e‖ = 1) (hR : 0 < R)
    {A : ℝ} (ha : 4*A ≤ R) (hs : 0 < s) (U : ℝ → ℝ)
    (hp : ∀ t ≥ A, 1/2 ≤ U t) (hm : ∀ t ≤ -A, U t ≤ -1/2) :
    ENNReal.ofReal ((4*R)^(-(finrank ℝ E:ℝ)-2*s)) *
      volume (ball ((-2*R) • e) (R/4)) * volume (ball ((R/2) • e) (R/4)) ≤
      exteriorEnergy s R (fun x => U ⟪e,x⟫) := by
  let X := ball ((R/2) • e) (R/4)
  let Y := ball ((-2*R) • e) (R/4)
  have hx' (x : E) (hx : x ∈ X) : ‖x‖ < R ∧ 1/2 ≤ U ⟪e,x⟫ := by
    obtain ⟨hx₁,hx₂⟩ := capBounds he hx
    rw [abs_of_pos (half_pos hR)] at hx₂
    exact ⟨by linarith,hp _ (by linarith [(abs_lt.mp hx₁).1])⟩
  have hy' (y : E) (hy : y ∈ Y) : R < ‖y‖ ∧ ‖y‖ < 9*R/4 ∧ U ⟪e,y⟫ ≤ -1/2 := by
    obtain ⟨hy₁,hy₂⟩ := capBounds he hy
    rw [abs_of_neg (by linarith : -2*R < 0)] at hy₂
    have h := abs_real_inner_le_norm e y
    rw [he,one_mul] at h
    exact ⟨by linarith [(abs_lt.mp hy₁).2,(abs_le.mp h).1],by linarith,
      hm _ (by linarith [(abs_lt.mp hy₁).2])⟩
  have hx : X ⊆ ball (0:E) R := fun x h => by simpa using (hx' x h).1
  have hy : Y ⊆ (ball (0:E) R)ᶜ := fun y h => by
    simpa using (hy' y h).1.le
  rw [← setLIntegral_const X]
  apply le_trans _ (lintegral_mono_set hx)
  apply setLIntegral_mono' measurableSet_ball
  intro x h
  rw [← setLIntegral_const Y]
  apply le_trans _ (lintegral_mono_set hy)
  apply setLIntegral_mono' measurableSet_ball
  intro y h'
  obtain ⟨h1,h2⟩ := hx' x h
  obtain ⟨h3,h4,h5⟩ := hy' y h'
  have hd : 0 < ‖y-x‖ := by linarith [norm_sub_norm_le y x]
  have hdist : ‖y-x‖ ≤ 4*R := by linarith [norm_sub_le y x]
  apply ENNReal.ofReal_le_ofReal
  apply le_trans _ (le_mul_of_one_le_right (by unfold weight; positivity)
    (show 1 ≤ (U ⟪e,x⟫ - U ⟪e,y⟫)^2 by nlinarith))
  exact Real.rpow_le_rpow_of_nonpos hd hdist (by
    have : 0 ≤ (finrank ℝ E:ℝ) := by positivity
    linarith)

theorem scaleCaps (n : ℕ) (s V : ℝ) (hR : 0 < R) :
    (4*R)^(-(n:ℝ)-2*s) * ((R/4)^n*V) * ((R/4)^n*V) =
      ((4:ℝ)^(-(n:ℝ)-2*s) * (V/4^n)^2) * R^((n:ℝ)-2*s) := by
  have he : R^(-(n:ℝ)-2*s) * R^n * R^n = R^((n:ℝ)-2*s) := by
    rw [← Real.rpow_natCast R n,← Real.rpow_add hR,← Real.rpow_add hR]
    congr 1
    ring
  rw [Real.mul_rpow (by norm_num) hR.le,div_pow,← he]
  ring

-- claim: F8-t4-2@1
/-- Theorem 4.2(a), p. 16. Prove the two-sided exterior interaction
growth for every one-dimensional bounded profile converging to the two
wells. The lower bound uses two separated caps of radius R/4. The upper
bound integrates the singular boundary shell. This proves the claimed
order for s below one half. The minimizing profile, uniqueness, pointwise
decay and the regimes at or above one half remain separate. -/
theorem subcriticalInteraction {e : E} (he : ‖e‖ = 1)
    (hs : 0 < s) (hs' : s < 1/2) (U : ℝ → ℝ)
    (hU : ∀ t, |U t| ≤ 1) (hp : Tendsto U atTop (𝓝 1)) (hm : Tendsto U atBot (𝓝 (-1))) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ R : ℝ in atTop,
      ENNReal.ofReal (c * R^((finrank ℝ E:ℝ)-2*s)) ≤
        exteriorEnergy s R (fun x => U ⟪e,x⟫) ∧
      exteriorEnergy s R (fun x => U ⟪e,x⟫) ≤
        ENNReal.ofReal (C * R^((finrank ℝ E:ℝ)-2*s)) := by
  obtain ⟨A,hA⟩ := eventually_atTop.1 (hp.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1)))
  obtain ⟨B,hB⟩ := eventually_atBot.1 (hm.eventually (gt_mem_nhds (by norm_num : (-1:ℝ) < -1/2)))
  obtain ⟨C,hC,hu⟩ := exteriorUpper (E:=E) hs hs'
  let V := volume.real (ball (0:E) 1)
  let n := finrank ℝ E
  have hv : 0 < V := ENNReal.toReal_pos (measure_ball_pos volume (0:E) zero_lt_one).ne'
    measure_ball_lt_top.ne
  refine ⟨(4:ℝ)^(-(n:ℝ)-2*s) * (V/4^n)^2,C,by positivity,hC,?_⟩
  filter_upwards [eventually_gt_atTop 0,eventually_ge_atTop (4*max A (-B))] with R hR h
  refine ⟨?_,hu _ (fun x => hU _) _ hR⟩
  have hab := capInteraction he hR h hs U
    (fun t ht => (hA t ((le_max_left _ _).trans ht)).le)
    (fun t ht => (hB t (by linarith [le_max_right A (-B)])).le)
  have hb (x : E) : volume (ball x (R/4)) = ENNReal.ofReal ((R/4)^n * V) := by
    rw [Measure.addHaar_ball volume x (by positivity : 0 ≤ R/4),ENNReal.ofReal_mul (by positivity)]
    unfold V
    rw [measureReal_def]
    rw [ENNReal.ofReal_toReal measure_ball_lt_top.ne]
  rw [hb,hb,← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
    scaleCaps _ _ _ hR] at hab
  exact hab

#print axioms subcriticalInteraction

end NonLocalLib.Application.F8
