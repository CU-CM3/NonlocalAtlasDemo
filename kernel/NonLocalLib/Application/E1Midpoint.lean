module

public import NonLocalLib.Application.E12Energy
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# E1 · Strict convexity and a quantitative midpoint estimate

For p > 1 the loss of energy at the midpoint is strictly positive off
the diagonal. Compactness of the normalized scalar pairs that stay away
from the diagonal turns this fact into a uniform estimate for minimizing
sequences, including the range 1 < p < 2.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E1Midpoint
open Real Set Metric
variable {x y p ε : ℝ}

def loss (p x y : ℝ) := (|x|^p + |y|^p)/2 - |(x+y)/2|^p

theorem positive (hp : 1 < p) (hxy : x ≠ y) : 0 < loss p x y := by
  have hp' : 0 < p := zero_lt_one.trans hp
  rw [loss,sub_pos]
  by_cases h : |x| = |y|
  · have he : x = -y := (abs_eq_abs.mp h).resolve_left hxy
    have hy : y ≠ 0 := by
      intro hh
      exact hxy (he.trans (by simp [hh]))
    rw [h,he,neg_add_cancel,zero_div,abs_zero,zero_rpow hp'.ne']
    positivity
  have h₀ : |(x+y)/2| ≤ (1/2:ℝ)*|x|+(1/2:ℝ)*|y| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [abs_add_le x y]
  have he := (strictConvexOn_rpow hp).2
    (show |x| ∈ Ici (0:ℝ) from abs_nonneg _) (show |y| ∈ Ici (0:ℝ) from abs_nonneg _)
    h (by norm_num : (0:ℝ) < 1/2) (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  simp only [smul_eq_mul] at he
  exact (rpow_le_rpow (abs_nonneg _) h₀ hp'.le).trans_lt (he.trans_eq (by ring))

theorem nonneg (hp : 1 < p) (x y : ℝ) : 0 ≤ loss p x y := by
  rcases eq_or_ne x y with h|h
  · rw [h,loss,show (y+y)/2 = y by ring]
    exact le_of_eq (by ring)
  exact (positive hp h).le

theorem loss_mul (p x y : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    loss p (r*x) (r*y) = r^p * loss p x y := by
  rw [loss,loss,show (r*x+r*y)/2 = r*((x+y)/2) by ring]
  simp only [abs_mul,abs_of_nonneg hr,mul_rpow hr (abs_nonneg _)]
  ring

theorem normalized (hp : 1 < p) (hε : ε ∈ Ioc (0:ℝ) 1) :
    ∃ C > (0:ℝ), ∀ x y : ℝ, max |x| |y| = 1 →
      |x-y|^p ≤ ε*(|x|^p+|y|^p) + C*loss p x y := by
  have hp' := zero_lt_one.trans hp
  let S := {z : ℝ × ℝ | max |z.1| |z.2| = 1 ∧ ε ≤ |z.1-z.2|^p}
  have hS : IsCompact S := by
    apply (isCompact_closedBall (0 : ℝ × ℝ) 1).of_isClosed_subset
    · exact (isClosed_eq (continuous_fst.abs.max continuous_snd.abs) continuous_const).inter
        (isClosed_le continuous_const
          ((continuous_fst.sub continuous_snd).abs.rpow_const fun _ => Or.inr hp'.le))
    intro z hz
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs]
    exact hz.1.le
  have hne : S.Nonempty := ⟨(1,0),by simpa [S] using hε.2⟩
  have hc : Continuous (fun z : ℝ × ℝ => loss p z.1 z.2) := by
    unfold loss
    exact (((continuous_fst.abs.rpow_const fun _ => Or.inr hp'.le).add
      (continuous_snd.abs.rpow_const fun _ => Or.inr hp'.le)).div_const 2).sub
        (((continuous_fst.add continuous_snd).div_const 2).abs.rpow_const
          fun _ => Or.inr hp'.le)
  obtain ⟨z,hz,hmin⟩ := hS.exists_isMinOn hne hc.continuousOn
  have hd : 0 < loss p z.1 z.2 := by
    apply positive hp
    intro he
    have h := hε.1.trans_le hz.2
    rw [he,sub_self,abs_zero,zero_rpow hp'.ne'] at h
    exact lt_irrefl _ h
  let C := (2:ℝ)^p/loss p z.1 z.2
  have hC : 0 < C := div_pos (by positivity) hd
  refine ⟨C,hC,?_⟩
  intro x y h
  have hn : 0 ≤ |x|^p+|y|^p := by positivity
  by_cases h₁ : ε ≤ |x-y|^p
  · have hx : |x| ≤ 1 := (le_max_left _ _).trans_eq h
    have hy : |y| ≤ 1 := (le_max_right _ _).trans_eq h
    have h₂ : |x-y| ≤ 2 := by linarith only [abs_sub x y,hx,hy]
    have hm : loss p z.1 z.2 ≤ loss p x y := hmin (show (x,y) ∈ S from ⟨h,h₁⟩)
    calc
      _ ≤ (2:ℝ)^p := rpow_le_rpow (abs_nonneg _) h₂ hp'.le
      _ = C * loss p z.1 z.2 := (div_mul_cancel₀ _ hd.ne').symm
      _ ≤ C * loss p x y := mul_le_mul_of_nonneg_left hm hC.le
      _ ≤ _ := le_add_of_nonneg_left (mul_nonneg hε.1.le hn)
  have h₂ : 1 ≤ |x|^p+|y|^p := by
    rcases le_total |x| |y| with ha|ha
    · rw [max_eq_right ha] at h
      rw [h,one_rpow]
      exact le_add_of_nonneg_left (by positivity)
    rw [max_eq_left ha] at h
    rw [h,one_rpow]
    exact le_add_of_nonneg_right (by positivity)
  exact (not_le.mp h₁).le.trans ((le_mul_of_one_le_right hε.1.le h₂).trans
    (le_add_of_nonneg_right (mul_nonneg hC.le (nonneg hp _ _))))

theorem distance (hp : 1 < p) (hε : ε ∈ Ioc (0:ℝ) 1) :
    ∃ C > (0:ℝ), ∀ x y : ℝ, |x-y|^p ≤ ε*(|x|^p+|y|^p) + C*loss p x y := by
  obtain ⟨C,hC,h⟩ := normalized hp hε
  refine ⟨C,hC,?_⟩
  intro x y
  let r := max |x| |y|
  by_cases h₀ : r ≤ 0
  · have hx := abs_nonpos_iff.mp ((le_max_left _ _).trans h₀)
    have hy := abs_nonpos_iff.mp ((le_max_right _ _).trans h₀)
    simp only [hx,hy,loss,sub_zero,add_zero,zero_div,abs_zero,
      zero_rpow (zero_lt_one.trans hp).ne',mul_zero]
    exact le_rfl
  have hr := not_le.mp h₀
  let u := x/r
  let v := y/r
  have he : max |u| |v| = 1 := by
    unfold u v
    rw [abs_div,abs_div,abs_of_pos hr,max_div_div_right hr.le]
    exact div_self hr.ne'
  have hx : r*u = x := mul_div_cancel₀ _ hr.ne'
  have hy : r*v = y := mul_div_cancel₀ _ hr.ne'
  rw [← hx,← hy,loss_mul _ _ _ hr.le,← mul_sub]
  simp only [abs_mul,abs_of_pos hr,mul_rpow hr.le (abs_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (h u v he) (rpow_nonneg hr.le p)).trans_eq (by ring)

#print axioms distance

end NonLocalLib.Application.E1Midpoint
