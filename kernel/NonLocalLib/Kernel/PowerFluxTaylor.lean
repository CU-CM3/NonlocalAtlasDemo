module

public import NonLocalLib.Kernel.PowerFluxLipschitz
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Quadratic remainder and sharp failure of a cubic bound at p = 3
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.PowerFlux

open Filter Topology Metric Set Real
open scoped Classical

theorem quadratic {p T x y : ℝ} (hp : 3 ≤ p) (hx : |x| ≤ T) (hy : |y| ≤ T) :
    |psi p y - psi p x - dp p x * (y-x)| ≤ lip p T * |y-x|^2 := by
  let f := fun t => psi p t - dp p x * t
  let S := Icc (min x y) (max x y)
  have hs : x ∈ S := ⟨min_le_left _ _,le_max_left _ _⟩
  have ht : y ∈ S := ⟨min_le_right _ _,le_max_right _ _⟩
  have hd (t : ℝ) : HasDerivAt f (dp p t - dp p x) t := by
    simpa only [mul_one,Pi.sub_def,f] using (derivative hp t).sub ((hasDerivAt_id' t).const_mul (dp p x))
  have hb (t : ℝ) (h : t ∈ S) : ‖deriv f t‖ ≤ lip p T*|y-x| := by
    rw [(hd t).deriv,Real.norm_eq_abs]
    have ht' : |t| ≤ T := abs_le.mpr ⟨le_trans (le_min (abs_le.mp hx).1 (abs_le.mp hy).1) h.1,
      le_trans h.2 (max_le (abs_le.mp hx).2 (abs_le.mp hy).2)⟩
    refine (dp_lip hp hx ht').trans (mul_le_mul_of_nonneg_left ?_
      (lip_nonneg hp ((abs_nonneg _).trans hx)))
    rcases le_total x y with he|he
    · simp only [S,min_eq_left he,max_eq_right he,mem_Icc] at h
      rw [abs_of_nonneg (sub_nonneg.mpr h.1),abs_of_nonneg (sub_nonneg.mpr he)]
      linarith [h.2]
    simp only [S,min_eq_right he,max_eq_left he,mem_Icc] at h
    rw [abs_of_nonpos (sub_nonpos.mpr h.2),abs_of_nonpos (sub_nonpos.mpr he)]
    linarith [h.1]
  have he := (convex_Icc _ _).norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hd t).differentiableAt) hb hs ht
  rw [Real.norm_eq_abs,Real.norm_eq_abs,mul_assoc,← sq] at he
  rwa [show psi p y - psi p x - dp p x * (y-x) = f y-f x by unfold f; ring]

theorem no_cubic (C δ : ℝ) (hc : 0 ≤ C) (hd : 0 < δ) :
    ∃ t ∈ Ioo (0:ℝ) δ, t ≤ 1 ∧ C*|t-0|^3 <
      |psi 3 t - psi 3 0 - dp 3 0 * (t-0)| := by
  obtain ⟨t,ht,he⟩ := exists_between (lt_min hd (by positivity : (0:ℝ) < 1/(C+1)))
  obtain ⟨he,he'⟩ := lt_min_iff.mp he
  have hm := (lt_div_iff₀ (by positivity : 0 < C+1)).mp he'
  refine ⟨t,⟨ht,he⟩,by nlinarith,?_⟩
  norm_num [psi,dp,abs_of_pos ht,abs_mul,abs_of_nonneg ht.le,show (3:ℝ)-2=1 by norm_num]
  nlinarith [mul_lt_mul_of_pos_left (show C*t < 1 by nlinarith) (sq_pos_of_pos ht)]

end NonLocalLib.Kernel.PowerFlux
