module

public import NonLocalLib.Application.N16GainLocal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N16 · Inward directions obtained from a defining function
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N16.Gain
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace ComplexConjugate FourierTransform

variable {s σ r a b c t R A B C : ℝ} {j k m N : ℕ}

open scoped SchwartzMap ContDiff

variable {n : ℕ}
local notation "X" => C9.Space n
variable {x y z v ξ ζ : C9.Space n}


variable {U V F G : C9.Space n → ℂ} {Ω : Set (C9.Space n)}

variable {h g : C9.Space n → ℝ}
local notation "μ₂" => Measure.prod (volume : Measure (C9.Space n)) (volume : Measure (C9.Space n))

variable {κ : C9.Space n → ℂ}

variable {u w f φ ψ : C9.Space n → ℝ}
open E6Continue.Spectral

variable {K S T : Set (C9.Space n)}

variable {L : C9.Space n →L[ℝ] ℝ}

theorem normal_exists (h : L ≠ 0) : ∃ w : X, 0 < L w := by
  by_contra! he
  apply h
  ext1 y
  exact le_antisymm (he y) (by simpa using he (-y))

theorem aperture (h : L ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ w : X, δ*‖w‖ < L w := by
  obtain ⟨w,hw⟩ := normal_exists h
  have hw' : w ≠ 0 := by intro hc; simp [hc] at hw
  have hn : 0 < ‖w‖ := norm_pos_iff.mpr hw'
  refine ⟨L w / 2 / ‖w‖,by positivity,w,?_⟩
  rw [div_mul_cancel₀ _ hn.ne']
  linarith

theorem small_cone (hw : a*‖v‖ < L v) (hR : 0 < R) :
    ∃ D : Set X, IsOpen D ∧ D.Nonempty ∧
      ∀ w ∈ D, ‖w‖ ≤ 1 ∧ ‖w‖ < R ∧ a * ‖w‖ < L w := by
  let D := ball (0:X) (min 1 R) ∩ {w | a * ‖w‖ < L w}
  refine ⟨D,isOpen_ball.inter (isOpen_lt (continuous_const.mul continuous_norm)
    L.continuous),?_,?_⟩
  · have ht : Continuous (fun t : ℝ => t • v) := by fun_prop
    have he : ∀ᶠ t in 𝓝[>] (0:ℝ), t • v ∈ ball (0:X) (min 1 R) :=
      (ht.continuousWithinAt (x := 0) (s := Ioi 0)).eventually
        (isOpen_ball.mem_nhds (by simpa using (lt_min one_pos hR)))
    obtain ⟨t,ht,h⟩ := (he.and self_mem_nhdsWithin).exists
    have ht' : 0 < t := h
    refine ⟨t • v,ht,?_⟩
    change a*‖t • v‖ < L (t • v)
    rw [map_smul,smul_eq_mul,norm_smul,Real.norm_of_nonneg ht'.le,mul_left_comm]
    exact mul_lt_mul_of_pos_left hw ht'
  rintro w ⟨h,h'⟩
  rw [mem_ball_zero_iff,lt_min_iff] at h
  exact ⟨h.1.le,h.2,h'⟩

theorem retreat (hy : y ∈ ball x (R/2)) (hv : ‖v‖ < R/2)
    (ht : 0 < t) (ht' : t ≤ 1) : y-t • v ∈ ball x R := by
  rw [mem_ball] at *
  have h₁ : dist (y-t • v) y = t * ‖v‖ := by
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg,norm_smul,
      Real.norm_of_nonneg ht.le]
  have h₂ : t*‖v‖ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg _) ht'
  linarith [dist_triangle (y-t • v) y x]

theorem uniform_chart (hd : HasStrictFDerivAt f L x)
    (he : ∀ᶠ y in 𝓝 x, y ∈ K ↔ f y ≤ 0) (ha : 0 < a) :
    ∃ R > 0, (∀ y ∈ ball x R, y ∈ K ↔ f y ≤ 0) ∧
      ∀ y ∈ ball x R, ∀ z ∈ ball x R, ‖f y-f z-L (y-z)‖ ≤ a * ‖y-z‖ := by
  have hd' := hd.isLittleO.def ha
  rw [nhds_prod_eq] at hd'
  obtain ⟨S,hS,T,hT,h⟩ := Filter.mem_prod_iff.mp hd'
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem he (inter_mem hS hT))
  exact ⟨R,hR,fun _ hy => (hb hy).1,fun y hy z hz => h
    (show (y,z) ∈ S ×ˢ T from ⟨(hb hy).2.1,(hb hz).2.2⟩)⟩

end NonLocalLib.Application.N16.Gain
