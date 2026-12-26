module

public import NonLocalLib.Application.F5StationaryScales
public import NonLocalLib.Application.F5StationaryHeights
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, Theorem 6.5, arbitrary ambient tests for signed distance
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

open NonLocalLib.Application.F5Density (Boundary)
variable {T : Space n →L[ℝ] Space n}

theorem tiny_fraction (hC : 0 < C) (hD : 0 < D) :
    ∃ η ∈ Ioc (0:ℝ) 1, η*D < C := by
  have h : 0 < min (C/D) 1 := by positivity
  obtain ⟨η,hη,hh⟩ := exists_between h
  exact ⟨η,⟨hη,hh.le.trans (min_le_right _ _)⟩,
    (lt_div_iff₀ hD).mp (hh.trans_le (min_le_left _ _))⟩

theorem small_balls {S : Set X} (ho : S ∈ 𝓝 x) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), closedBall x (2*r) ⊆ S := by
  obtain ⟨δ,hδ,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp ho
  filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with r hr
  exact (closedBall_subset_closedBall (by linarith [hr.2])).trans hs

theorem tilt_lower (hp : 0 < P) (hr : 0 < r)
    (hy : y ∈ closedBall x r) (hye : y ∉ E) (h : signedDistance E y ≤ test x (P • e) T y) :
    -(((bendBound T+1)/P)*r^2) < height x e y := by
  have hh := (outside_sign hye).trans (h.trans (test_le _ _ hy))
  rw [real_inner_smul_left] at hh
  apply (mul_lt_mul_iff_right₀ hp).mp
  rw [mul_neg,← mul_assoc,mul_div_cancel₀ _ hp.ne',height]
  linarith [sq_pos_of_pos hr]

theorem test_unit [NeZero n] (he : MeasurableSet E) (hm : Minimal b Ω E)
    (hrep : Representative Ω E) (hx : Boundary x E) (ho : Ω ∈ 𝓝 x)
    (h : ∀ᶠ y in 𝓝 x, signedDistance E y ≤ test x p T y) : ‖p‖ = 1 := by
  refine (test_slope_le hx h).antisymm (le_of_not_gt ?_)
  intro hp
  obtain ⟨m⟩ := hm.approx he
  obtain ⟨L,hL,hb⟩ := slope_bound
  obtain ⟨η,hη,hη'⟩ := tiny_fraction (areaMin_pos n hL)
    (mul_pos (areaMax_pos n hL) (by positivity : (0:ℝ) < 4^n))
  rw [← mul_assoc] at hη'
  obtain ⟨e,hu,heq⟩ := on_axis b p
  rw [heq] at h
  let c := separation ‖p‖ η
  have hc : c ∈ Ioc (0:ℝ) 1 :=
    ⟨sep_pos hp hη.1,(sep_le (norm_nonneg _) hη).trans (by linarith [hη.2])⟩
  have hK := bendBound_pos T
  have hg : ∀ᶠ r in 𝓝[>] (0:ℝ), closedBall x (2*r) ⊆ Ω ∧
      (∀ y ∈ closedBall x r, signedDistance E y ≤ test x (‖p‖ • e) T y) ∧
      0 < ‖p‖ ∧ ∃ z ∈ frontier E, z ∈ ball x (r/4) ∧ c*r ≤ height x e z := by
    filter_upwards [small_balls ho,small_balls
      (show {y | signedDistance E y ≤ test x (‖p‖ • e) T y} ∈ 𝓝 x from h),
      Ioo_mem_nhdsGT (div_pos hc.1 hK)] with r h₁ h₂ hr
    have h₃ : closedBall x r ⊆ closedBall x (2*r) :=
      closedBall_subset_closedBall (by linarith [hr.1])
    obtain ⟨y,hy,hd⟩ := m.cork he hL hb (by linarith [hr.1] : 0 < r/8)
      ((closedBall_subset_closedBall (by linarith [hr.1])).trans h₁) hx hrep hη hη'
    refine ⟨h₁,fun _ hy => h₂ (h₃ hy),?_⟩
    exact exterior_height hx ⟨norm_nonneg _,hp⟩ hu hη hr.1 ((lt_div_iff₀' hK).mp hr.2) hy
      (h₂ (closedBall_subset_closedBall (by linarith [hr.1]) (ball_subset_closedBall hy))) hd
  obtain ⟨_,_,_,hp',_⟩ := hg.exists
  refine m.no_spikes (x := x) he hrep (div_pos (add_pos hK zero_lt_one) hp') hc hu ?_
  filter_upwards [hg,self_mem_nhdsWithin] with r hh hr
  exact ⟨hh.1,fun y hy he' => tilt_lower hp' hr hy he' (hh.2.1 y hy),hh.2.2.2⟩

-- claim: F5-t6-5@2
/-- Ambient quadratic viscosity tests for the signed distance at
each interface point. The representative convention requires both
phases to have positive volume at every boundary point. Neither
regularity of the interface nor a bound on the gradient is assumed. -/
theorem signed_distance_tests [NeZero n] (he : MeasurableSet E) (hm : Minimal b Ω E)
    (hrep : Representative Ω E) (hx : x ∈ frontier E) (ho : Ω ∈ 𝓝 x) (hT : Sym T) :
    signedDistance E x = 0 ∧
    ((∀ᶠ y in 𝓝 x, signedDistance E y ≤ test x p T y) → 0 ≤ tr b T) ∧
    ((∀ᶠ y in 𝓝 x, test x p T y ≤ signedDistance E y) → tr b T ≤ 0) := by
  have hb := hrep x (mem_of_mem_nhds ho) hx
  refine ⟨distanceZero E hx,fun h =>
    signed_upper_test he hm hb ho (test_unit he hm hrep hb ho h) hT h,?_⟩
  intro h
  have hf : ∀ᶠ y in 𝓝 x, signedDistance Eᶜ y ≤ test x (-p) (-T) y := by
    filter_upwards [h] with y hy
    rw [flip,opposite]
    exact neg_le_neg hy
  have hu := test_unit he.compl (hm.compl he) hrep.compl (complement_boundary hb) ho hf
  have hh := signed_upper_test he.compl (hm.compl he) (complement_boundary hb) ho hu
    (opposite_sym hT) hf
  simpa [opposite_tr] using hh

#print axioms test_unit
#print axioms signed_distance_tests

end NonLocalLib.Application.F5.ClassicalArea
