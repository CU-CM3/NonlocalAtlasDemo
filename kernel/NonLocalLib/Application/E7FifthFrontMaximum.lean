module

public import NonLocalLib.Application.E7FifthFrontCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · A moving cut-off parabola and a strict maximum

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 10–25.
The maximum of the discounted excess over a quadratic floor
occurs on a compact set. The excess itself is absorbed into the
floor, avoiding an assumed first contact or a prescribed time.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b C D L ρ η T t m : ℝ} {x y e : E} {U : ℝ → E → ℝ}

def ray (ρ b C : ℝ) (e : E) (t : ℝ) (x : E) := max (ρ*(b+C*t-⟪e,x⟫)) 0
def parabola (L ρ b C : ℝ) (e : E) (t : ℝ) (x : E) :=
  L*(ray ρ b C e t x)^2
def pad (ρ η : ℝ) (x : E) := η*(1+(ρ*‖x‖)^2)

omit [InnerProductSpace ℝ E] in
theorem pad_nonneg (hη : 0 < η) (ρ : ℝ) (x : E) : η ≤ pad ρ η x := by
  exact le_mul_of_one_le_right hη.le (le_add_of_nonneg_right (sq_nonneg _))

omit [InnerProductSpace ℝ E] in
theorem pad_bound (hη : 0 < η) (ρ : ℝ) (x : E) : η*ρ*‖x‖ ≤ pad ρ η x := by
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hη.le
  linarith only [sq_nonneg (ρ*‖x‖-1/2)]

variable [FiniteDimensional ℝ E]

theorem front_max (hL : 0 < L) (hρ : 0 < ρ) (hη : 0 < η)
    (hD : 0 ≤ D) (hT : 0 ≤ T)
    (hc : ContinuousOn (fun p : ℝ × E => U p.1 p.2) (Ici 0 ×ˢ univ))
    (hu : ∀ t, 0 ≤ t → ∀ z, U t z ≤ L)
    (h₀ : ∀ z, U 0 z ≤ parabola L ρ b C e 0 z)
    (h : parabola L ρ b C e T x + pad ρ η x * exp (D*T) < U T x) :
    ∃ t > (0:ℝ), ∃ z : E, ∃ m > (0:ℝ),
      U t z = parabola L ρ b C e t z + (pad ρ η z+m)*exp (D*t) ∧
      ∀ s ∈ Icc 0 t, ∀ y, U s y ≤ parabola L ρ b C e s y + (pad ρ η y+m)*exp (D*s) := by
  let := FiniteDimensional.proper ℝ E
  let P := parabola L ρ b C e
  let R := max ‖x‖ (L/(η*ρ))
  let S := Icc (0:ℝ) T ×ˢ closedBall (0:E) R
  let Q := fun p : ℝ × E => (U p.1 p.2-P p.1 p.2)/exp (D*p.1) - pad ρ η p.2
  have hcont : ContinuousOn Q S := by
    have hc' : ContinuousOn (fun p : ℝ × E => U p.1 p.2) S :=
      hc.mono (fun _ hp => ⟨hp.1.1,mem_univ _⟩)
    have hp : Continuous (fun p : ℝ × E => P p.1 p.2) := by
      unfold P parabola ray
      fun_prop
    have hd : Continuous (fun p : ℝ × E => pad ρ η p.2) := by unfold pad; fun_prop
    have he : Continuous (fun p : ℝ × E => exp (D*p.1)) := by fun_prop
    exact ((hc'.sub hp.continuousOn).div he.continuousOn
      (fun _ _ => (exp_pos _).ne')).sub hd.continuousOn
  have hmem : (T,x) ∈ S := ⟨⟨hT,le_rfl⟩,mem_closedBall.mpr
    (by rw [dist_zero_right]; exact le_max_left _ _)⟩
  obtain ⟨⟨t,z⟩,⟨ht,_⟩,hmax⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall (0:E) R)).exists_isMaxOn ⟨_,hmem⟩ hcont
  let m := Q (t,z)
  have hm : 0 < m := by
    refine lt_of_lt_of_le (show 0 < Q (T,x) from ?_) (hmax hmem)
    apply sub_pos.mpr
    apply (lt_div_iff₀ (exp_pos _)).mpr
    exact lt_sub_iff_add_lt'.mpr h
  have ht₀ : 0 < t := by
    rcases (show 0 ≤ t from ht.1).eq_or_lt with ht'|ht'
    · subst t
      change 0 < (U 0 z-P 0 z)/exp (D*0)-pad ρ η z at hm
      rw [mul_zero,exp_zero,div_one] at hm
      exact False.elim (not_le_of_gt hm
        (sub_nonpos.mpr ((sub_nonpos.mpr (h₀ _)).trans (hη.le.trans (pad_nonneg hη _ _)))))
    exact ht'
  have heq : U t z = P t z + (pad ρ η z+m)*exp (D*t) := by
    have hh : (U t z-P t z)/exp (D*t) = pad ρ η z+m := by
      unfold m Q
      dsimp only
      ring
    exact (sub_eq_iff_eq_add'.mp ((div_eq_iff (exp_pos _).ne').mp hh))
  refine ⟨t,ht₀,z,m,hm,heq,?_⟩
  intro s hs y
  by_cases hy : y ∈ closedBall (0:E) R
  · have hb : Q (s,y) ≤ m := hmax (show (s,y) ∈ S from ⟨⟨hs.1,hs.2.trans ht.2⟩,hy⟩)
    exact sub_le_iff_le_add'.mp ((div_le_iff₀ (exp_pos _)).mp (sub_le_iff_le_add'.mp hb))
  have hr : R < ‖y‖ := by simpa [mem_closedBall] using hy
  have hl : L ≤ η*ρ*‖y‖ := by
    rw [mul_comm]
    exact (div_le_iff₀ (mul_pos hη hρ)).mp ((le_max_right _ _).trans hr.le)
  have hh := (hl.trans (pad_bound hη ρ y)).trans (le_add_of_nonneg_right hm.le)
  apply le_add_of_nonneg_of_le (by unfold parabola; positivity)
  exact (hu _ hs.1 _).trans (hh.trans (le_mul_of_one_le_right (hL.le.trans hh)
    (one_le_exp (mul_nonneg hD hs.1))))

#print axioms front_max

end NonLocalLib.Application.E7Fifth
