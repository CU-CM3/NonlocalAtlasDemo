module

public import NonLocalLib.Application.P18SectionsContact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Reading off a jump from limiting differences of averages
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.Sections
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
variable {D : Set Plane} {T t r : ℝ} {x : Plane}

variable {u : ℝ → State} {f : State} {d v z w : Plane} {a b : ℝ}

theorem approaching {A : ℝ → Set Plane}
    (h : Tendsto (fun r => residual f (fun _ => a) (A r) r) (𝓝[>] 0) (𝓝 0))
    (hz : ∀ r > 0, ball (offset x d r) r ⊆ A (3*r))
    (ha : ∀ r > 0, A (3*r) ⊆ ball x (3*r)) :
    Tendsto (fun r => sample f (offset x d r) r) (𝓝[>] 0) (𝓝 a) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have ht := (h.comp triple).const_mul 9
  rw [mul_zero] at ht
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) _ ht
  filter_upwards [self_mem_nhdsWithin] with r hr
  have he := deviation f (continuous_const (y := a)) hr (hz r hr) (ha r hr)
  rwa [mean_const _ _ hr,← Real.dist_eq] at he

theorem regular.sample_limit (h : regular f x) :
    ∃ a, ∀ d : Plane, ‖d‖ = 1 →
      Tendsto (fun r => sample f (offset x d r) r) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨a,h⟩ := h
  exact ⟨a,fun d hd => approaching (A := ball x) h (fun _ => near hd x)
    (fun _ _ => Subset.rfl)⟩

def delta (f : State) (x d : Plane) (r : ℝ) :=
  sample f (offset x d r) r - sample f (offset x (-d) r) r

theorem regular.delta_zero (h : regular f x) (hd : ‖d‖ = 1) :
    Tendsto (delta f x d) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨a,ha⟩ := h.sample_limit
  have hx := (ha d hd).sub (ha (-d) ((norm_neg _).trans hd))
  rw [sub_self] at hx
  exact hx

theorem side.profile (h : side f x v a) (k : side f x (-v) b)
    (hv : ‖v‖ = 1) (hd : ‖d‖ = 1) (he : 1/2 ≤ ⟪d,v⟫) :
    Tendsto (delta f x d) (𝓝[>] 0) (𝓝 (a-b)) := by
  have hm : 1/2 ≤ ⟪-d,-v⟫ := by simpa using he
  exact (approaching (A := half x v) h (fun _ => inside hd hv he x)
    (fun _ _ _ hy => hy.1)).sub (approaching (A := half x (-v)) k
      (fun _ => inside ((norm_neg _).trans hd) ((norm_neg _).trans hv) hm x)
      (fun _ _ _ hy => hy.1))

def axes : OrthonormalBasis (Fin 2) ℝ Plane := EuclideanSpace.basisFun _ _

theorem components (v : Plane) :
    ⟪axes 0,v⟫^2 + ⟪axes 1,v⟫^2 = ‖v‖^2 := by
  have h := axes.sum_inner_mul_inner v v
  rw [Fin.sum_univ_two,real_inner_self_eq_norm_sq,real_inner_comm (axes 0) v,
    real_inner_comm (axes 1) v,← sq,← sq] at h
  exact h

theorem oblique (hv : ‖v‖ = 1) : ∃ i : Fin 2, 1/2 ≤ |⟪axes i,v⟫| := by
  by_contra! h
  have h₀ := pow_lt_pow_left₀ (h 0) (abs_nonneg _) (by norm_num : (2:ℕ) ≠ 0)
  have h₁ := pow_lt_pow_left₀ (h 1) (abs_nonneg _) (by norm_num : (2:ℕ) ≠ 0)
  rw [sq_abs] at h₀ h₁
  have he := components v
  rw [hv] at he
  linarith only [h₀,h₁,he]

theorem jump.visible (h : jump f x) :
    ∃ (i : Fin 2) (a : ℝ), a ≠ 0 ∧ Tendsto (delta f x (axes i)) (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨v,a,b,hv,hab,h₁,h₂⟩ := h
  obtain ⟨i,hi⟩ := oblique hv
  rcases le_abs.mp hi with h|h
  · exact ⟨i,_,sub_ne_zero.mpr hab,h₁.profile h₂ hv (axes.orthonormal.1 i) h⟩
  rw [← inner_neg_right] at h
  have h₃ : side f x (- -v) a := by simpa using h₁
  exact ⟨i,_,sub_ne_zero.mpr hab.symm,h₂.profile h₃ ((norm_neg _).trans hv)
    (axes.orthonormal.1 i) h⟩

end NonLocalLib.Application.P18.Sections
