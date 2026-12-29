module
public import NonLocalLib.Kernel.UpperDensity
public import NonLocalLib.Application.P19Tensor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Screen densities of individual signed deformation components
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}
variable {h : BD U w}
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide jumps)
variable {k : ℕ}

variable {g : Screen e → ℝ} {a b c s t M K L : ℝ} {y z : Screen e}

theorem projected_charge (μ : Measure (Body d)) [IsFiniteMeasure μ] (e : Body d) :
    ∀ᵐ y : Screen e ∂volume, ∃ K : ℝ, 0 ≤ K ∧ ∃ s : ℝ, 0 < s ∧
    ∀ t, 0 < t → t ≤ s → ∀ φ : Body d → ℝ, Continuous φ → HasCompactSupport φ →
      (∀ x, φ x ≠ 0 → screenMap e x ∈ closedBall y t) →
      ∀ M, 0 ≤ M → (∀ x, |φ x| ≤ M) →
      |∫ x, φ x ∂μ| ≤ K * t^Module.finrank ℝ (Screen e) * M := by
  filter_upwards [upper_density (μ.map (screenMap e))] with y hy
  obtain ⟨K,hk,s,hs,hh⟩ := hy
  refine ⟨K,hk,s,hs,fun t ht ht' φ hc hf hb M hM hφ => ?_⟩
  have hm := (screenMap e).continuous.measurable
  let A := screenMap e ⁻¹' closedBall y t
  have he : μ.real A = (μ.map (screenMap e)).real (closedBall y t) := by
    rw [Measure.real,Measure.real,Measure.map_apply hm measurableSet_closedBall]
  have hsup : Function.support φ ⊆ A := fun x hx => hb x hx
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    (s:=A) (fun x hx => not_not.mp (fun h => hx (hsup h)))]
  have hlim : |∫ x in A, φ x ∂μ| ≤ μ.real A * M := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hu := integral_mono (hc.integrable_of_hasCompactSupport (μ:=μ.restrict A) hf).norm
      (integrable_const M) (show (fun x => ‖φ x‖) ≤ fun _ => M from by
        intro x; simpa [Real.norm_eq_abs] using hφ x)
    rw [integral_const,smul_eq_mul,measureReal_restrict_apply_univ] at hu
    exact hu
  rw [he] at hlim
  exact hlim.trans (mul_le_mul_of_nonneg_right (hh t ht ht') hM)

def uniformCost (U : Set (Body d)) (w : Body d → Body d) (e p : Body d)
    (y : Screen e) (s K : ℝ) : Prop :=
  ∀ t, 0 < t → t ≤ s → ∀ φ : Body d → ℝ, TestOn U φ →
    (∀ x, φ x ≠ 0 → screenMap e x ∈ closedBall y t) → ∀ M, 0 ≤ M → (∀ x, |φ x| ≤ M) →
    |component U w p e φ| ≤ K * t^Module.finrank ℝ (Screen e) * M

theorem BD.screened (h : BD U w) (e p : Body d) :
    ∀ᵐ y : Screen e ∂volume, ∃ K : ℝ, 0 ≤ K ∧ ∃ s : ℝ, 0 < s ∧ uniformCost U w e p y s K := by
  obtain ⟨_,m,_,hact⟩ := h.acts p e
  have := m.pos_finite
  have := m.neg_finite
  filter_upwards [projected_charge m.pos e,projected_charge m.neg e] with y hp hn
  obtain ⟨K,hk,s,hs,hp⟩ := hp
  obtain ⟨L,hl,t,ht,hn⟩ := hn
  refine ⟨K+L,by positivity,min s t,lt_min hs ht,fun r hr hr' φ hd hb M hM hφ => ?_⟩
  rw [hact φ hd,add_mul,add_mul]
  exact (abs_sub _ _).trans (add_le_add
    (hp _ hr (le_min_iff.mp hr').1 _ hd.diff.continuous hd.compact hb M hM hφ)
    (hn _ hr (le_min_iff.mp hr').2 _ hd.diff.continuous hd.compact hb M hM hφ))

#print axioms projected_charge
#print axioms BD.screened

end NonLocalLib.Application.P19.BoundedDeformation
