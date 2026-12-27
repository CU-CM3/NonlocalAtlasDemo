module

public import NonLocalLib.Application.E6ContinueNormalizer
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform bounds for directional inverse-power moments away from the support
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I3.Moment
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace FourierTransform
open NonLocalLib.Kernel

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n : ℕ} {s a d r R B t : ℝ} {k : ℕ}
local notation "X" => Space n

variable {u g : Space n → ℝ} {w f : Space n → ℂ}
variable {x y v c : Space n} {Ω : Set (Space n)}

/-- A bounded continuous function which vanishes on the open set. -/
structure Gap (u : X → ℝ) (Ω : Set X) : Prop where
  cont : Continuous u
  bound : ∃ B : ℝ, ∀ y, |u y| ≤ B
  op : IsOpen Ω
  zero : ∀ x ∈ Ω, u x = 0

def term (u : X → ℝ) (d : ℝ) (k : ℕ) (v x y : X) : ℝ :=
  u y * ⟪y-x,v⟫^k * ‖y-x‖^(-d)

def moment (u : X → ℝ) (d : ℝ) (k : ℕ) (v x : X) := ∫ y, term u d k v x y

theorem term_meas (hu : Continuous u) (d : ℝ) (k : ℕ) (v x : X) :
    Measurable (term u d k v x) := by
  unfold term
  fun_prop

theorem term_bound (hb : |u y| ≤ B) (hy : 0 < ‖y-x‖) (v : X) (d : ℝ) (k : ℕ) :
    ‖term u d k v x y‖ ≤ B * ‖v‖^k * ‖y-x‖^(-(d-(k:ℝ))) := by
  rw [term,norm_mul,norm_mul,norm_pow,Real.norm_of_nonneg (rpow_nonneg hy.le _),
    Real.norm_eq_abs]
  have hh := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜:=ℝ) (y-x) v) k
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hb hh (by positivity)
    ((abs_nonneg _).trans hb)) (rpow_nonneg hy.le _)).trans_eq ?_
  rw [mul_pow,show -(d-(k:ℝ)) = (k:ℝ)+(-d) by ring,rpow_add hy,rpow_natCast]
  ring

theorem local_distance (hu : Gap u Ω) (hx : x ∈ Ω) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ z in 𝓝 x, ∀ y : X, u y ≠ 0 →
      1 + ‖y‖ ≤ L * ‖y-z‖ := by
  obtain ⟨r,hr,hrx⟩ := Metric.isOpen_iff.mp hu.op x hx
  let L := 1 + (1+‖x‖+r)/(r/2)
  refine ⟨L, by unfold L;positivity,?_⟩
  filter_upwards [ball_mem_nhds x (half_pos hr)] with z hz y hy
  have he : r ≤ dist y x :=
    le_of_not_gt fun he => hy (hu.zero y (hrx (mem_ball.mpr he)))
  have ht := dist_triangle y z x
  rw [mem_ball,dist_eq_norm] at hz
  rw [dist_eq_norm] at he
  simp only [dist_eq_norm] at ht
  have h' : r/2 ≤ ‖y-z‖ := by linarith
  have h₁ := mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ (1+‖x‖+r)/(r/2))
  rw [div_mul_cancel₀ _ (half_pos hr).ne'] at h₁
  unfold L
  rw [add_mul,one_mul]
  linarith [norm_sub_norm_le y x]

end NonLocalLib.Application.I3.Moment
