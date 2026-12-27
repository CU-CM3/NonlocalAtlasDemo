module

public import NonLocalLib.Application.C9EmbeddingRadial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The near L1 mass and far dual norm of the positive Riesz kernel
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Embedding
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Scale Dirichlet Rotation
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average

variable {U V W : Field n} {T : Field n →L[ℝ] Field n}


def raw (s : ℝ) (x : X) := ‖x‖^(s-(n:ℝ))

def near (s b : ℝ) (x : X) := if ‖x‖ ≤ b then raw s x else 0

def far (s b : ℝ) (x : X) := if b < ‖x‖ then raw s x else 0

def headMass (n : ℕ) (s : ℝ) := area n / s

def expo (n : ℕ) (s a : ℝ) := (s-n)*a+n

def tailMass (n : ℕ) (s a : ℝ) := (area n / |expo n s a|)^a⁻¹

theorem near_nn (s b : ℝ) (x : X) : 0 ≤ near s b x := by unfold near raw; split <;> positivity
theorem far_nn (s b : ℝ) (x : X) : 0 ≤ far s b x := by unfold far raw; split <;> positivity

theorem split_kernel (s b : ℝ) (x : X) : raw s x = near s b x + far s b x := by
  by_cases h : ‖x‖ ≤ b
  · simp [near,far,h,not_lt.mpr h]
  simp [near,far,h,not_le.mp h]

theorem near_meas (s b : ℝ) : Measurable (near (n:=n) s b) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (measurable_norm.pow_const _) measurable_const

theorem far_meas (s b : ℝ) : Measurable (far (n:=n) s b) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_norm)
    (measurable_norm.pow_const _) measurable_const

theorem near_mass [NeZero n] (hs : 0 < s) (hb : 0 < b) :
    Integrable (near (n:=n) s b) ∧
    (∫ x : X, near s b x) = headMass n s * b^s := by
  have h : near (n:=n) s b = fun x : X => shell n s b ‖x‖ := by
    funext x
    simp [near,raw,shell,hs]
  rw [h,headMass]
  obtain ⟨hi,he⟩ := shells (n:=n) hb hs.ne'
  exact ⟨hi,by rw [he,abs_of_pos hs];ring⟩

theorem far_pow (ha : 0 < a) (he : expo n s a < 0) :
    (fun x : X => ‖far s b x‖ ^ a) = fun x : X => shell n (expo n s a) b ‖x‖ := by
  funext x
  simp only [Real.norm_of_nonneg (far_nn _ _ _),shell,ite_eq_right (not_lt.mpr he.le)]
  by_cases h : b < ‖x‖
  · rw [far,ite_eq_left h,ite_eq_left h,raw,← Real.rpow_mul (norm_nonneg _),expo,add_sub_cancel_right]
  simp [far,h,Real.zero_rpow ha.ne']

theorem far_mass [NeZero n] (ha : 0 < a) (he : expo n s a < 0) (hb : 0 < b) :
    InP a (far (n:=n) s b) ∧
    size a (far (n:=n) s b) = tailMass n s a * b^(expo n s a * a⁻¹) := by
  obtain ⟨hi,h⟩ := shells (n:=n) hb he.ne
  have hm := (mem_iff ha (far_meas (n:=n) s b).aestronglyMeasurable).mpr (by
    rw [far_pow ha he];exact hi)
  refine ⟨hm,?_⟩
  rw [size_moment ha hm,moment,far_pow ha he,h,
    show area n * (b^expo n s a/|expo n s a|) = (area n / |expo n s a|) * b^expo n s a by ring,
    Real.mul_rpow (by unfold area; positivity) (by positivity),
    ← Real.rpow_mul hb.le,tailMass]

end NonLocalLib.Application.C9.Embedding
