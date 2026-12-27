module

public import NonLocalLib.Application.C9EmbeddingScaling
public import NonLocalLib.Application.C9EmbeddingControl
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A uniform Riesz representation for every pair in the compact test graph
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

variable [Fact (1 ≤ ENNReal.ofReal r)]


def Represents (s : ℝ) (g u : X → ℝ) : Prop :=
  ∀ x : X, Integrable (fun y => raw s y * g (x-y)) ∧
    (∫ y, raw s y * g (x-y)) = u x

theorem Represents.controls (h : Represents s f u) : Controls s f u := by
  intro x
  obtain ⟨hi,he⟩ := h x
  have hh : (fun y => ‖raw s y * f (x-y)‖) = fun y => raw s y * ‖f (x-y)‖ := by
    funext y
    rw [norm_mul,Real.norm_of_nonneg (by unfold raw;positivity : 0 ≤ raw s y)]
  rw [← hh,← he]
  exact ⟨hi.norm,norm_integral_le_integral_norm _⟩

theorem normalized [NeZero n] (hs : 0 < s) (hl : s < 1) (hd : ContDiff ℝ ∞ u)
    (hc : HasCompactSupport u) : Represents s (gammaRiesz n s • source s u) u := by
  intro x
  have e : (fun y => raw s y * (gammaRiesz n s • source s u) (x-y)) =
      fun y => kernelI s y * source s u (x-y) := by
    funext y
    rw [Pi.smul_apply,smul_eq_mul,raw,kernelI]
    ring
  rw [e]
  exact real_reconstruction hs hl hd hc x

variable [NeZero n]

theorem represent_tests (hs : 0 < s) (hl : s < 1) (hr : 1 < r) :
    ∃ B : ℝ, 0 < B ∧ ∀ (u : X → ℝ) (V : LpV n r),
    ContDiff ℝ ∞ u → HasCompactSupport u → (V : X → X) =ᵐ[volume] C10.grad s u →
      ∃ g : X → ℝ, Continuous g ∧ InP r g ∧ size r g ≤ B * ‖V‖ ∧ Represents s g u := by
  obtain ⟨C,hC,h⟩ := source_bound (n:=n) hs hl hr
  refine ⟨|gammaRiesz n s| * C + 1,by positivity,?_⟩
  intro u V hd hc hv
  obtain ⟨hi,hb⟩ := h u V hd hc hv
  refine ⟨gammaRiesz n s • source s u,(source_cont hs hl hd hc).const_smul _,
    hi.const_smul _,?_,normalized hs hl hd hc⟩
  rw [scale_norm]
  exact (mul_le_mul_of_nonneg_left hb (abs_nonneg _)).trans (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

theorem test_sobolev (hs : 0 < s) (hl : s < 1) (hr : 1 < r) (hsub : s*r < n) :
    ∃ B : ℝ, 0 < B ∧ ∀ z : Graph n r, Test s z →
      InP (starP n s r) z.fst ∧ size (starP n s r) z.fst ≤ B * ‖z.snd‖ := by
  obtain ⟨C,hC,h⟩ := represent_tests (n:=n) hs hl hr
  obtain ⟨A,hA,he⟩ := hls_bound hs hr hsub
  refine ⟨A*C,by positivity,?_⟩
  rintro z ⟨u,hd,hc,hu,hv⟩
  obtain ⟨g,hg,hi,hb,hh⟩ := h u z.snd hd hc hv
  have hj : InP (starP n s r) u := hd.continuous.memLp_of_hasCompactSupport hc
  refine ⟨hj.ae_eq hu.symm,?_⟩
  rw [size_congr _ hu,mul_assoc]
  exact (he g u hi hj hg.measurable hd.continuous.measurable hh.controls).trans
    (mul_le_mul_of_nonneg_left hb hA.le)

#print axioms test_sobolev

end NonLocalLib.Application.C9.Embedding
