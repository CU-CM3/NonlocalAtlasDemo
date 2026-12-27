module

public import NonLocalLib.Application.C9RotationTruncate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# One compact smooth sequence in all finite Lp spaces of a function
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Rotation
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average


def denseSeq (χ : C10.Cutoffs n) (f : X → ℝ) (k : ℕ) :=
  truncate χ (mean (movePoint n) (law n k) f) k

theorem dense_smooth (χ : C10.Cutoffs n) (hp : 1 ≤ p) (hf : MemLp f p volume) (k : ℕ) :
    ContDiff ℝ ∞ (denseSeq χ f k) :=
  (χ.smooth k).mul (C10.Average.smooth (hf.locallyIntegrable hp) k)

theorem dense_compact (χ : C10.Cutoffs n) (f : X → ℝ) (k : ℕ) :
    HasCompactSupport (denseSeq χ f k) := (χ.compact k).mul_right

theorem dense_mem (χ : C10.Cutoffs n) (hp : 1 ≤ p) (hf : MemLp f p volume) (k : ℕ) :
    MemLp (denseSeq χ f k) q volume :=
  (dense_smooth χ hp hf k).continuous.memLp_of_hasCompactSupport (dense_compact _ _ _)

theorem dense_le (χ : C10.Cutoffs n) (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p volume) (k : ℕ) :
    eLpNorm (denseSeq χ f k) p volume ≤ eLpNorm f p volume := by
  refine le_trans ?_ (mean_est (law n k) hp ht hf).2
  exact eLpNorm_mono_ae (dense_mem (q:=p) χ hp hf k).aestronglyMeasurable
    (ae_of_all _ fun x => (truncate_le _ _ _ x).1)

theorem dense_lim (χ : C10.Cutoffs n) (hp : 1 ≤ p) (ht : p ≠ ⊤) (hf : MemLp f p volume) :
    Tendsto (fun k => eLpNorm (denseSeq χ f k - f) p volume) atTop (𝓝 0) := by
  have h := (lpConverges (movePoint n) hp ht hf).add (truncate_lim χ hp ht hf)
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => zero_le) ?_
  intro k
  let v := mean (movePoint n) (law n k) f
  have e : denseSeq χ f k - f = truncate χ (v-f) k + (truncate χ f k - f) := by
    unfold denseSeq truncate v
    rw [mul_sub,sub_add_sub_cancel]
  dsimp only
  rw [e]
  exact (eLpNorm_add_le hp).trans (add_le_add
    (eLpNorm_mono_ae (truncate_mem χ ((meanMemLp (movePoint n) (law n k) hp ht hf).sub hf) k).aestronglyMeasurable
      (ae_of_all _ fun x => (truncate_le χ (v-f) k x).1)) le_rfl)

theorem dense_Lp (χ : C10.Cutoffs n) [Fact (1 ≤ p)] (ht : p ≠ ⊤) (U : Scalar n p) :
    Tendsto (fun k => (dense_mem (q:=p) χ Fact.out (Lp.memLp U) k).toLp _) atTop (𝓝 U) := by
  have h := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (denseSeq χ U)
    (dense_mem χ Fact.out (Lp.memLp U)) _ (Lp.memLp U)).mpr (dense_lim χ Fact.out ht (Lp.memLp U))
  rwa [show (Lp.memLp U).toLp _ = U from Lp.ext (Lp.memLp U).coeFn_toLp] at h

end NonLocalLib.Application.C9.Rotation
