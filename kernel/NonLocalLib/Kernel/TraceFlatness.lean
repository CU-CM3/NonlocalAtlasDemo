module
public import NonLocalLib.Kernel.TiltedCap
public import NonLocalLib.Kernel.CountableCap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniformly separated traces exclude tilted secants at a common small scale
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {D A J : Set E} {e n x : E} {r : ℝ}
variable {L K σ δ : ℝ} {P : Set E}
variable {F : Type*} [NormedAddCommGroup F] {u : E → F} {c : F}

variable {b : F} {m y z : E} {a t : ℝ}

def jumpTolerance (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (δ σ : ℝ) : ℝ :=
  ((δ/4)^finrank ℝ E * volume.real (ball (0:E) 1) * σ / 4) / 2^finrank ℝ E

theorem tolerance_pos (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hδ : 0 < δ) (hσ : 0 < σ) : 0 < jumpTolerance E δ σ := by
  have hv := unit_ball_positive E
  unfold jumpTolerance
  positivity

theorem no_tilt (hi : Integrable u volume) (hδ : 0 < δ) (hl : δ ≤ 1) (hσ : 0 < σ)
    (hn : ‖n‖ = 1) (hm : ‖m‖ = 1) (hn' : ‖e-n‖ ≤ δ/2) (hm' : ‖e-m‖ ≤ δ/2)
    (hc : capBound u y n c (jumpTolerance E δ σ) t)
    (hb : capBound u z (-m) b (jumpTolerance E δ σ) t)
    (hs : σ ≤ ‖c-b‖) (ht : 2*dist z y < t) : ⟪e,z-y⟫ ≤ δ * dist z y := by
  by_contra! he
  obtain ⟨hr,v,hy,hz⟩ := tilted_caps hl hn hm hn' hm' he
  have hv := unit_ball_positive E
  have ha := tolerance_pos E hδ hσ
  have h1 := hc.real_radius hi ha.le hr ht
  have h2 := hb.real_radius hi ha.le hr ht
  have h3 := (cap_le_both hi hy hz (by positivity)).trans (add_le_add h1 h2)
  let a := jumpTolerance E δ σ * 2^finrank ℝ E * dist z y ^ finrank ℝ E
  have h4 : 4*a ≤ a + a := by
    refine le_trans ?_ h3
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hs (by positivity))
    unfold a jumpTolerance
    rw [mul_pow]
    have hne : (2:ℝ)^finrank ℝ E ≠ 0 := by positivity
    exact le_of_eq (by field_simp)
  have h5 : 0 < a := by unfold a; positivity
  linarith

#print axioms tolerance_pos
#print axioms no_tilt

end NonLocalLib.Kernel.Slicing
