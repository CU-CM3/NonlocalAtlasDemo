module
public import NonLocalLib.Kernel.TestTube
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Separating a transverse probe from line integrals
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Slicing
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {e : E}
open Module
variable {k : ℕ}
variable {n : E} {J T : Set E} {N : E → E} {A : ℝ}
open NonLocalLib.Kernel.SliceLimit (Test jumps)
open scoped ContDiff
variable {a b : ℝ} {D : Set E} {w f g : E → ℝ}

variable {φ : ℝ → ℝ} {v : Screen e → ℝ}

theorem compact_factor {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [TopologicalSpace Y]
    {ρ : Measure X} {p : X → ℝ} {q : Y → ℝ} {F : X → Y} (hi : Integrable p ρ)
    (hq : Continuous q) (hc : HasCompactSupport q) (hf : Continuous F) :
    Integrable (fun x => p x * q (F x)) ρ := by
  obtain ⟨M,hb⟩ := hc.exists_bound_of_continuous hq
  exact hi.mul_bdd (hq.comp hf).aestronglyMeasurable
    (Eventually.of_forall fun x => hb (F x))

def pairing (e : E) (w : E → ℝ) (φ : ℝ → ℝ) (z : Screen e) :=
  ∫ t, w (point e z t) * φ t

def surfacePairing (J : Set E) (e : E) (g : E → ℝ) (φ : ℝ → ℝ) (z : Screen e) :=
  ∫ t, g (point e z t) * φ t ∂fiber J e z

theorem pairing_int (he : ‖e‖ = 1) (hw : Integrable w volume)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) :
    Integrable (pairing e w φ) volume := by
  have hi := compact_factor hw hφ hc (show Continuous (fun x : E => ⟪e,x⟫) by fun_prop)
  have hh := (split_integrable he hi).integral_prod_right
  simp only [height he] at hh
  exact hh

theorem pairing_eq (he : ‖e‖ = 1) (hw : Integrable w volume)
    (hφ : Continuous φ) (hc : HasCompactSupport φ) (hv : Continuous v)
    (hk : HasCompactSupport v) :
    (∫ x, w x * cylinder e v φ x) = ∫ z, v z * pairing e w φ z := by
  have hi := compact_factor hw hφ hc (show Continuous (fun x : E => ⟪e,x⟫) by fun_prop)
  have hh := compact_factor hi hv hk (screenMap e).continuous
  have heq : (fun x => w x * cylinder e v φ x) =
      (fun x => w x * φ ⟪e,x⟫ * v (screenMap e x)) := by
    funext x; rw [cylinder]; ring
  rw [heq,split_integral he hh]
  simp only [height he,screen_point,pairing,integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)

#print axioms compact_factor
#print axioms pairing_int
#print axioms pairing_eq

end NonLocalLib.Kernel.Slicing
