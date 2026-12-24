module

public import NonLocalLib.Kernel.Semigroup
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# T2 · Linear upwind flux on the real line

For g(a,b)=a, the spatial integral in (1.3) acts on L¹ by averaging
rightward translations and subtracting the corresponding loss term.
The measure is the displacement rate ω(h) dh/h, not the probability
measure ω(h) dh. This file treats finite displacement rates.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Upwind
open Set MeasureTheory Filter Topology NonLocalLib.Kernel.LinearEvolution

abbrev X := Lp ℝ 1 (volume : Measure ℝ)

def move (h : ℝ) : C(ℝ, ℝ) := ⟨fun x => x + (-h), by fun_prop⟩

theorem moved (h : ℝ) : MeasurePreserving (move h) volume volume :=
  measurePreserving_add_right volume (-h)

def shift (h : ℝ) : X →ₗᵢ[ℝ] X := Lp.compMeasurePreservingₗᵢ ℝ (move h) (moved h)

lemma rep (h : ℝ) (u : X) : ⇑(shift h u) =ᵐ[volume] fun x => u (x-h) := by
  simp only [sub_eq_add_neg]
  exact Lp.coeFn_compMeasurePreserving u (moved h)

lemma shift_add (u : X) (s t : ℝ) : shift s (shift t u) = shift (s+t) u := by
  apply Lp.ext
  have h := (moved s).quasiMeasurePreserving.ae (rep t u)
  filter_upwards [rep s (shift t u),rep (s+t) u,h] with x e₁ e₂ e
  rw [e₁,e₂]
  change (shift t u) (x + -s) = u (x + -s - t) at e
  rw [sub_add_eq_sub_sub]
  exact e

lemma shift_zero (u : X) : shift 0 u = u := by
  apply Lp.ext
  simpa only [sub_zero] using rep 0 u

lemma continuous_shift (u : X) : Continuous (fun s => shift s u) := by
  have f : Continuous move := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : ℝ × ℝ => z.2 + -z.1)
    fun_prop
  exact (continuous_const (y := u)).compMeasurePreservingLp f moved (by simp)

variable (μ : Measure ℝ) [IsFiniteMeasure μ]

def mass (μ : Measure ℝ) := μ.real univ

lemma shift_int (u : X) : Integrable (fun h => shift h u) μ :=
  (integrable_const (μ := μ) ‖u‖).mono' (continuous_shift u).aestronglyMeasurable
    (Eventually.of_forall fun h => (shift h).norm_map u |>.le)

def avg (u : X) : X := ∫ h, shift h u ∂μ

omit [IsFiniteMeasure μ] in
lemma avg_bound (u : X) : ‖avg μ u‖ ≤ mass μ * ‖u‖ := by
  apply le_trans (norm_integral_le_integral_norm _)
  simp only [LinearIsometry.norm_map,integral_const,smul_eq_mul,mass,le_refl]

def gain : X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := avg μ
      map_add' := fun u v => by
        simp only [avg,map_add,integral_add (shift_int μ u) (shift_int μ v)]
      map_smul' := fun c u => by
        simp only [avg,map_smul,integral_smul,RingHom.id_apply] }
    (mass μ) (avg_bound μ)

lemma norm_gain : ‖gain μ‖ ≤ mass μ :=
  (gain μ).opNorm_le_bound (measureReal_nonneg) (avg_bound μ)

def generator : X →L[ℝ] X := gain μ - mass μ • ContinuousLinearMap.id ℝ X

theorem generator_apply (u : X) :
    generator μ u = ∫ h, shift h u - u ∂μ := by
  rw [integral_sub (shift_int μ u) (integrable_const u),integral_const]
  rfl

end NonLocalLib.Application.T2.Upwind
