module

public import NonLocalLib.Application.E7FifthPeak32
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Independent local and nonlocal integration by parts

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–12.
In a smooth slice A, G, J and P represent Δu, ∇u, ∇u·∇Ku and
−ΔKu. The testing identities are structural for arbitrary scalar
compositions. No estimate on mass, maxima or entropy is an input.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E7Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

namespace Entropy
open Dissipation E6Continue.Spectral E7Entropy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {H h g W : ℝ → ℝ} {v A₀ J P : E → ℝ} {G : E → E} {w : Waves E}

def jumpTest (b : ℝ) (u : E → ℝ) (H : ℝ → ℝ) (p : E × E) :=
  radial (b+2) (p.1-p.2)*(H (u p.1)-H (u p.2))*(u p.1-u p.2)

def tested (B : ℝ) (H h : ℝ → ℝ) : Prop :=
  ContinuousOn h (Icc (0:ℝ) B) ∧ ∀ x ∈ Icc (0:ℝ) B, HasDerivAt H (h x) x

structure Smooth (s δ μ B : ℝ) (u v A₀ J P : E → ℝ) (G : E → E) (w : Waves E) : Prop where
  meas : Measurable u
  range : ∀ x, u x ∈ Icc (0:ℝ) B
  localInt : Integrable A₀
  transportInt : Integrable J
  pressureInt : Integrable P
  gradInt : Integrable (fun x => ‖G x‖^2)
  wave : ⇑w =ᵐ[volume] complexify u
  spectral : Integrable (fractional (2-2*s) w)
  evolution : ∀ᵐ x, v x = δ * A₀ x + J x - (u x+μ)*P x
  laplace : ∀ H h, tested B H h →
    (∫ x, H (u x) * A₀ x) = -(∫ x, h (u x) * ‖G x‖^2)
  transport : ∀ H h, tested B H h → H 0 = 0 →
    (∫ x, h (u x) * J x) = ∫ x, H (u x) * P x
  riesz : ∀ H h, tested B H h →
    (∫ x, H (u x) * P x) =
      coefficient E (2-2*s) * (∫ p, jumpTest (Dissipation.order E s) u H p ∂pairs E)

variable {F : E → ℝ}

omit [Nontrivial E] in
theorem test_int (hm : Measurable u) (hu : ∀ x, u x ∈ Icc (0:ℝ) B)
    (hh : ContinuousOn h (Icc (0:ℝ) B)) (hi : Integrable F) :
    Integrable (fun x => h (u x) * F x) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hh
  have he : Measurable (h ∘ u) := hh.domRestrict.measurable.comp (hm.subtype_mk (h:=hu))
  exact hi.bdd_mul he.aestronglyMeasurable (Eventually.of_forall fun x => hC _ (hu x))

theorem Law.corrected (hh : Law B H h g) (μ : ℝ) :
    tested B (correction μ H h) (fun x => (x+μ)*g x) :=
  ⟨(continuousOn_id.add continuousOn_const).mul hh.cont,hh.derivative μ⟩

theorem Law.continuous (hh : Law B H h g) : ContinuousOn H (Icc (0:ℝ) B) :=
  fun x hx => (hh.first x hx).continuousAt.continuousWithinAt

end Entropy

end NonLocalLib.Application.E7Fifth
