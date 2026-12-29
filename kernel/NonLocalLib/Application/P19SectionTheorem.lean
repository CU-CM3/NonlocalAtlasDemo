module
public import NonLocalLib.Application.P19UnboundedLift
public import NonLocalLib.Application.P19AllDirections
public import NonLocalLib.Application.P19TrueSlices
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · The full one-dimensional characterization of special bounded deformation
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


theorem pair_nonzero (B : Module.Basis (Fin d) ℝ (Body d)) (i j : Fin d) :
    B i + B j ≠ 0 := by
  intro h
  have hv := DFunLike.congr_fun (congrArg B.repr h) i
  by_cases hij : i = j
  · subst j
    norm_num at hv
  · simp [hij] at hv

theorem sections_of_special (hd : d = k+1) (B : Module.Basis (Fin d) ℝ (Body d))
    (hs : SBD k U w) : BasisData U w B := by
  obtain ⟨h⟩ := hs
  intro i j _
  exact data_of_sections (all_directions h (by simpa [Body] using hd) (pair_nonzero B i j))

-- claim: P19-t6-8@1
/-- Theorem 6.8, p. 179. The variation hypothesis uses the sum of the L¹
norm of the density and the absolute sum of the atoms on each open chord.
The ray uses ξ itself for both the parameter and the scalar projection.
The Borel carrier represents the actual two-sided jump set up to a null set. -/
theorem one_dimensional_restrictions (hd : d = k+1) (hk : 0 < k)
    (ho : IsOpen U) (hi : IntegrableOn w U) (B : Module.Basis (Fin d) ℝ (Body d)) :
    (BasisData U w B ↔ SBD k U w) ∧
      ∀ h : Deformation k U w, (∀ ξ : Body d, ξ ≠ 0 → Sections h ξ (‖ξ‖⁻¹ • ξ) ‖ξ‖) ∧
        ∀ᵐ e ∂directionMeasure k (Body d),
          surface k (Body d) (h.carrier \ visible h.carrier h.jump e.val) = 0 := by
  have hdim : Module.finrank ℝ (Body d) = k+1 := by simpa [Body] using hd
  exact ⟨⟨special_of_sections hd ho hi,sections_of_special hd B⟩,
    fun h => ⟨fun _ hξ => all_directions h hdim hξ,
      h.cover.covered.detect hdim hk h.measurable h.nonzero⟩⟩

#print axioms pair_nonzero
#print axioms sections_of_special
#print axioms one_dimensional_restrictions

end NonLocalLib.Application.P19.BoundedDeformation
