module

public import NonLocalLib.Application.P2SolidResponse

/-!
# P2 · Isotropy of the linear peridynamic solid

Silling, Epton, Weckner, Xu and Askari (2007), J. Elasticity 88,
151–184, DOI 10.1007/s10659-007-9125-1. Definition 3.2, (50), (69),
(81)–(85) and Proposition 15.1 on p. 173.

Work is tested on the length state as in §13. Isotropy itself, both
for the energy (104) and for the force (105), holds for every admissible
deformation, independently of any choice of tests. The ball is the
reference horizon. A linear isometry includes every reference rotation.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Solid
open MeasureTheory Filter Topology Set NonLocalLib.Kernel.EdgeKernel
open NonLocalLib.Application.P2Isotropy
open scoped RealInnerProductSpace

variable {δ k α μ : ℝ} {w : ℝ → ℝ} {Y : Vec3 → Vec3}

-- claim: P2-result-6@1
/-- For a spherical influence, the real-valued energy domain is closed
under reference rotations. The energy is invariant and the force
commutes with composition. The scalar force is also checked by a
variation of (104). The conclusions hold for arbitrary material
constants and hence for the positive constants in Definition 15.1. -/
theorem solid_isotropic (h : Influence δ w) (k α : ℝ) :
    0 < mass δ w ∧
    ∀ Y : Vec3 → Vec3, Admissible δ w Y →
    (∀ V : Vec3 → ℝ, Test δ w Y V →
      HasDerivAt (fun t : ℝ => density δ k α w (fun z => lengthChange Y z + t * V z))
        (∫ z, intensity δ k α w Y z * V z ∂bonds δ) 0) ∧
    ∀ Q : Vec3 ≃ₗᵢ[ℝ] Vec3, Admissible δ w (Y ∘ Q) ∧
      density δ k α w (lengthChange (Y ∘ Q)) = density δ k α w (lengthChange Y) ∧
      force δ k α w (Y ∘ Q) = force δ k α w Y ∘ Q := by
  refine ⟨h.pos, fun Y a => ⟨fun _ v => scalar_force h a k α v, fun Q => ?_⟩⟩
  rw [identify, identify]
  exact ⟨(composition δ w Y Q).mpr a, (isotropy δ k α w Y Q).2⟩

#print axioms solid_isotropic

end NonLocalLib.Application.P2.Solid
