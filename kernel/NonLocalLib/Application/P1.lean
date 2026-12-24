module

public import NonLocalLib.Kernel.BondModel

/-!
# P1 · Linearization at a fixed reference bond

Silling (2000), publisher excerpts for Linearization and Generalization.
The reference vector is fixed while differentiating the displacement.
The final calculation assumes the central fourth-moment representation
and isotropic decomposition of the homogeneous stiffness tensor.
-/

@[expose] public section

open NonLocalLib.Kernel.BondModel MeasureTheory

noncomputable section

namespace NonLocalLib.Application.P1

-- claim: P1-result-3@1
/-- Linearization, (53) and the micromodulus definition, publisher
excerpt. At a fixed reference bond, a derivative with a linear modulus of
variation gives a quadratic error estimate. The affine force retains the
possibly nonzero reference force. Assumes the stated derivative control
on a ball. Identifying a particular constitutive derivative and
integrating the remainder over bonds are separate. -/
theorem linearize {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → E → E) (ξ : E) (D : E → E →L[ℝ] E) {r K : ℝ} (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hd : ∀ z, ‖z‖ ≤ r → HasFDerivAt (fun η => f η ξ) (D z) z)
    (hl : ∀ z, ‖z‖ ≤ r → ‖D z - D 0‖ ≤ K * ‖z‖) :
    HasFDerivAt (fun η => f η ξ) (D 0) 0 ∧
    ∀ η, ‖η‖ ≤ r → ‖f η ξ - (f 0 ξ + D 0 η)‖ ≤ K * ‖η‖ ^ 2 :=
  ⟨hd 0 (by simpa using hr), fun _ hη => affine_error hK hη hd hl⟩

#print axioms linearize

-- claim: P1-result-4@1
/-- Section 11 as summarized at the opening of Generalization, publisher
excerpt. For an integrable central fourth-moment stiffness in dimension
three, index interchange and the isotropic decomposition force equal
Lamé constants and hence Poisson ratio one quarter. This is an independent
conditional derivation. The homogeneous stiffness representation and
the usual Lamé-to-Poisson formula are inputs. -/
theorem centralPoisson {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (w : X → ℝ) (a : X → Fin 3 → ℝ) {lam shear : ℝ} (hμ : 0 < shear)
    (h : ∀ i j k l, Integrable (fun x => w x * a x i * a x j * a x k * a x l) μ ∧
      stiffness μ w a i j k l = isotropic lam shear i j k l) :
    lam = shear ∧ lam / (2 * (lam + shear)) = 1 / 4 :=
  poisson_quarter μ w a hμ (fun i j k l => (h i j k l).2)

#print axioms centralPoisson

end NonLocalLib.Application.P1
