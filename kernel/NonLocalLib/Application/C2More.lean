module

public import NonLocalLib.Kernel.TensorCalculus
public import NonLocalLib.Kernel.WeightedCalculus
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Tactic.Abel

/-!
# C2 · Vector identities, tensors and weighted adjoints

Additional results for the 7 September 2011 preprint. Tensor fields
are rectangular Euclidean arrays. The identities involving a radial
weight first assume separate integrability of both terms in each row.
-/

@[expose] public section

open MeasureTheory NonLocalLib.Kernel NonLocalLib.Kernel.EdgeKernel

noncomputable section

namespace NonLocalLib.Application.C2

abbrev Coordinates (n : ℕ) := EuclideanSpace ℝ (Fin n)

section Algebra

variable {X : Type*} [MeasurableSpace X]

-- claim: C2-P3.1@1
/-- Proposition 3.1, (3.9a)–(3.9d), pp. 9–10. Prove both vanishing
compositions, the trace identity in arbitrary finite dimension, and
the three-dimensional tensor decomposition. The same skew kernel is
used in each composition. The last equality assumes integrability of
the tensor and gradient rows. No statement on the full null spaces
or minimal operator domains is included. -/
theorem vectorIdentities (μ : Measure X) (α : X → X → Vec3)
    (ha : ∀ x y, α y x = -α x y) (u : X → Vec3) (v : X → ℝ)
    (hd : ∀ x, Integrable ((tensorDiv 3 α ha).edge ((tensorDiv 3 α ha).dual u) x) μ)
    (hg : ∀ x, Integrable ((gradient α ha).edge ((gradient α ha).dual u) x) μ) :
    (divergence α ha).point μ ((curl α ha).dual u) = 0 ∧
    (curl α ha).point μ ((divergence α ha).dual v) = 0 ∧
    (∀ (n : ℕ) (β : X → X → Coordinates n) (hb : ∀ x y, β y x = -β x y)
      (w : X → Coordinates n) (x y : X),
      (gradient β hb).dual w x y = tensorTrace ((tensorDiv n β hb).dual w x y)) ∧
    (tensorDiv 3 α ha).point μ ((tensorDiv 3 α ha).dual u) -
      (gradient α ha).point μ ((gradient α ha).dual u) =
      (curl α ha).point μ ((curl α ha).dual u) :=
  ⟨div_curl_point α ha μ u, curl_div_point α ha μ v,
    fun _ β hb w => dual_trace β hb w,
    funext fun x => tensor_minus_gradient α ha μ u x (hd x) (hg x)⟩

#print axioms vectorIdentities

-- claim: C2-P5.5@1
/-- Proposition 5.5, (5.5a)–(5.5c), p. 23. For divergence, gradient
and curl the weighted row integral of the two-point dual represents
the transpose in the integral pairing. The proof permits signed,
nonsymmetric weights. It assumes the product bounds in PairIntegrable
and almost-everywhere integrability of the weighted dual rows. It does
not construct an unbounded Hilbert-space adjoint on a maximal domain. -/
theorem weightedAdjoints {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (μ : Measure X) [SFinite μ] (ω : X → X → ℝ)
    (α β : X → X → E) (γ : X → X → Vec3)
    (ha : ∀ x y, α y x = -α x y) (hb : ∀ x y, β y x = -β x y)
    (hc : ∀ x y, γ y x = -γ x y) :
    (divergence α ha).WeightedAdjoint μ ω ∧
    (gradient β hb).WeightedAdjoint μ ω ∧
    (curl γ hc).WeightedAdjoint μ ω :=
  ⟨weighted_adjoint _ _ _, weighted_adjoint _ _ _, weighted_adjoint _ _ _⟩

#print axioms weightedAdjoints

-- claim: C2-C5.1@1
/-- Corollary 5.1, (5.6)–(5.7), p. 24. Verify the weighted transpose
pairing for rectangular tensor fields and the rank-one form of its
edge adjoint. The tensor inner product is the Frobenius pairing. Uses
the same product and dual-row integrability hypotheses as Proposition
5.5. Function-space domain and closure questions are not asserted. -/
theorem weightedTensor (μ : Measure X) [SFinite μ] (ω : X → X → ℝ)
    (m n : ℕ) (α : X → X → Coordinates n) (ha : ∀ x y, α y x = -α x y) :
    (tensorDiv m α ha).WeightedAdjoint μ ω ∧
      ∀ (u : X → Coordinates m) (x y : X),
        (tensorDiv m α ha).dual u x y = outer (α x y) (u x - u y) :=
  ⟨weighted_adjoint _ _ _, fun _ _ _ => rfl⟩

#print axioms weightedTensor

end Algebra

section Radial

variable {n : ℕ}

def direction (x y : Coordinates n) := ‖y - x‖⁻¹ • (y - x)

def radial (ε : ℝ) (φ : ℝ → ℝ) (x y : Coordinates n) :=
  if ‖y - x‖ < ε then ‖y - x‖ * φ ‖y - x‖ else 0

theorem direction_skew (x y : Coordinates n) : direction y x = -direction x y := by
  unfold direction
  rw [norm_sub_rev, ← neg_sub y x, smul_neg]

theorem direction_odd (x z : Coordinates n) :
    direction x (x - z) = -direction x (x + z) := by
  unfold direction
  rw [show x - z - x = -z by abel, add_sub_cancel_left, norm_neg, smul_neg]

theorem radial_symm (ε : ℝ) (φ : ℝ → ℝ) (x y : Coordinates n) :
    radial ε φ y x = radial ε φ x y := by
  unfold radial
  rw [norm_sub_rev x y]

theorem radial_even (ε : ℝ) (φ : ℝ → ℝ) (x z : Coordinates n) :
    radial ε φ x (x - z) = radial ε φ x (x + z) := by
  unfold radial
  rw [show x - z - x = -z by abel, add_sub_cancel_left, norm_neg]

abbrev D (n : ℕ) := divergence (direction (n := n)) direction_skew
abbrev G (n : ℕ) := gradient (direction (n := n)) direction_skew
abbrev C := curl (direction (n := 3)) direction_skew

theorem gradient_sign (ε : ℝ) (φ : ℝ → ℝ) (u : Coordinates n → ℝ) (x : Coordinates n)
    (hg : (G n).RowData volume (radial ε φ) u x) :
    (D n).weightedDual volume (radial ε φ) u x = -(G n).weighted volume (radial ε φ) u x := by
  have h := centered_sign (K := G n) (L := D n) (σ := 1)
    (fun _ _ _ => by rw [one_smul]; rfl)
    (radial_symm ε φ) (radial_even ε φ)
    (fun p z v => by
      change v • direction p (p - z) = -(v • direction p (p + z))
      rw [direction_odd, smul_neg]) u x hg
  simpa using h

-- claim: C2-L5.1@1
/-- Lemma 5.1, (5.9)–(5.11), pp. 24–25. For the exact radial weight
and unit bond, each gradient component is the negative of the matching
weighted divergence dual component. The two row terms must be separately
integrable. Reflection proves the sign without a second-moment condition.
No singular principal-value extension is included. -/
theorem componentOpposite (ε : ℝ) (φ : ℝ → ℝ) (u : Coordinates n → ℝ)
    (x : Coordinates n) (j : Fin n) (hg : (G n).RowData volume (radial ε φ) u x) :
    (G n).weighted volume (radial ε φ) u x j =
      -((D n).weightedDual volume (radial ε φ) u x j) := by
  rw [gradient_sign ε φ u x hg]
  simp

#print axioms componentOpposite

-- claim: C2-C5.2@1
/-- Corollary 5.2, (5.12), p. 25. Centering and reflection give both
negative divergence/gradient signs and the positive curl sign for the
radial weight (5.9). Curl acts in three dimensions. Both pieces of each
row are assumed integrable. The formulas identify the weighted dual
candidates pointwise. Pairing domains are treated in Proposition 5.5. -/
theorem radialSigns (ε : ℝ) (φ : ℝ → ℝ) (u : Coordinates n → ℝ)
    (v : Coordinates n → Coordinates n) (w : Vec3 → Vec3)
    (x : Coordinates n) (p : Vec3)
    (hd : (D n).RowData volume (radial ε φ) v x)
    (hg : (G n).RowData volume (radial ε φ) u x)
    (hc : C.RowData volume (radial ε φ) w p) :
    (G n).weightedDual volume (radial ε φ) v x = -(D n).weighted volume (radial ε φ) v x ∧
    (D n).weightedDual volume (radial ε φ) u x = -(G n).weighted volume (radial ε φ) u x ∧
    C.weightedDual volume (radial ε φ) w p = C.weighted volume (radial ε φ) w p := by
  refine ⟨?_, gradient_sign ε φ u x hg, ?_⟩
  · have h := centered_sign (K := D n) (L := G n) (σ := 1)
      (fun _ _ _ => by rw [one_smul]; rfl)
      (radial_symm ε φ) (radial_even ε φ)
      (fun q z e => by
        change inner ℝ (direction q (q - z)) e = -inner ℝ (direction q (q + z)) e
        rw [direction_odd, inner_neg_left]) v x hd
    simpa using h
  · have h := centered_sign (K := C) (L := C) (σ := -1)
      (fun _ _ _ => by rw [neg_one_smul]; rfl)
      (radial_symm ε φ) (radial_even ε φ)
      (fun q z e => by
        change crossLeft (direction q (q - z)) e = -crossLeft (direction q (q + z)) e
        rw [direction_odd]
        simp only [crossLeft, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_neg,
          LinearMap.neg_apply]) w p hc
    simpa using h

#print axioms radialSigns

end Radial

end NonLocalLib.Application.C2
