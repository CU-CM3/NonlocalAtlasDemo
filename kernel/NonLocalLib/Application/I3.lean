module

public import NonLocalLib.Kernel.Lifting
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-!
# I3 · Ghosh, Salo and Uhlmann (2020)

E contains exterior extensions, W contains interior variations and H
represents the interior L² space. R restricts functions to the interior.
-/

public section

namespace NonLocalLib.Application.I3

open NonLocalLib.Kernel

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- claim: I3-t1-3@1
/-- Theorem 1.3(a), via Lemma 4.1, pp. 465 and 468. Construct the
adjoint on W by the compact Fredholm alternative. Testing with an exterior
solution minus its datum gives the annihilator identity and hence density.
Exterior unique continuation, compact shift, nonresonance, density of
interior tests and the concrete solution map are inputs. Part (b) concerns
a stronger topology and is outside this proof. -/
theorem runge [CompleteSpace H] (W F : Submodule ℝ E) [CompleteSpace W]
    (R : E →L[ℝ] H) (B : E →L[ℝ] E →L[ℝ] ℝ) (P : F →ₗ[ℝ] E)
    (interior : DenseRange (fun w : W => R w))
    (exterior : ∀ f : F, R f = 0) (trace : ∀ f : F, P f - f ∈ W)
    (state : ∀ f : F, ∀ w ∈ W, B w (P f) = 0)
    (continuation : ∀ φ : W, (∀ f : F, B φ f = 0) → φ = 0)
    (M : W →L[ℝ] W →L[ℝ] ℝ) (compact : IsCompactOperator M)
    (shifted : IsCoercive (B.bilinearComp W.subtypeL W.subtypeL + M))
    (homogeneous : ∀ v, (B.bilinearComp W.subtypeL W.subtypeL) v = 0 → v = 0) :
    DenseRange (fun f : F => R (P f)) := by
  let Q := R.toLinearMap.comp P
  change Dense (Q.range : Set H)
  rw [Submodule.dense_iff_topologicalClosure_eq_top,
    Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro v hv
  have annihilate (f : F) : inner ℝ v (R (P f)) = 0 :=
    (Q.range.mem_orthogonal' v).mp hv _ ⟨f, rfl⟩
  have bij := Lifting.bijective_of_compact_shift
    (B.bilinearComp W.subtypeL W.subtypeL) M shifted compact homogeneous
  obtain ⟨φ, hφ⟩ := bij.surjective (Variational.pivotLoad (R.comp W.subtypeL) v)
  have adjoint (w : E) (hw : w ∈ W) : B φ w = inner ℝ v (R w) := by
    change (B.bilinearComp W.subtypeL W.subtypeL) φ ⟨w, hw⟩ = _
    rw [hφ]
    rfl
  have zero : φ = 0 := by
    apply continuation
    intro f
    have h := adjoint _ (trace f)
    rw [map_sub, state f _ φ.property, map_sub, exterior, sub_zero, annihilate] at h
    exact neg_eq_zero.mp (by rwa [zero_sub] at h)
  apply interior.eq_of_inner_left ℝ
  intro w
  rw [← adjoint w w.property, zero, Submodule.coe_zero, map_zero, inner_zero_left]
  rfl

#print axioms runge

-- claim: I3-t1-1@1
/-- Theorem 1.1, proof on p. 466. From equality of the two exterior
pairings and the variational equations, derive the vanishing potential
pairing. Extend it using density on both sides. The two Runge hypotheses,
the representation of the measurements and the bounded multiplication
operator for the potential difference must be verified in the PDE setting. -/
theorem potentialRecovery (W F G : Submodule ℝ E)
    (R : E →L[ℝ] H) (P : F →ₗ[ℝ] E) (Q : G →ₗ[ℝ] E)
    (B₁ B₂ : E →L[ℝ] E →L[ℝ] ℝ) (M : H →L[ℝ] H) (one q₁ q₂ : H)
    (constant : M one = q₁ - q₂)
    (potential : ∀ u v, B₁ u v - B₂ u v = inner ℝ (M (R u)) (R v))
    (trace₁ : ∀ f : F, P f - f ∈ W) (trace₂ : ∀ g : G, Q g - g ∈ W)
    (state₁ : ∀ f : F, ∀ w ∈ W, B₁ (P f) w = 0)
    (state₂ : ∀ g : G, ∀ w ∈ W, B₂ w (Q g) = 0)
    (runge₁ : DenseRange (fun f : F => R (P f)))
    (runge₂ : DenseRange (fun g : G => R (Q g)))
    (measured : ∀ (f : F) (g : G), B₁ (P f) g = B₂ f (Q g)) : q₁ = q₂ := by
  have vanishes (f : F) : M (R (P f)) = 0 := by
    apply runge₂.eq_of_inner_left ℝ
    intro g
    have h₁ := state₁ f _ (trace₂ g)
    rw [map_sub, sub_eq_zero] at h₁
    have h₂ := state₂ g _ (trace₁ f)
    rw [map_sub B₂] at h₂
    change B₂ (P f) (Q g) - B₂ f (Q g) = 0 at h₂
    rw [inner_zero_left, ← potential, h₁, sub_eq_zero.mp h₂, measured, sub_self]
  have all : (M : H → H) = (fun _ => 0) :=
    runge₁.equalizer M.continuous continuous_const (funext vanishes)
  exact sub_eq_zero.mp (constant.symm.trans (congrFun all one))

#print axioms potentialRecovery

end NonLocalLib.Application.I3
