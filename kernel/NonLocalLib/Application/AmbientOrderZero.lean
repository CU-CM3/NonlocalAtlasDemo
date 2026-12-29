module
public import NonLocalLib.Application.C10MeasuresSigned
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interior order-zero functionals on C¹ tests, with a common mass budget
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.BoundedTest
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal
open CompactlySupportedContinuousMap NonLocalLib.Application.C10.SignedRiesz
open scoped CompactlySupported
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {U : Set X} {L : (X → ℝ) → ℝ} {C : ℝ}

structure TestOn (U : Set X) (φ : X → ℝ) : Prop where
  diff : ContDiff ℝ 1 φ
  compact : HasCompactSupport φ
  inside : tsupport φ ⊆ U

/-- An order-zero distribution on an arbitrary open region, tested on
ambient compactly supported C¹ functions. The estimate is only on the
unit ball of tests. There is no boundary term in the data. -/
structure Cost (U : Set X) (L : (X → ℝ) → ℝ) (C : ℝ) : Prop where
  add : ∀ φ ψ, TestOn U φ → TestOn U ψ → L (φ + ψ) = L φ + L ψ
  scale : ∀ (c : ℝ) φ, TestOn U φ → L (c • φ) = c * L φ
  bound : ∀ φ, TestOn U φ → (∀ x, |φ x| ≤ 1) → |L φ| ≤ C

variable {φ ψ : X → ℝ}

theorem nullTest : TestOn U (0 : X → ℝ) :=
  ⟨contDiff_const,by simp [HasCompactSupport],by simp⟩

theorem TestOn.add (h : TestOn U φ) (g : TestOn U ψ) : TestOn U (φ + ψ) :=
  ⟨h.diff.add g.diff,h.compact.add g.compact,
    (tsupport_add φ ψ).trans (union_subset h.inside g.inside)⟩

theorem TestOn.scale (h : TestOn U φ) (c : ℝ) : TestOn U (c • φ) :=
  ⟨h.diff.const_smul c,h.compact.smul_left (f:=fun _ => c),
    (tsupport_smul_subset_right (fun _ => c) φ).trans h.inside⟩

theorem Cost.nonnegative (a : Cost U L C) : 0 ≤ C :=
  (abs_nonneg _).trans (a.bound 0 nullTest (by simp))

theorem Cost.scaled (a : Cost U L C) (h : TestOn U φ) (B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ x, |φ x| ≤ B) : L φ ≤ C * B := by
  rcases hB.eq_or_lt with hB|hB
  · have he : φ = 0 := funext fun x =>
      abs_nonpos_iff.mp ((hf x).trans_eq hB.symm)
    have hh := a.scale 0 φ h
    simpa only [zero_smul,zero_mul,← hB,mul_zero,he] using hh.le
  have hh := a.bound _ (h.scale B⁻¹) (by
    intro x
    rw [Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hB),
      inv_mul_le_iff₀ hB,mul_one]
    exact hf x)
  rw [a.scale B⁻¹ φ h] at hh
  rw [mul_comm]
  exact (inv_mul_le_iff₀ hB).mp ((le_abs_self _).trans hh)

def diagonal (U : Set X) : Submodule ℝ (Pair X) where
  carrier := {p | TestOn U p.1 ∧ p.2 = -p.1}
  zero_mem' := ⟨nullTest,by simp⟩
  add_mem' := by
    rintro p q ⟨hp,ep⟩ ⟨hq,eq⟩
    exact ⟨hp.add hq,by simp [ep,eq,add_comm]⟩
  smul_mem' := by
    rintro c p ⟨hp,ep⟩
    exact ⟨hp.scale c,by ext x; simp [ep]⟩

/-- Extend directly on the diagonal of opposite tests. The bound on
the extension controls the *sum* of the two representing masses. -/
theorem Cost.extendPair (a : Cost U L C) :
    ∃ G : Pair X →ₗ[ℝ] ℝ, (∀ f : C_c(X,ℝ), TestOn U f → G (f,-f) = L f) ∧
      (∀ p : Pair X, G p ≤ C * height p) ∧ (∀ p : Pair X, 0 ≤ p → 0 ≤ G p) := by
  let F : (diagonal U) →ₗ[ℝ] ℝ :=
    { toFun := fun p => L p.val.1
      map_add' := fun p q => a.add _ _ p.property.1 q.property.1
      map_smul' := fun c p => a.scale c _ p.property.1 }
  have h (p : diagonal U) : F p ≤ C * height p.val := by
    apply a.scaled p.property.1 _ (nonneg _)
    intro x
    have hr := right p.val x
    rw [p.property.2,CompactlySupportedContinuousMap.neg_apply] at hr
    exact abs_le.mpr ⟨neg_le.mpr hr,left _ _⟩
  obtain ⟨G,hG,hG'⟩ := exists_extension_of_le_sublinear ⟨diagonal U,F⟩
    (fun p => C * height p) (fun c hc p => by rw [C10.SignedRiesz.scale _ _ hc]; ring)
    (fun p q => by
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (subadditive _ _) a.nonnegative) h
  refine ⟨G,fun f hf => hG ⟨(f,-f),hf,rfl⟩,hG',?_⟩
  intro p hp
  have h₀ : height (-p) ≤ 0 := heightLe _ le_rfl
    (fun x => neg_nonpos.mpr (hp.1 x)) (fun x => neg_nonpos.mpr (hp.2 x))
  have h₁ := (hG' (-p)).trans (mul_nonpos_of_nonneg_of_nonpos a.nonnegative h₀)
  simpa only [map_neg,neg_nonpos] using h₁

#print axioms nullTest
#print axioms TestOn.add
#print axioms TestOn.scale
#print axioms Cost.nonnegative
#print axioms Cost.scaled
#print axioms Cost.extendPair

end NonLocalLib.Application.BoundedTest
