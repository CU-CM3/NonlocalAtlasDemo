module

public import NonLocalLib.Application.E7FifthReverse43
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Bounds on intermediate time slices

Caffarelli and Vázquez, arXiv:1001.0410v2 (2010), pp. 9–12.
Restriction to a shorter interval preserves the time paths,
integrable derivatives and the spatial testing identities.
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

variable {V : ℝ → E → ℝ} {G₀ : ℝ → E → E} {W₀ : ℝ → Waves E}

variable {m d B₀ : ℕ → ℝ} {Q : ℕ → E → ℝ} {F V₀ : ℕ → ℝ → E → ℝ}
    {G₁ : ℕ → ℝ → E → E} {W₁ : ℕ → ℝ → Waves E}

theorem Strip.shorten (hu : Strip s δ μ T B U V G₀ W₀) (ht : t ∈ Ioc (0:ℝ) T) :
    Strip s δ μ t B U V G₀ W₀ := by
  have h₁ : Icc (0:ℝ) t ⊆ Icc 0 T := Icc_subset_Icc le_rfl ht.2
  have h₂ : clock t ≤ clock T := Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2) le_rfl
  refine ⟨⟨ht.1,hu.path.meas,(fun r hr => hu.path.range r (h₁ hr)),
    (fun r hr => hu.path.int r (h₁ hr)),?_,?_⟩,hu.gradient,ae_mono h₂ hu.smooth⟩
  · exact hu.path.derivative.mono_measure (Measure.prod_mono h₂ le_rfl)
  filter_upwards [hu.path.path] with x hx
  refine ⟨hx.1.mono ?_,ae_mono h₂ hx.2⟩
  rw [uIcc_of_le ht.1.le,uIcc_of_le hu.path.length.le]
  exact h₁

theorem Strip.square_bound (hu : Strip s δ μ T B U V G₀ W₀) (hs : Orders E s)
    (hd : 0 < δ) (hm : 0 < μ) (ht : t ∈ Ioc (0:ℝ) T)
    (hL : 0 ≤ L) (h₀ : ∀ᵐ x, U 0 x ≤ L) :
    Integrable (fun x => U t x^2) ∧ (∫ x, U t x^2) ≤ L*(∫ x, U 0 x) := by
  have h := hu.shorten ht
  have hi := h.path.int t ⟨ht.1.le,le_rfl⟩
  have he : ∀ᵐ x, U t x^2 ≤ L*U t x := by
    filter_upwards [h.maximum hs hd hm hL h₀] with x hx
    rw [sq]
    exact mul_le_mul_of_nonneg_right hx (h.path.range t ⟨ht.1.le,le_rfl⟩ x).1
  have hj : Integrable (fun x => U t x^2) := (hi.const_mul L).mono_nonneg
    (hi.aestronglyMeasurable.pow 2) (Eventually.of_forall fun _ => sq_nonneg _) he
  refine ⟨hj,(integral_mono_ae hj (hi.const_mul _) he).trans_eq ?_⟩
  rw [integral_const_mul,h.mass]

#print axioms Strip.square_bound

end Entropy

end NonLocalLib.Application.E7Fifth
