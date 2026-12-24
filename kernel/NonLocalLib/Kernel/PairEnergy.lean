module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Energies of exchangeable interaction rows

Only equal diagonal and mixed second moments are needed for the finite
identity. The mixed moments are nonnegative when the two neighbors have
a common conditional law and are independent given the central particle.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.PairEnergy
open MeasureTheory Finset
open scoped RealInnerProductSpace

variable {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem integrable_inner {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun ω => ⟪f ω, g ω⟫) μ := by
  apply (hf.norm.integrable_mul hg.norm).mono'
    (hf.aestronglyMeasurable.inner hg.aestronglyMeasurable)
  exact Filter.Eventually.of_forall fun ω => norm_inner_le_norm _ _

/-- The second moment of a weighted row, after integrating each ordered
pair. The summands need not be independent or centered. -/
theorem expand (s : Finset ι) (u : ι → Ω → E)
    (hu : ∀ i ∈ s, MemLp (u i) 2 μ) (a : ℝ) :
    (∫ ω, ‖a • ∑ i ∈ s, u i ω‖^2 ∂μ) =
      a^2 * ∑ i ∈ s, ∑ j ∈ s, ∫ ω, ⟪u i ω, u j ω⟫ ∂μ := by
  have hp (i) (hi : i ∈ s) (j) (hj : j ∈ s) := integrable_inner (hu i hi) (hu j hj)
  have hpoint (ω : Ω) : ‖a • ∑ i ∈ s, u i ω‖^2 =
      a^2 * ∑ i ∈ s, ∑ j ∈ s, ⟪u i ω, u j ω⟫ := by
    rw [← real_inner_self_eq_norm_sq, real_inner_smul_left, real_inner_smul_right, sum_inner]
    simp only [inner_sum]
    ring
  simp_rw [hpoint]
  rw [integral_const_mul, integral_finsetSum s
    (fun i hi => integrable_finsetSum s (hp i hi))]
  congr 1
  exact sum_congr rfl fun i hi => integral_finsetSum s (hp i hi)

theorem equal_moments {s : Finset ι} {u : ι → Ω → E} {D B : ℝ}
    (hu : ∀ i ∈ s, MemLp (u i) 2 μ)
    (hd : ∀ i ∈ s, (∫ ω, ‖u i ω‖^2 ∂μ) = D)
    (hb : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (∫ ω, ⟪u i ω, u j ω⟫ ∂μ) = B) (a : ℝ) :
    (∫ ω, ‖a • ∑ i ∈ s, u i ω‖^2 ∂μ) =
      a^2 * (s.card:ℝ) * (D + ((s.card:ℝ)-1) * B) := by
  classical
  have hrow (i) (hi : i ∈ s) : (∑ j ∈ s, ∫ ω, ⟪u i ω, u j ω⟫ ∂μ) =
      D + ((s.card:ℝ)-1) * B := by
    rw [← sum_erase_add s _ hi]
    have he : (∑ j ∈ s.erase i, ∫ ω, ⟪u i ω, u j ω⟫ ∂μ) = ∑ _j ∈ s.erase i, B := by
      exact sum_congr rfl fun j hj => hb i hi j (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
    rw [he, sum_const, nsmul_eq_mul, card_erase_of_mem hi,
      Nat.cast_sub (show 1 ≤ s.card from card_pos.mpr ⟨i, hi⟩), Nat.cast_one]
    simp only [real_inner_self_eq_norm_sq, hd i hi, add_comm]
  rw [expand s u hu a, sum_congr rfl hrow, sum_const, nsmul_eq_mul, mul_assoc]

variable {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
  {ν : Measure A} {ρ : Measure B} [SFinite ν] [SFinite ρ] [CompleteSpace E]

/-- Conditioning on the shared variable turns the mixed moment into
a squared norm. We need a product law only for these three coordinates. -/
theorem shared_center (f : A → B → E)
    (hf : Integrable (fun p : A × B => f p.1 p.2) (ν.prod ρ))
    (hi : Integrable (fun p : A × B × B => ⟪f p.1 p.2.1, f p.1 p.2.2⟫)
      (ν.prod (ρ.prod ρ))) :
    (∫ p : A × B × B, ⟪f p.1 p.2.1, f p.1 p.2.2⟫ ∂ν.prod (ρ.prod ρ)) =
      ∫ x, ‖∫ y, f x y ∂ρ‖^2 ∂ν := by
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hf.prod_right_ae, hi.prod_right_ae] with x hx hi'
  rw [integral_prod _ hi']
  have hh : Integrable (f x) ρ := hx
  change (∫ y, ∫ z, ⟪f x y, f x z⟫ ∂ρ ∂ρ) = _
  have hs (y : B) : ⟪f x y, ∫ z, f x z ∂ρ⟫ = ⟪∫ z, f x z ∂ρ, f x y⟫ := real_inner_comm _ _
  simp_rw [integral_inner hh, hs]
  rw [integral_inner hh, real_inner_self_eq_norm_sq]

end NonLocalLib.Kernel.PairEnergy
