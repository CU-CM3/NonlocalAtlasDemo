module

public import NonLocalLib.Application.G8MinimumDensity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The point constraints for the weighted objective (21)
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.G8.Balls.Variational
open MeasureTheory Set Metric Filter Topology Module
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} {z : E} {r : ℝ}
  {Ω U W : Set E} {u : E → ℝ} {G : E → E →L[ℝ] ℝ}

variable {γ ρ : E → ℝ} {a b s : ℝ}
    {ι : Type*} [Fintype ι] {p : ι → E}

/-- Choose a common radius s smaller than the pairwise separation of
the finitely many labels. Only the local formula (11) is needed. -/
structure LabelData (μ : Measure E) (Ω : Set E) (γ : E → ℝ)
    (p : ι → E) (a b s : ℝ) : Prop where
  interior : ∀ i, p i ∈ Ω
  separate : ∀ i j, i ≠ j → s < dist (p j) (p i)
  radius : 0 < s
  length : 0 < b
  exponent : 0 ≤ a
  critical : (finrank ℝ E : ℝ) < a+2
  formula : ∀ᵐ x ∂μ.restrict Ω, ∀ i, dist x (p i) ≤ s → γ x = 1 + (b / dist x (p i))^a

namespace Densities
variable (D : Densities μ Ω γ ρ) [Nontrivial E] [μ.IsAddHaarMeasure]

theorem sites (ho : IsOpen Ω) (h : LabelData μ Ω γ p a b s) :
    Nonempty (∀ i, D.scale.Site (p i)) := by
  have hs : 0 < 4*s := mul_pos (by norm_num) h.radius
  have hl : ∀ᵐ x ∂μ.restrict Ω, ∀ i, dist x (p i) ≤ 4*s/4 → (b/dist x (p i))^a ≤ γ x := by
    filter_upwards [h.formula] with x hx
    intro i hi
    rw [hx i (by linarith)]
    exact le_add_of_nonneg_left zero_le_one
  obtain ⟨R,hR,hz⟩ := interior_labels ho h.interior hs h.length h.exponent hl
  have hc := D.pos
  refine ⟨fun i => ⟨a,(b^a)⁻¹ / D.lo^2,R,h.critical,hR,
    div_pos (hz i).majorant (by positivity),(hz i).interior,?_⟩⟩
  intro r hr hr'
  have hsub := (hz i).subset hr'
  filter_upwards [(hz i).singular r hr hr',
    D.positive.filter_mono (ae_mono (Measure.restrict_mono hsub le_rfl))] with x hx hy
  apply hx.trans
  have hq : 0 < (b ^ a)⁻¹ := (hz i).majorant
  apply le_trans _ (mul_le_mul_of_nonneg_left hy
    (show 0 ≤ (b ^ a)⁻¹ / D.lo ^ 2 * r ^ a by positivity))
  apply le_of_eq
  field_simp

end Densities

end NonLocalLib.Application.G8.Balls.Variational
