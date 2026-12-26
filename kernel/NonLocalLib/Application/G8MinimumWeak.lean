module

public import NonLocalLib.Application.G8MinimumFirstVariation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak formulation of the singular Euler–Lagrange equation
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
local notation "m" => μ.restrict Ω
local notation "𝓥" => Lp ℝ 2 m
local notation "𝓓" => Lp (E →L[ℝ] ℝ) 2 m
local notation "𝓕" => Lp E 2 m



def variation (μ : Measure E) (Ω : Set E) (γ ρ : E → ℝ) (u v : 𝓥 × 𝓓) :=
  ∫ t in Ω, γ t * ρ t ^ 2 * (u.2 t) ((InnerProductSpace.toDual ℝ E).symm (v.2 t)) ∂μ

omit [BorelSpace E] in
theorem Densities.pair (D : Densities μ Ω γ ρ) (x y : D.scale.graph) :
    variation μ Ω γ ρ (D.unpack x) (D.unpack y) = inner ℝ x.val.2 y.val.2 := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [D.identity,D.scale.coe x.val.2,D.scale.coe y.val.2,D.scale.bound]
    with t ht hx hy hb
  change γ t * ρ t ^ 2 * (D.scale.gradient x.val.2 t)
    ((InnerProductSpace.toDual ℝ E).symm (D.scale.gradient y.val.2 t)) = _
  rw [hx,hy,map_smul,LinearIsometryEquiv.symm_apply_apply]
  change γ t * ρ t ^ 2 * ((D.scale.w t)⁻¹ * inner ℝ (x.val.2 t)
    ((D.scale.w t)⁻¹ • y.val.2 t)) = _
  rw [real_inner_smul_right,mul_comm (γ t),← ht]
  unfold Scale.γ
  have hp := D.scale.pos.trans_le hb
  field_simp

variable [Nontrivial E] [μ.IsAddHaarMeasure] [Nonempty ι]

-- claim: G8-t2-10@2
/-- Equation (38) on a connected domain, with every zero-label test
in the weighted space as in Theorem 2.4. This proves neither the
interior Schauder regularity nor the pointwise estimate (40). -/
theorem weak_solution (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hc : IsPreconnected Ω) (hd : Charts Ω)
    (D : Densities μ Ω γ ρ) (h : LabelData μ Ω γ p a b s) (g : ι → ℝ) :
    ∃! x : 𝓥 × 𝓓, (admissible μ Ω γ x ∧ ∀ i, trace μ x.1 (p i) = g i) ∧
      ∀ y : 𝓥 × 𝓓, admissible μ Ω γ y → (∀ i, trace μ y.1 (p i) = 0) →
        variation μ Ω γ ρ x y = 0 := by
  obtain ⟨Z⟩ := D.sites ho h
  have d : Region Ω := ⟨ho,hb,hc,hd.inward ho⟩
  obtain ⟨x,⟨hx,hm⟩,hu⟩ := D.scale.attained d Z (D.collars h) g
  refine ⟨D.unpack x,⟨⟨D.finite x,hx⟩,?_⟩,?_⟩
  · intro y hy hgy
    obtain ⟨z,rfl⟩ := D.covers hy
    rw [D.pair]
    exact (D.scale.first_variation Z g x hx).mp hm z hgy
  rintro y ⟨⟨hy,hgy⟩,hw⟩
  obtain ⟨z,rfl⟩ := D.covers hy
  apply congrArg D.unpack
  apply hu
  refine ⟨hgy,(D.scale.first_variation Z g z hgy).mpr ?_⟩
  intro w hw'
  rw [← D.pair]
  exact hw _ (D.finite w) hw'

#print axioms weak_solution

end NonLocalLib.Application.G8.Balls.Variational
