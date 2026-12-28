module

public import NonLocalLib.Kernel.BoundedJumps
import Mathlib.Tactic.Ring

/-!
# Bilinear form of a weighted jump graph

Identify the graph domain via the actual energy integrand, then compute
the full bilinear form. Multiplying the weight by the directions does not
require integrability of the weight by itself.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.JumpSpace

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure X} {w : X → X → ℝ} {e : X × X → E}

def weightedPair (w : X → X → ℝ) (e : X × X → E) (u v : X → E) (p : X × X) : ℝ :=
  w p.1 p.2 * jump e u p * jump e v p

theorem energy_iff (hw : Measurable (Function.uncurry w))
    (hp : ∀ x y, 0 ≤ w x y) (he : StronglyMeasurable e) (u : Lp E 2 μ) :
    Integrable (fun p => w p.1 p.2 * jump e u p ^ 2) (μ.prod μ) ↔
      ∃! q : Lp ℝ 2 (μ.prod μ), WithLp.toLp 2 (u,q) ∈ graph μ (coefficient w e) := by
  have hcoeff : StronglyMeasurable (coefficient w e) :=
    hw.sqrt.stronglyMeasurable.smul he
  rw [← field_iff, memLp_two_iff_integrable_sq
    (measurable_jump hcoeff (Lp.stronglyMeasurable u)).aestronglyMeasurable]
  simp_rw [square_jump hp]

theorem graph_inner_integrand (hp : ∀ x y, 0 ≤ w x y)
    (z v : graph μ (coefficient w e)) :
    (fun p => ⟪z.val.snd p, v.val.snd p⟫) =ᵐ[μ.prod μ]
      weightedPair w e z.val.fst v.val.fst := by
  have hz : ∀ᵐ p ∂μ.prod μ, z.val.snd p = jump (coefficient w e) z.val.fst p := z.property
  have hv : ∀ᵐ p ∂μ.prod μ, v.val.snd p = jump (coefficient w e) v.val.fst p := v.property
  filter_upwards [hz,hv] with p h₁ h₂
  rw [h₁,h₂,weightedPair,Real.inner_apply,jump,jump,jump,jump,coefficient,
    real_inner_smul_right,real_inner_smul_right]
  conv_rhs => lhs; lhs; rw [← Real.sq_sqrt (hp p.1 p.2)]
  ring

theorem graph_inner [SFinite μ] (hp : ∀ x y, 0 ≤ w x y)
    (z v : graph μ (coefficient w e)) :
    ⟪z,v⟫ = ⟪z.val.fst,v.val.fst⟫ +
      ∫ x, ∫ y, weightedPair w e z.val.fst v.val.fst (x,y) ∂μ ∂μ := by
  have he := graph_inner_integrand hp z v
  have hi := (L2.integrable_inner (𝕜:=ℝ) z.val.snd v.val.snd).congr he
  change ⟪z.val,v.val⟫ = _
  rw [WithLp.prod_inner_apply]
  change ⟪z.val.fst,v.val.fst⟫ + ⟪z.val.snd,v.val.snd⟫ = _
  rw [L2.inner_def z.val.snd,integral_congr_ae he,integral_prod _ hi]

#print axioms graph_inner
#print axioms energy_iff

end NonLocalLib.Kernel.JumpSpace
