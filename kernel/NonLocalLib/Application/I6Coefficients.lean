module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Tactic.Positivity

/-!
# Bounded coefficient fields acting on the cylinder

The reference measure can include the weight and the domain restriction.
Pointwise ellipticity and symmetry are transferred to the weighted L²
space, including measurable matrix fields and nonnegative potentials.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6

open MeasureTheory Filter
open scoped RealInnerProductSpace

variable {Z G : Type*} [MeasurableSpace Z] [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {ρ : Measure Z} {k : ℝ}

structure Field (ρ : Measure Z) (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (k : ℝ) where
  op : Z → G →L[ℝ] G
  measurable : AEStronglyMeasurable op ρ
  bound : ℝ
  limited : ∀ᵐ x ∂ρ, ‖op x‖ ≤ bound
  symm : ∀ᵐ x ∂ρ, (op x).IsSymmetric
  lower : ∀ᵐ x ∂ρ, ∀ v : G, k * ‖v‖ ^ 2 ≤ ⟪op x v, v⟫

namespace Field

variable (F : Field ρ G k)

local notation "V" => Lp G 2 ρ

theorem controlled (u : V) : ∀ᵐ x ∂ρ, ‖F.op x (u x)‖ ≤ F.bound * ‖u x‖ := by
  filter_upwards [F.limited] with x hx
  exact ((F.op x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hx (norm_nonneg _))

theorem product (u : V) : MemLp (fun x => F.op x (u x)) 2 ρ :=
  ((Lp.memLp u).norm.const_mul F.bound).mono'
    ((ContinuousLinearMap.id ℝ (G →L[ℝ] G)).aestronglyMeasurable_comp₂
      F.measurable (Lp.aestronglyMeasurable u)) (F.controlled u)

def linear : V →ₗ[ℝ] V where
  toFun u := (F.product u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(F.product (u + v)).coeFn_toLp, Lp.coeFn_add u v,
      Lp.coeFn_add ((F.product u).toLp _) ((F.product v).toLp _),
      (F.product u).coeFn_toLp, (F.product v).coeFn_toLp] with x ha hb hc hd he
    simp only [Pi.add_apply] at ha hb hc hd he
    rw [ha, hb, hc, hd, he, map_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(F.product (c • u)).coeFn_toLp, Lp.coeFn_smul c u,
      Lp.coeFn_smul c ((F.product u).toLp _), (F.product u).coeFn_toLp] with x ha hb hc hd
    simp only [Pi.smul_apply] at ha hb hc hd
    change ((F.product (c • u)).toLp _) x = (c • (F.product u).toLp _) x
    rw [ha, hb, hc, hd, map_smul]

def act : V →L[ℝ] V :=
  F.linear.mkContinuous F.bound fun u => by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [(F.product u).coeFn_toLp, F.controlled u] with x hx h
    change ‖((F.product u).toLp _) x‖ ≤ _
    rwa [hx]

theorem ae_act (u : V) : ⇑(F.act u) =ᵐ[ρ] fun x => F.op x (u x) :=
  (F.product u).coeFn_toLp

theorem integral_form (u v : V) :
    ⟪F.act u, v⟫ = ∫ x, ⟪F.op x (u x), v x⟫ ∂ρ := by
  rw [L2.inner_def]
  exact integral_congr_ae ((F.ae_act u).mono fun x h => congrArg (fun a => ⟪a, v x⟫) h)

theorem swap (u v : V) : ⟪F.act u, v⟫ = ⟪F.act v, u⟫ := by
  rw [integral_form, integral_form]
  apply integral_congr_ae
  filter_upwards [F.symm] with x h
  rw [real_inner_comm (u x) (F.op x (v x))]
  exact h (u x) (v x)

theorem elliptic (u : V) : k * ‖u‖ ^ 2 ≤ ⟪F.act u, u⟫ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul, L2.inner_def]
  apply integral_mono_ae ((L2.integrable_inner (𝕜 := ℝ) u u).const_mul _)
    (L2.integrable_inner _ _)
  filter_upwards [F.lower, F.ae_act u] with x h hx
  rw [real_inner_self_eq_norm_sq, hx]
  exact h _

end Field

end NonLocalLib.Application.I6
