module

public import NonLocalLib.Application.I6Cylinder
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-!
# Truncation by zero extension

Represent the top Dirichlet condition by extending the function and its
weak gradient by zero beyond the truncated cylinder. Closedness is proved
in the full weighted graph norm. The weak integral is restricted to the
truncated region before defining the state and adjoint equations.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6

open NonLocalLib.Kernel.Variational NonLocalLib.Kernel.Optimality
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {Z X E G : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Measure Z} {ν : Measure X} {s : ℝ}

def supported (ρ : Measure Z) (G : Type*) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    (T : Set Z) : Submodule ℝ (Lp G 2 ρ) where
  carrier := {v | ∀ᵐ x ∂ρ, x ∉ T → v x = 0}
  zero_mem' := by
    filter_upwards [Lp.coeFn_zero G 2 ρ] with x hx
    exact fun _ => hx
  add_mem' := by
    intro u v hu hv
    change ∀ᵐ x ∂ρ, x ∉ T → u x = 0 at hu
    change ∀ᵐ x ∂ρ, x ∉ T → v x = 0 at hv
    change ∀ᵐ x ∂ρ, x ∉ T → (u + v) x = 0
    filter_upwards [Lp.coeFn_add u v, hu, hv] with x hx h₁ h₂
    intro h
    simp only [hx, Pi.add_apply, h₁ h, h₂ h, add_zero]
  smul_mem' := by
    intro a u hu
    change ∀ᵐ x ∂ρ, x ∉ T → u x = 0 at hu
    change ∀ᵐ x ∂ρ, x ∉ T → (a • u) x = 0
    filter_upwards [Lp.coeFn_smul a u, hu] with x hx h₁
    intro h
    simp only [hx, Pi.smul_apply, h₁ h, smul_zero]

theorem supported_closed (ρ : Measure Z) (G : Type*) [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] (T : Set Z) : IsClosed (supported ρ G T : Set (Lp G 2 ρ)) := by
  apply isSeqClosed_iff_isClosed.mp
  intro u z hu lim
  obtain ⟨ψ, _, conv⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
  have all : ∀ᵐ x ∂ρ, ∀ n, x ∉ T → u n x = 0 := ae_all_iff.mpr hu
  filter_upwards [conv, all] with x hx h
  intro hT
  exact tendsto_nhds_unique hx
    (tendsto_const_nhds.congr (fun n => (h (ψ n) hT).symm))

namespace Cylinder

variable (D : Cylinder ρ ν E G) (T : Set Z)

def slab : Submodule ℝ E :=
  (supported ρ ℝ T).comap D.value.toLinearMap ⊓ (supported ρ G T).comap D.grad.toLinearMap

theorem slab_closed : IsClosed (D.slab T : Set E) :=
  ((supported_closed ρ ℝ T).preimage D.value.continuous).inter
    ((supported_closed ρ G T).preimage D.grad.continuous)

theorem restrict_form (s : ℝ) (u : D.slab T) (v : E) :
    D.bilinear T s u v = D.form s u v := by
  rw [form_apply, Field.integral_form, Field.integral_form, bilinear]
  have hv : ∀ᵐ x ∂ρ, x ∉ T → D.value u x = 0 := u.property.1
  have hg : ∀ᵐ x ∂ρ, x ∉ T → D.grad u x = 0 := u.property.2
  congr 2
  · apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hg] with x hx
    intro h
    simp [hx h]
  · apply setIntegral_eq_integral_of_ae_compl_eq_zero
    filter_upwards [hv] with x hx
    intro h
    simp [hx h]

variable [CompleteSpace E]

-- claim: I6-t4-5@1
/-- Theorem 4.5, pp. 10–11. Take T to be the cylinder below height Y.
In the zero-extension convention for the top boundary, prove closedness,
restrict the weighted integrals, solve (4.3) and (4.6) and obtain the
unique optimal pair and both directions of (4.7). The ambient graph
norm, Poincaré estimate and trace are those in Section 2.3. -/
theorem truncated_system (hs : s ∈ Ioo (0 : ℝ) 1)
    {lo hi : Lp ℝ 2 ν} (hab : ∀ᵐ x ∂ν, lo x ≤ hi x) (t : Lp ℝ 2 ν)
    {μ : ℝ} (pos : 0 < μ) :
    System (fun q (u : D.slab T) => ∀ v : D.slab T,
      D.bilinear T s u v = ⟪q, D.trace v⟫)
      (D.trace.comp (D.slab T).subtypeL) (boxOf ν lo hi) t μ := by
  let : CompleteSpace (D.slab T) := (D.slab_closed T).completeSpace_coe
  simp_rw [D.restrict_form T]
  exact weak_system _ (coerciveOn _ (D.coercive hs) (D.slab T))
    (fun u v => D.symmetric s u v) (D.trace.comp (D.slab T).subtypeL)
    (boxOf_nonempty hab) (boxOf_closed ν lo hi) (boxOf_convex ν lo hi) t pos

#print axioms truncated_system

end Cylinder

end NonLocalLib.Application.I6
