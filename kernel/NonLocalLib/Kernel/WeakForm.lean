module

public import NonLocalLib.Kernel.Lifting
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Weak equations with a measured exterior constraint

A bounded map J represents fields in L². A second map D represents a
gradient in a vector-valued L² space. The integration region of the load,
the region carrying the exterior values, and the ambient gradient measure
are kept distinct. Coefficients are essentially bounded operator fields.
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace NonLocalLib.Kernel.WeakForm

variable {X E U : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- A contraction to the restricted measure, without point evaluations of
equivalence classes at prescribed locations. -/
def restrictL (μ : Measure X) (s : Set X) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 (μ.restrict s) := by
  let F := fun u : Lp ℝ 2 μ =>
    (MemLp.mono_measure (Measure.restrict_le_self (s := s)) (Lp.memLp u)).toLp u
  have hcoe : ∀ u, F u =ᵐ[μ.restrict s] (u : X → ℝ) := fun _ => MemLp.coeFn_toLp _
  let L : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 (μ.restrict s) := {
    toFun := F
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [hcoe (u + v), (Lp.coeFn_add u v).restrict, Lp.coeFn_add (F u) (F v),
        hcoe u, hcoe v] with x h₁ h₂ h₃ h₄ h₅
      exact h₁.trans (h₂.trans (by simpa only [Pi.add_apply, h₄, h₅] using h₃.symm))
    map_smul' := by
      intro c u
      change F (c • u) = c • F u
      apply Lp.ext
      filter_upwards [hcoe (c • u), (Lp.coeFn_smul c u).restrict, Lp.coeFn_smul c (F u),
        hcoe u] with x h₁ h₂ h₃ h₄
      exact h₁.trans (h₂.trans (by simpa only [Pi.smul_apply, h₄] using h₃.symm)) }
  refine L.mkContinuous 1 (fun u => ?_)
  change ‖F u‖ ≤ 1 * ‖u‖
  rw [one_mul, Lp.norm_def u]
  unfold F
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top
    (eLpNorm_mono_measure u Measure.restrict_le_self)

theorem restrictL_coe (s : Set X) (u : Lp ℝ 2 μ) :
    restrictL μ s u =ᵐ[μ.restrict s] (u : X → ℝ) :=
  MemLp.coeFn_toLp (MemLp.mono_measure Measure.restrict_le_self (Lp.memLp u))

theorem restrictL_eq_iff (s : Set X) (u v : Lp ℝ 2 μ) :
    restrictL μ s u = restrictL μ s v ↔ (u : X → ℝ) =ᵐ[μ.restrict s] (v : X → ℝ) := by
  rw [Lp.ext_iff]
  exact ⟨fun h => (restrictL_coe s u).symm.trans (h.trans (restrictL_coe s v)),
    fun h => (restrictL_coe s u).trans (h.trans (restrictL_coe s v).symm)⟩

theorem restrictL_zero_iff (s : Set X) (u : Lp ℝ 2 μ) :
    restrictL μ s u = 0 ↔ (u : X → ℝ) =ᵐ[μ.restrict s] 0 := by
  rw [Lp.ext_iff]
  have hz := Lp.coeFn_zero ℝ 2 (μ.restrict s)
  exact ⟨fun h => (restrictL_coe s u).symm.trans (h.trans hz),
    fun h => (restrictL_coe s u).trans (h.trans hz.symm)⟩

/-- Pointwise multiplication by an essentially bounded operator field. -/
def multiply (A : Lp (E →L[ℝ] E) ∞ μ) : Lp E 2 μ →L[ℝ] Lp E 2 μ :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).holderL μ ∞ 2 2 A

theorem multiply_coe (A : Lp (E →L[ℝ] E) ∞ μ) (u : Lp E 2 μ) :
    multiply A u =ᵐ[μ] (fun x => A x (u x)) :=
  (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).coeFn_holder (r := 2) A u

theorem multiply_inner (A : Lp (E →L[ℝ] E) ∞ μ) (u v : Lp E 2 μ) :
    ⟪multiply A u, v⟫ = ∫ x, ⟪A x (u x), v x⟫ ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [multiply_coe A u] with x hx
  rw [hx]

/-- Uniform ellipticity passes from almost every matrix to the induced
operator on the full L² space. Matrix symmetry is not needed. -/
theorem multiply_lower {A : Lp (E →L[ℝ] E) ∞ μ} {a : ℝ}
    (hA : ∀ᵐ x ∂μ, ∀ z, a * ‖z‖ ^ 2 ≤ ⟪A x z, z⟫) (u : Lp E 2 μ) :
    a * ‖u‖ ^ 2 ≤ ⟪multiply A u, u⟫ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def, ← integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner u u).const_mul a)
    (L2.integrable_inner (multiply A u) u)
  filter_upwards [hA, multiply_coe A u] with x ha hx
  rw [real_inner_self_eq_norm_sq, hx]
  exact ha (u x)

/-- Pull back an elliptic operator along a gradient with a Poincaré estimate
on the closed space W. A lift φ prescribes the affine class φ + W. -/
theorem affine_unique (W : Submodule ℝ U) [CompleteSpace W]
    (D : U →L[ℝ] E) (A : E →L[ℝ] E) (ℓ : StrongDual ℝ U) (φ : U)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hell : ∀ z, a * ‖z‖ ^ 2 ≤ ⟪A z, z⟫)
    (hgrad : ∀ v ∈ W, c * ‖v‖ ^ 2 ≤ ‖D v‖ ^ 2) :
    ∃! u, u - φ ∈ W ∧ ∀ v ∈ W, ⟪A (D u), D v⟫ = ℓ v := by
  let J := W.subtypeL
  let T := (Variational.pivotLoad (D.comp J)).comp (A.comp D)
  let B := T.comp J
  have hB : IsCoercive B := by
    refine ⟨a * c, mul_pos ha hc, fun v => ?_⟩
    rw [mul_assoc, ← sq, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hgrad v v.property) ha.le).trans (hell _)
  have sol := Lifting.exterior_unique B J.toLinearMap.toAddMonoidHom
    T.toLinearMap.toAddMonoidHom (Lifting.bijective B hB) (fun _ => rfl) (ℓ.comp J) φ
  refine (existsUnique_congr (fun u => ?_)).mp sol
  constructor
  · rintro ⟨⟨v, hv⟩, h⟩
    refine ⟨hv ▸ v.property, fun x hx => ?_⟩
    exact DFunLike.congr_fun h (⟨x, hx⟩ : W)
  · rintro ⟨hu, h⟩
    exact ⟨⟨⟨u - φ, hu⟩, rfl⟩, ContinuousLinearMap.ext fun v => h v v.property⟩

/-- Weak Dirichlet problem with a volume constraint. Only the load uses
the restriction to Ω. The left hand side acts on all of the ambient space. -/
theorem exterior_solution [CompleteSpace U] (Ω Γ : Set X) (J : U →L[ℝ] Lp ℝ 2 μ)
    (D : U →L[ℝ] Lp E 2 μ) (A : Lp (E →L[ℝ] E) ∞ μ) (g : Lp ℝ 2 (μ.restrict Ω))
    (φ : U) {a c : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hell : ∀ᵐ x ∂μ, ∀ z, a * ‖z‖ ^ 2 ≤ ⟪A x z, z⟫)
    (hgrad : ∀ v, (J v : X → ℝ) =ᵐ[μ.restrict Γ] 0 → c * ‖v‖ ^ 2 ≤ ‖D v‖ ^ 2) :
    ∃! u, (J u : X → ℝ) =ᵐ[μ.restrict Γ] (J φ : X → ℝ) ∧
      ∀ v, (J v : X → ℝ) =ᵐ[μ.restrict Γ] 0 →
        (∫ x, ⟪A x (D u x), D v x⟫ ∂μ) = ∫ x in Ω, g x * J v x ∂μ := by
  let R := (restrictL μ Γ).comp J
  let W := R.toLinearMap.ker
  let _ : CompleteSpace W := IsClosed.completeSpace_coe (hs := R.isClosed_ker)
  let ℓ := Variational.pivotLoad ((restrictL μ Ω).comp J) g
  have load (v : U) : ℓ v = ∫ x in Ω, g x * J v x ∂μ := by
    change ⟪g, restrictL μ Ω (J v)⟫ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [restrictL_coe Ω (J v)] with x hx
    rw [hx]
    exact mul_comm _ _
  have hmem (v : U) : v ∈ W ↔ (J v : X → ℝ) =ᵐ[μ.restrict Γ] 0 :=
    restrictL_zero_iff Γ (J v)
  have sol := affine_unique W D (multiply A) ℓ φ ha hc (multiply_lower hell)
    (fun v hv => hgrad v ((hmem v).mp hv))
  refine (existsUnique_congr (fun u => ?_)).mp sol
  have hu : u - φ ∈ W ↔ (J u : X → ℝ) =ᵐ[μ.restrict Γ] (J φ : X → ℝ) := by
    change R (u - φ) = 0 ↔ _
    rw [map_sub, sub_eq_zero]
    exact restrictL_eq_iff Γ (J u) (J φ)
  simp only [hu, hmem, multiply_inner, load]

end NonLocalLib.Kernel.WeakForm
