module

public import NonLocalLib.Application.N2ElasticGalerkin
public import NonLocalLib.Application.N2ElasticIntegral
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ : ℝ} {u v : E → ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

namespace Elastic

local notation "I" => Fin (finrank ℝ E)

variable {r : ℝ}

local notation "d" => (finrank ℝ E : ℝ)

/-- Measurable material functions bounded on the body, with a common
strictly positive lower bound. No coefficient derivatives are needed. -/
structure Coeff (Ω : Set E) (K α : E → ℝ) : Prop where
  bulk : Measurable K
  shear : Measurable α
  bulk_bound : ∃ C : ℝ, ∀ x ∈ Ω, |K x| ≤ C
  shear_bound : ∃ C : ℝ, ∀ x ∈ Ω, |α x| ≤ C
  positive : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ Ω, c ≤ K x ∧ c ≤ α x

def dilatation (Ω : Set E) (K α : E → ℝ) :=
  material Ω (fun x => K x - α x / d)

variable {K α : E → ℝ}

omit [Nontrivial E] in
section

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem Coeff.bulk_shift_bound (h : Coeff Ω K α) :
    ∃ C : ℝ, ∀ x ∈ Ω, |K x - α x / d| ≤ C := by
  obtain ⟨C,b⟩ := h.bulk_bound
  obtain ⟨L,a⟩ := h.shear_bound
  refine ⟨C+L/d, fun x hx => (abs_sub ..).trans ?_⟩
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ d)]
  exact add_le_add (b x hx) (div_le_div_of_nonneg_right (a x hx) (by positivity))

theorem material_lower (s : MeasurableSet Ω) (m : Measurable α)
    (b : ∃ C : ℝ, ∀ x ∈ Ω, |α x| ≤ C) {c : ℝ} (hc : ∀ x ∈ Ω, c ≤ α x)
    (u : X) : 0 ≤ ⟪u,(material Ω α - c • mask s : X →L[ℝ] X) u⟫ := by
  change 0 ≤ ⟪u,material Ω α u - c • mask s u⟫
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [Lp.coeFn_sub (material Ω α u) (c • mask s u),
    Lp.coeFn_smul c (mask s u), material_ae s m b u,mask_ae s u] with x sub sm ma mu
  simp only [Pi.zero_apply]
  rw [sub,Pi.sub_apply,sm,Pi.smul_apply,ma,mu,Real.inner_apply,smul_eq_mul]
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx,indicator_of_mem hx]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hc x hx)) (sq_nonneg (u x))]
  · simp [hx]

theorem mask_inner (s : MeasurableSet Ω) (u : X) :
    ⟪u,mask s u⟫ = ‖mask s u‖ ^ 2 := by
  rw [L2.inner_def,lp_sq]
  apply integral_congr_ae
  filter_upwards [mask_ae s u] with x e
  by_cases hx : x ∈ Ω <;> simp [e,hx,sq]

end

theorem bulk_lower (s : MeasurableSet Ω) (h : Coeff Ω K α)
    {c : ℝ} (hc : ∀ x ∈ Ω, c ≤ K x) (cp : 0 < c) (u : X) :
    0 ≤ ⟪u,dilatation Ω K α u⟫ + ⟪u,(material Ω α - c • mask s : X →L[ℝ] X) u⟫ / d := by
  have dp : 1 ≤ d := by exact_mod_cast (finrank_pos (R:=ℝ) (M:=E))
  have pos : 0 < d := zero_lt_one.trans_le dp
  let D := dilatation Ω K α
  let T := material Ω α - c • mask s
  have eq : 0 ≤ ⟪u,D u + d⁻¹ • T u⟫ := by
    rw [L2.inner_def]
    apply integral_nonneg_of_ae
    have e := material_ae s (h.bulk.sub (h.shear.div_const d)) h.bulk_shift_bound u
    filter_upwards [Lp.coeFn_add (D u) (d⁻¹ • T u), Lp.coeFn_smul d⁻¹ (T u),
      Lp.coeFn_sub (material Ω α u) (c • mask s u), Lp.coeFn_smul c (mask s u),
      e, material_ae s h.shear h.shear_bound u, mask_ae s u] with x a b sub sm hx ma mu
    change D u x = _ at hx
    change T u x = _ at sub
    simp only [Pi.zero_apply]
    rw [a,Pi.add_apply,b,Pi.smul_apply,sub,Pi.sub_apply,sm,Pi.smul_apply,
      hx,ma,mu,Real.inner_apply,smul_eq_mul,smul_eq_mul]
    by_cases tx : x ∈ Ω
    · rw [indicator_of_mem tx,indicator_of_mem tx,indicator_of_mem tx]
      have b₀ := (div_le_self cp.le dp).trans (hc x tx)
      rw [Pi.sub_apply, ← div_eq_inv_mul]
      field_simp
      have p₀ := (div_le_iff₀ pos).mp b₀
      nlinarith only [mul_nonneg (sub_nonneg.mpr p₀) (sq_nonneg (u x))]
    · simp [tx]
  rw [inner_add_right,real_inner_smul_right,← div_eq_inv_mul] at eq
  exact eq

/-- Positivity of the variance in a bounded positive quadratic form.
This is also valid for the vanishing shear remainder T = 0. -/
theorem law_variance (p : Profile E k) (T : X →L[ℝ] X) (pos : ∀ u, 0 ≤ ⟪u,T u⟫)
    {g : E → Lp ℝ 2 (volume : Measure E)} (h : MemLp g 2 (momentLaw E k)) :
    let y := ∫ z, g z ∂momentLaw E k
    ⟪y,T y⟫ / d ≤ ∫ z, ⟪g z,T (g z)⟫ ∂momentLaw E k := by
  let : IsFiniteMeasure (momentLaw E k) := moment_finite p
  intro y
  have dp : 0 < d := Nat.cast_pos.mpr (finrank_pos (R:=ℝ))
  let a := d⁻¹ • y
  have i := h.integrable (by norm_num)
  have j := T.integrable_comp i
  have t := action_integrable T h h
  have p₀ (z : E) : ⟪a,T (g z)⟫ + ⟪T a,g z⟫ ≤ ⟪g z,T (g z)⟫ + ⟪a,T a⟫ := by
    have b := pos (g z - a)
    rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right] at b
    rw [real_inner_comm (g z) (T a)]
    linarith
  have l : Integrable (fun z => ⟪a,T (g z)⟫) (momentLaw E k) := j.const_inner (𝕜:=ℝ) a
  have r : Integrable (fun z => ⟪T a,g z⟫) (momentLaw E k) := i.const_inner (𝕜:=ℝ) (T a)
  have b := integral_mono (l.add r) (t.add (integrable_const _)) p₀
  simp only [Pi.add_apply] at b
  rw [integral_add l r, integral_add t (integrable_const _),integral_const,moment_total p,
    smul_eq_mul, integral_inner j, integral_inner i, T.integral_comp_comm i] at b
  change ⟪a,T y⟫ + ⟪T a,y⟫ ≤ _ at b
  rw [real_inner_comm (T a)] at b
  unfold a at b
  simp only [map_smul, real_inner_smul_left,real_inner_smul_right] at b
  field_simp at b ⊢
  linarith only [b]

/-- Uniform coercivity follows from the material lower bounds.  The bulk
multiplier K−α/d need not itself be positive. -/
theorem action_lower (p : Profile E k) (s : MeasurableSet Ω) (h : Coeff Ω K α) :
    ∃ c : ℝ, 0 < c ∧ ∀ r : ℝ, ∀ U : VectorField E, Admits s k r U →
      c * cost s k r U ≤ action k (dilatation Ω K α) (material Ω α) (strain U r) (strain U r) := by
  obtain ⟨c,cp,hs⟩ := h.positive
  refine ⟨c,cp,?_⟩
  intro r U adm
  let g := strain U r
  let T := material Ω α - c • mask s
  have pos := material_lower s h.shear h.shear_bound (c:=c) (fun x hx => (hs x hx).2)
  have β := bulk_lower s h (fun x hx => (hs x hx).1) cp (∫ z, g z ∂momentLaw E k)
  have γ := law_variance p T pos (adm.mem p)
  have eq : (∫ z, ⟪g z,T (g z)⟫ ∂momentLaw E k) =
      (∫ z, ⟪g z,material Ω α (g z)⟫ ∂momentLaw E k) - c * cost s k r U := by
    rw [cost,← integral_const_mul,← integral_sub
      (action_integrable (material Ω α) (adm.mem p) (adm.mem p)) (adm.finite.const_mul c)]
    apply integral_congr_ae
    filter_upwards with z
    change ⟪g z, material Ω α (g z) - c • mask s (g z)⟫ = _
    rw [inner_sub_right,real_inner_smul_right,mask_inner]
  dsimp only at γ
  change ⟪_, T _⟫ / d ≤ ∫ z, ⟪g z,T (g z)⟫ ∂momentLaw E k at γ
  rw [eq] at γ
  unfold action
  unfold g T at *
  linarith only [β,γ]

end Elastic

end NonLocalLib.Application.N2
