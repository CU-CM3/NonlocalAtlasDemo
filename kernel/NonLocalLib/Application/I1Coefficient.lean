module

public import NonLocalLib.Application.I1
public import NonLocalLib.Kernel.WeakForm
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Ring

/-!
# I1 · Bounded two-point coefficients in the nonlocal energy norm

Use the zero-exterior energy space of (9c) with its gradient norm (9a).
The map D is the nonlocal gradient in that norm, hence a linear isometry
to L² of the pair domain. This formulation also works for any pair measure
and any closed energy subspace. Only the bounds in (14) enter the estimates.
-/

@[expose] public section

open MeasureTheory NonLocalLib.Kernel.Variational
open scoped RealInnerProductSpace ENNReal

noncomputable section

namespace NonLocalLib.Application.I1.Coefficient

variable {X E H : Type*} [MeasurableSpace X] {μ : Measure X}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def weight (θ : Lp ℝ ∞ μ) : Lp H 2 μ →L[ℝ] Lp H 2 μ :=
  (ContinuousLinearMap.lsmul ℝ ℝ).holderL μ ∞ 2 2 θ

theorem weight_apply (θ : Lp ℝ ∞ μ) (z : Lp H 2 μ) :
    weight θ z =ᵐ[μ] fun x => θ x • z x :=
  (ContinuousLinearMap.lsmul ℝ ℝ).coeFn_holder (r := 2) θ z

variable (D : E →ₗᵢ[ℝ] Lp H 2 μ)

def form (θ : Lp ℝ ∞ μ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (pivotLoad D.toContinuousLinearMap).comp ((weight θ).comp D.toContinuousLinearMap)

theorem form_eq (θ : Lp ℝ ∞ μ) (u v : E) :
    form D θ u v = ∫ x, θ x * ⟪D u x, D v x⟫ ∂μ := by
  change ⟪weight θ (D u), D v⟫ = _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [weight_apply θ (D u)] with x hx
  rw [hx, real_inner_smul_left]

theorem symm (θ : Lp ℝ ∞ μ) (u v : E) : form D θ u v = form D θ v u := by
  rw [form_eq, form_eq]
  apply integral_congr_ae
  filter_upwards with x
  rw [real_inner_comm]

theorem lower {θ : Lp ℝ ∞ μ} {c : ℝ} (h : ∀ᵐ x ∂μ, c ≤ θ x) (u : E) :
    c * ‖u‖ ^ 2 ≤ form D θ u u := by
  change _ ≤ ⟪weight θ (D u), D u⟫
  rw [← D.norm_map u, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def,
    ← integral_const_mul]
  apply integral_mono_ae ((L2.integrable_inner (D u) (D u)).const_mul c)
    (L2.integrable_inner (weight θ (D u)) (D u))
  filter_upwards [h, weight_apply θ (D u)] with x hc hx
  rw [hx, real_inner_smul_left, real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

theorem coercive {θ : Lp ℝ ∞ μ} {c : ℝ}
    (hc : 0 < c) (h : ∀ᵐ x ∂μ, c ≤ θ x) : IsCoercive (form D θ) := by
  refine ⟨c, hc, fun v => ?_⟩
  rw [mul_assoc, ← sq]
  exact lower D h v

theorem upper (θ : Lp ℝ ∞ μ) (u v : E) :
    |form D θ u v| ≤ ‖θ‖ * ‖u‖ * ‖v‖ := by
  change |⟪weight θ (D u), D v⟫| ≤ _
  have eq : weight θ (D u) = θ • D u := by
    apply Lp.ext
    exact (weight_apply θ (D u)).trans (Lp.coeFn_lpSMul (r := 2) θ (D u)).symm
  rw [eq, ← D.norm_map u, ← D.norm_map v]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (Lp.norm_smul_le (r := 2) θ (D u)) (norm_nonneg _))

theorem discrepancy (θ η : Lp ℝ ∞ μ) (u v : E) :
    |form D θ u v - form D η u v| ≤ ‖θ - η‖ * ‖u‖ * ‖v‖ := by
  have diff : weight (θ - η) (D u) = weight θ (D u) - weight η (D u) := by
    unfold weight
    rw [map_sub]
    rfl
  have h := upper D (θ - η) u v
  change |⟪weight (θ - η) (D u), D v⟫| ≤ _ at h
  rw [diff, inner_sub_left] at h
  exact h

-- claim: I1-result-2@1
/-- Lemma 3.1, (18)–(19), p. 6. Use the energy norm (9a) and common
load in the two weak equations (15). Pointwise lower bounds give
coercivity, and multiplication by the coefficient difference has norm
at most its essential supremum. The constant depends only on the dual
load norm and the common lower bound. -/
theorem twoPointSensitivity [CompleteSpace E] (θ η : Lp ℝ ∞ μ)
    {c : ℝ} (hc : 0 < c) (hθ : ∀ᵐ x ∂μ, c ≤ θ x) (hη : ∀ᵐ x ∂μ, c ≤ η x)
    (f : StrongDual ℝ E) (u v : E)
    (hu : ∀ z, (∫ x, θ x * ⟪D u x, D z x⟫ ∂μ) = f z)
    (hv : ∀ z, (∫ x, η x * ⟪D v x, D z x⟫ ∂μ) = f z) :
    ‖u - v‖ ≤ ‖f‖ / c ^ 2 * ‖θ - η‖ := by
  have ha := coercive D hc hθ
  have hb := coercive D hc hη
  rw [eq_solve (form D θ) ha f (u := u) (fun z => (form_eq D θ u z).trans (hu z)),
    eq_solve (form D η) hb f (u := v) (fun z => (form_eq D η v z).trans (hv z))]
  exact stateSensitivity _ _ ha hb f hc (norm_nonneg _) (lower D hθ) (lower D hη)
    (discrepancy D θ η)

#print axioms twoPointSensitivity

-- claim: I1-result-4@1
/-- Lemma 4.1, (40), pp. 9–10. In the Galerkin subspace W let v be the
state projection, η the projected coefficient, and uh its discrete state.
The bound U may be taken to be C₂ Cᵤ by (10). No optimality of u is needed.
The proof uses just the weak equations, the coefficient bounds and U. -/
theorem projectedError (θ η : Lp ℝ ∞ μ)
    {c M U : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (hη : ∀ᵐ x ∂μ, c ≤ η x ∧ η x ≤ M)
    (f : StrongDual ℝ E) (W : Submodule ℝ E) (u uh v : E)
    (hu : ∀ z, (∫ x, θ x * ⟪D u x, D z x⟫ ∂μ) = f z)
    (huh : uh ∈ W) (hd : ∀ z ∈ W, (∫ x, η x * ⟪D uh x, D z x⟫ ∂μ) = f z)
    (hv : v ∈ W) (bound : ‖u‖ ≤ U) :
    ‖uh - v‖ ≤ U / c * ‖η - θ‖ + M / c * ‖v - u‖ := by
  have hmax : ‖η‖ ≤ M := by
    apply Lp.norm_le_of_ae_bound_top hM
    filter_upwards [hη] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (hc.le.trans hx.1)]
    exact hx.2
  have hupper (y z : E) : |form D η y z| ≤ M * ‖y‖ * ‖z‖ :=
    (upper D η y z).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmax (norm_nonneg _)) (norm_nonneg _))
  refine (projectedCoefficient (form D θ) (form D η) f W u uh v
    (fun z => (form_eq D θ u z).trans (hu z)) huh
    (fun z hz => (form_eq D η uh z).trans (hd z hz)) hv hc hM (norm_nonneg _)
    (lower D (hη.mono fun _ h => h.1)) hupper (discrepancy D θ η)).trans ?_
  rw [norm_sub_rev η θ, norm_sub_rev v u]
  calc
    _ ≤ (‖θ - η‖ * U + M * ‖u - v‖) / c := div_le_div_of_nonneg_right
      (add_le_add_left (mul_le_mul_of_nonneg_left bound (norm_nonneg _)) _) hc.le
    _ = _ := by ring

#print axioms projectedError

-- claim: I1-result-3@1
/-- Equation (29b), pp. 7–8. Construct the unique adjoint for the
two-point diffusion form and the L² tracking mismatch (16). Its weak
equation is equivalent to stationarity in every state direction. The
observation J is restriction to the interior of the zero-exterior space. -/
theorem twoPointAdjoint [CompleteSpace E] {Y : Type*} [MeasurableSpace Y]
    {ν : Measure Y} (J : E →L[ℝ] Lp ℝ 2 ν) (θ : Lp ℝ ∞ μ)
    {c : ℝ} (hc : 0 < c) (hθ : ∀ᵐ x ∂μ, c ≤ θ x)
    (f : StrongDual ℝ E) (u : E) (target : Lp ℝ 2 ν) :
    ∃! p : E, (∀ v, (∫ x, θ x * ⟪D p x, D v x⟫ ∂μ) = ⟪J u - target, J v⟫) ∧
      ∀ v, HasDerivAt (fun t : ℝ =>
        ‖J u + t • J v - target‖ ^ 2 / 2 -
          (form D θ u p + t * form D θ v p - f p)) 0 0 := by
  let A := form D θ
  have hA := coercive D hc hθ
  let p := solve A hA (pivotLoad J (J u - target))
  have hp (v : E) : A p v = ⟪J u - target, J v⟫ := pivotSolution_apply J A hA _ v
  refine ⟨p, ⟨fun v => (form_eq D θ p v).symm.trans (hp v), ?_⟩, ?_⟩
  · intro v
    have path : HasDerivAt (fun t : ℝ => J u + t • J v - target) (J v) 0 := by
      simpa only [one_smul] using
        (((hasDerivAt_id' (0 : ℝ)).smul_const (J v)).const_add (J u)).sub_const target
    have lin := (((hasDerivAt_id' (0 : ℝ)).mul_const (A v p)).const_add (A u p)).sub_const (f p)
    have h := (path.norm_sq.div_const 2).sub lin
    have eq : A v p = ⟪J u - target, J v⟫ := (symm D θ v p).trans (hp v)
    convert h using 1
    simp only [zero_smul, add_zero, one_mul, eq]
    ring
  · rintro z ⟨_, hz⟩
    exact (trackingAdjoint J A hA (symm D θ) f u z target hz).2

#print axioms twoPointAdjoint

end NonLocalLib.Application.I1.Coefficient
