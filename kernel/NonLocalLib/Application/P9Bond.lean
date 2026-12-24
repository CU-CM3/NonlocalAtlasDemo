module

public import NonLocalLib.Application.P9Wave
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section

noncomputable section
open Set MeasureTheory Filter Topology NonLocalLib.Kernel.SecondOrder
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.P9.Linear

/-!
# P9 · The rank-one spatial generator

The mass M is the absolute second moment in physical coordinates,
equivalently the product σd ℓ of (2.11) and (2.16). The influence
vanishes outside the horizon. The force integral uses the restriction
of volume to the body at both endpoints.
-/

variable {d : ℕ} {Ω : Set (V d)}

structure Kernel (d : ℕ) where
  δ : ℝ
  radius : 0 < δ
  modulus : ℝ → ℝ
  meas : Measurable modulus
  zero : ∀ r, δ ≤ r → modulus r = 0
  finite : Integrable (fun z : V d => |modulus ‖z‖| * ‖z‖ ^ 2)

namespace Kernel

variable (K : Kernel d)

local notation "μ" => volume.restrict Ω

def kernel (z : V d) := |K.modulus ‖z‖| * ‖z‖ ^ 2
def mass := ∫ z, K.kernel z

theorem nonneg (z : V d) : 0 ≤ K.kernel z := mul_nonneg (abs_nonneg _) (sq_nonneg _)
theorem mass_nonneg : 0 ≤ K.mass := integral_nonneg K.nonneg

theorem symmetric (x y : V d) : K.kernel (x - y) = K.kernel (y - x) := by
  unfold kernel
  rw [norm_sub_rev]

theorem measurable : Measurable K.kernel :=
  (continuous_abs.measurable.comp (K.meas.comp measurable_norm)).mul (measurable_norm.pow_const _)

/-- The tensor z ⊗ z acting on the relative displacement. -/
def force (u : V d → V d) (x y : V d) : V d :=
  (K.modulus ‖y-x‖ * ⟪y-x, u y - u x⟫) • (y-x)

def act (Ω : Set (V d)) (u : V d → V d) (x : V d) := ∫ y in Ω, K.force u x y

theorem row (x : V d) : Integrable (fun y => K.kernel (y-x)) μ ∧
    (∫ y in Ω, K.kernel (y-x)) ≤ K.mass := by
  have i : Integrable (fun y => K.kernel (y-x)) := K.finite.comp_sub_right x
  exact ⟨i.integrableOn, (setIntegral_le_integral i (.of_forall fun _ => K.nonneg _)).trans_eq
    (integral_sub_right_eq_self K.kernel x)⟩

theorem measurableForce {u : V d → V d} (hu : Measurable u) :
    Measurable (Function.uncurry (K.force u)) := by
  have h : Measurable (fun q : V d × V d => q.2 - q.1) := measurable_snd.sub measurable_fst
  have j := (hu.comp measurable_snd).sub (hu.comp measurable_fst)
  exact ((K.meas.comp h.norm).mul
    (h.stronglyMeasurable.inner (𝕜 := ℝ) j.stronglyMeasurable).measurable).smul h

private theorem rowMeas {u : V d → V d} (hu : Measurable u) (x : V d) :
    Measurable (K.force u x) := by
  have h : Measurable (fun y : V d => (x,y)) := measurable_const.prodMk measurable_id
  have j := (K.measurableForce hu).comp h
  exact j

theorem control (u : V d → V d) (x y : V d) :
    ‖K.force u x y‖ ≤ K.kernel (y-x) * (‖u x‖ + ‖u y‖) := by
  rw [force, norm_smul, norm_mul, Real.norm_eq_abs]
  have h := norm_inner_le_norm (𝕜 := ℝ) (y-x) (u y - u x)
  have e : ‖u y - u x‖ ≤ ‖u x‖ + ‖u y‖ := by rw [add_comm]; exact norm_sub_le _ _
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (h.trans (mul_le_mul_of_nonneg_left e (norm_nonneg _))) (abs_nonneg _)) (norm_nonneg _)).trans_eq ?_
  unfold kernel
  ring

variable {p : ℝ≥0∞}

theorem act_meas (u : Field p Ω) : StronglyMeasurable (K.act Ω u) :=
  (K.measurableForce (Lp.stronglyMeasurable u).measurable).stronglyMeasurable.integral_prod_right'

structure Bound (K : Kernel d) (u : Field p Ω) : Prop where
  rows : ∀ᵐ x ∂μ, Integrable (K.force u x) μ
  mem : MemLp (K.act Ω u) p μ
  norm : ∀ v : Field p Ω, ⇑v =ᵐ[μ] K.act Ω u → ‖v‖ ≤ 2 * K.mass * ‖u‖

variable [Fact (1 ≤ p)]

/-- Construct a bounded linear operator on equivalence classes once
the row estimate and the norm estimate are known. -/
theorem assemble (h : ∀ u : Field p Ω, K.Bound u) :
    ∃ A : Field p Ω →L[ℝ] Field p Ω, ‖A‖ ≤ 2 * K.mass ∧
    ∀ u : Field p Ω, ⇑(A u) =ᵐ[μ] K.act Ω u := by
  let B (u : Field p Ω) : Field p Ω := (h u).mem.toLp _
  have coe (u : Field p Ω) : ⇑(B u) =ᵐ[μ] K.act Ω u := (h u).mem.coeFn_toLp
  let F : Field p Ω →ₗ[ℝ] Field p Ω := {
    toFun := B
    map_add' := by
      intro u v
      apply Lp.ext
      filter_upwards [coe (u + v), Lp.coeFn_add (B u) (B v), coe u, coe v,
        Lp.coeFn_add u v, (h u).rows, (h v).rows] with x hx h' hu hv a iu iv
      rw [hx, h', Pi.add_apply, hu, hv]
      unfold act
      rw [← integral_add iu iv]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_add u v] with y b
      rw [force, a, b, Pi.add_apply, Pi.add_apply, add_sub_add_comm, inner_add_right,
        mul_add, add_smul]
      rfl
    map_smul' := by
      intro c u
      apply Lp.ext
      filter_upwards [coe (c • u), Lp.coeFn_smul c (B u), coe u,
        Lp.coeFn_smul c u] with x hx h' hu a
      change B (c • u) x = (c • B u : Field p Ω) x
      rw [hx, h', Pi.smul_apply, hu]
      unfold act
      rw [← integral_smul]
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_smul c u] with y b
      rw [force, a, b, Pi.smul_apply, Pi.smul_apply, ← smul_sub, real_inner_smul_right,
        mul_left_comm, mul_smul]
      rfl }
  have hf (u : Field p Ω) : ‖F u‖ ≤ 2 * K.mass * ‖u‖ := (h u).norm (B u) (coe u)
  exact ⟨F.mkContinuous _ hf, F.mkContinuous_norm_le (by have := K.mass_nonneg; positivity) hf, coe⟩

private theorem infinity_cap (u : Field ∞ Ω) :
    ∀ᵐ x ∂μ, ‖u x‖ ≤ ‖u‖ := by
  have cap : ∀ᵐ y ∂μ, ‖u y‖ₑ ≤ eLpNormEssSup (⇑u) μ := ae_le_eLpNormEssSup
  filter_upwards [cap] with x hx
  have h : ‖u x‖ₑ ≤ eLpNorm (⇑u) ∞ μ := by
    rw [eLpNorm_exponent_top (Lp.aestronglyMeasurable u)]
    exact hx
  rw [Lp.norm_def]
  simpa only [toReal_eNorm] using ENNReal.toReal_mono (Lp.memLp u).eLpNorm_ne_top h

theorem infinity [IsFiniteMeasure μ] (u : Field ∞ Ω) : K.Bound u := by
  have cap := infinity_cap u
  have mass := K.mass_nonneg
  have h : ∀ᵐ x ∂μ, Integrable (K.force u x) μ ∧ ‖K.act Ω u x‖ ≤ 2 * K.mass * ‖u‖ := by
    filter_upwards [cap] with x hx
    have hb : ∀ᵐ y ∂μ, ‖K.force u x y‖ ≤ K.kernel (y-x) * (2 * ‖u‖) := by
      filter_upwards [cap] with y hy
      apply (K.control u x y).trans
      rw [two_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add hx hy) (K.nonneg _)
    have i := (K.row (Ω := Ω) x).1.mul_const (2 * ‖u‖)
    have m := K.rowMeas (Lp.stronglyMeasurable u).measurable x
    have j : Integrable (K.force u x) μ := i.mono' m.aestronglyMeasurable hb
    refine ⟨j, (norm_integral_le_integral_norm _).trans ((integral_mono_ae j.norm i hb).trans ?_)⟩
    rw [integral_mul_const]
    exact (mul_le_mul_of_nonneg_right (K.row x).2 (by positivity)).trans_eq (by ring)
  have bound := h.mono fun _ hx => hx.2
  refine ⟨h.mono fun _ hx => hx.1, MemLp.of_bound (K.act_meas u).aestronglyMeasurable _ bound, ?_⟩
  intro v he
  apply Lp.norm_le_of_ae_bound_top (by positivity)
  filter_upwards [he, bound] with x hx hb
  rwa [hx]

/-- Square-integrable endpoint data weighted by the absolute kernel. -/
private theorem single (u : Field 2 Ω) :
    Integrable (fun q : V d × V d => K.kernel (q.2 - q.1) * ‖u q.1‖ ^ 2) ((μ).prod μ) ∧
    (∫ q : V d × V d, K.kernel (q.2 - q.1) * ‖u q.1‖ ^ 2 ∂(μ).prod μ) ≤ K.mass * ‖u‖ ^ 2 := by
  let f (q : V d × V d) := K.kernel (q.2 - q.1) * ‖u q.1‖ ^ 2
  have m : Measurable f := (K.measurable.comp (measurable_snd.sub measurable_fst)).mul
    (((Lp.stronglyMeasurable u).measurable.comp measurable_fst).norm.pow_const (2 : ℕ))
  have i := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have eq (x y : V d) : ‖f (x,y)‖ = f (x,y) :=
    Real.norm_of_nonneg (mul_nonneg (K.nonneg _) (sq_nonneg _))
  have b (x : V d) : (∫ y, f (x,y) ∂μ) ≤ K.mass * ‖u x‖ ^ 2 := by
    dsimp only [f]
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right (K.row x).2 (sq_nonneg _)
  have j : Integrable (fun x => ∫ y, f (x,y) ∂μ) μ := by
    apply (i.const_mul K.mass).mono' m.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
    refine .of_forall fun x => ?_
    rw [Real.norm_of_nonneg (integral_nonneg fun y => mul_nonneg (K.nonneg _) (sq_nonneg _))]
    exact b x
  have l : Integrable f ((μ).prod μ) := by
    apply (integrable_prod_iff m.aestronglyMeasurable).mpr
    refine ⟨.of_forall fun x => (K.row (Ω := Ω) x).1.mul_const (‖u x‖ ^ 2), ?_⟩
    simp_rw [eq]
    exact j
  refine ⟨l, ?_⟩
  change (∫ q, f q ∂(μ).prod μ) ≤ _
  rw [integral_prod _ l]
  refine (integral_mono j (i.const_mul K.mass) b).trans_eq ?_
  rw [integral_const_mul, ← real_inner_self_eq_norm_sq u, L2.inner_def]
  simp_rw [real_inner_self_eq_norm_sq]

def major (u : Field 2 Ω) (q : V d × V d) :=
  K.kernel (q.2 - q.1) * (‖u q.1‖ ^ 2 + ‖u q.2‖ ^ 2)

private theorem pair (u : Field 2 Ω) :
    Integrable (K.major u) ((μ).prod μ) ∧
    (∫ q, K.major u q ∂(μ).prod μ) ≤ 2 * (K.mass * ‖u‖ ^ 2) := by
  let f (q : V d × V d) := K.kernel (q.2 - q.1) * ‖u q.1‖ ^ 2
  have eq : K.major u = fun q => f q + f q.swap := by
    funext q
    unfold major f
    rw [Prod.fst_swap, Prod.snd_swap, K.symmetric q.1 q.2, mul_add]
  have i : Integrable f ((μ).prod μ) := (K.single u).1
  have j : Integrable (fun q => f q.swap) ((μ).prod μ) := i.swap
  rw [eq]
  refine ⟨i.add j, ?_⟩
  rw [integral_add i j, integral_prod_swap f, two_mul]
  exact add_le_add (K.single u).2 (K.single u).2

private theorem numerical {x M H : ℝ} (hx : 0 ≤ x) (hm : 0 ≤ M)
    (h : ∀ r : ℝ, 0 ≤ r → 2*r*x ≤ M*r^2 + 2*H) : x^2 ≤ 2*M*H := by
  rcases hm.eq_or_lt with h₀|hp
  · subst M
    by_cases h₀ : x = 0
    · simp [h₀]
    have h₁ := lt_of_le_of_ne hx (Ne.symm h₀)
    have h₂ : 0 ≤ H := by linarith [h 0 le_rfl]
    have b := h ((H+1)/x) (by positivity)
    rw [mul_assoc, div_mul_cancel₀ _ h₀] at b
    linarith
  · have b := h (x/M) (by positivity)
    field_simp at b
    linarith

private theorem rowSquare (u : Field 2 Ω) (x : V d)
    (hi : Integrable (fun y => K.major u (x,y)) μ) :
    Integrable (K.force u x) μ ∧
    ‖K.act Ω u x‖^2 ≤ 2*K.mass*(∫ y, K.major u (x,y) ∂μ) := by
  have b (r : ℝ) (hr : 0 ≤ r) (y : V d) :
      2*r*‖K.force u x y‖ ≤ K.kernel (y-x)*r^2 + 2*K.major u (x,y) := by
    have h : 2*r*(‖u x‖ + ‖u y‖) ≤ r^2 + 2*(‖u x‖^2+‖u y‖^2) := by
      linarith only [sq_nonneg (r - ‖u x‖ - ‖u y‖), sq_nonneg (‖u x‖ - ‖u y‖)]
    refine (mul_le_mul_of_nonneg_left (K.control u x y) (by positivity : 0 ≤ 2*r)).trans ?_
    unfold major
    linarith only [mul_le_mul_of_nonneg_left h (K.nonneg (y-x))]
  have row := K.row (Ω := Ω) x
  have m := K.rowMeas (Lp.stronglyMeasurable u).measurable x
  have i : Integrable (K.force u x) μ := by
    apply (row.1.add hi).mono' m.aestronglyMeasurable
    refine .of_forall fun y => ?_
    change _ ≤ K.kernel (y-x) + K.major u (x,y)
    linarith only [b 1 zero_le_one y, K.nonneg (y-x)]
  refine ⟨i, numerical (norm_nonneg _) K.mass_nonneg ?_⟩
  intro r hr
  have g := integral_mono (i.norm.const_mul (2*r))
    ((row.1.mul_const (r^2)).add (hi.const_mul 2)) (b r hr)
  simp only [Pi.add_apply] at g
  rw [integral_const_mul, integral_add (row.1.mul_const _) (hi.const_mul _),
    integral_mul_const, integral_const_mul] at g
  exact (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (by positivity : 0 ≤ 2*r)).trans
    (g.trans (add_le_add (mul_le_mul_of_nonneg_right row.2 (sq_nonneg _)) le_rfl))

/-- The weighted square estimate, integrated first over a row and
then over both endpoints. No sign condition is imposed. -/
theorem square (u : Field 2 Ω) : K.Bound u := by
  obtain ⟨i, h⟩ := K.pair u
  have r := (integrable_prod_iff i.aestronglyMeasurable).mp i |>.1
  have b := r.mono (fun x hx => K.rowSquare u x hx)
  have m : AEStronglyMeasurable (K.act Ω u) μ := (K.act_meas u).aestronglyMeasurable
  have j := i.integral_prod_left.const_mul (2*K.mass)
  have a : Integrable (fun x => ‖K.act Ω u x‖^2) μ := by
    apply j.mono' (((K.act_meas u).measurable.norm.pow_const (2 : ℕ)).aestronglyMeasurable)
    filter_upwards [b] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx.2
  refine ⟨b.mono fun _ hx => hx.1, (memLp_two_iff_integrable_sq_norm m).mpr a, ?_⟩
  intro v he
  have hm := K.mass_nonneg
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have eq : ‖v‖ ^ 2 = ∫ x, ‖K.act Ω u x‖ ^ 2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq v, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [hx, real_inner_self_eq_norm_sq]
  rw [eq]
  refine (integral_mono_ae a j (b.mono fun _ hx => hx.2)).trans ?_
  rw [integral_const_mul, ← integral_prod _ i]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*K.mass)).trans_eq (by ring)

end Kernel

end NonLocalLib.Application.P9.Linear

end
