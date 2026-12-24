module

public import NonLocalLib.Kernel.Convergence
public import NonLocalLib.Kernel.Variational
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# From strict positivity to coercivity

A compact defect in a lower bound can be removed when the energy has no
zero modes. The argument works in a real Banach space. The Hilbert-space
corollary connects it to the variational solver.
-/

@[expose] public section

open Filter Topology
open scoped RealInnerProductSpace

noncomputable section

namespace NonLocalLib.Kernel.Coercivity

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A continuous positive function on a compact parameter space has a
uniform positive lower bound, also when the parameter space is empty. -/
theorem uniform_positive {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X → ℝ} (hf : Continuous f) (hp : ∀ x, 0 < f x) :
    ∃ c > 0, ∀ x, c ≤ f x := by
  rcases isEmpty_or_nonempty X with h | h
  · exact ⟨1, zero_lt_one, fun x => (h.false x).elim⟩
  obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hf.continuousOn
  exact ⟨f x, hp x, fun y => hx (Set.mem_univ y)⟩

section Banach

variable [NormedSpace ℝ E] [NormedSpace ℝ F] {B : E →L[ℝ] E →L[ℝ] ℝ}
    {R : E →L[ℝ] F} {c : ℝ}

/-- A uniform estimate on unit vectors rescales to the whole space. -/
theorem scale_from_unit (h : ∀ x, ‖x‖ = 1 → c ≤ B x x) (x : E) :
    c * ‖x‖ * ‖x‖ ≤ B x x := by
  by_cases hx : x = 0
  · simp [hx]
  have hn := norm_pos_iff.mpr hx
  have hh := h (‖x‖⁻¹ • x) (norm_smul_inv_norm (𝕜 := ℝ) hx)
  rw [map_smul B] at hh
  change c ≤ ‖x‖⁻¹ * B x (‖x‖⁻¹ • x) at hh
  rw [map_smul, smul_eq_mul] at hh
  field_simp at hh
  linarith

theorem of_unit (hc : 0 < c) (h : ∀ x, ‖x‖ = 1 → c ≤ B x x) : IsCoercive B :=
  ⟨c, hc, scale_from_unit h⟩

theorem upper_bound (B : E →L[ℝ] E →L[ℝ] ℝ) (v : E) : B v v ≤ ‖B‖ * ‖v‖ ^ 2 := by
  calc
    _ ≤ ‖B v v‖ := le_abs_self _
    _ ≤ ‖B v‖ * ‖v‖ := (B v).le_opNorm v
    _ ≤ ‖B‖ * ‖v‖ * ‖v‖ := mul_le_mul_of_nonneg_right (B.le_opNorm v) (norm_nonneg _)
    _ = _ := by ring

/-- Nonnegative quadratic energies obey a squared triangle bound. No symmetry
of the underlying bilinear form is needed. -/
theorem sub_bound (h : ∀ x, 0 ≤ B x x) (x y : E) :
    B (x - y) (x - y) ≤ 2 * (B x x + B y y) := by
  have hpar : B (x - y) (x - y) + B (x + y) (x + y) = 2 * (B x x + B y y) := by
    rw [map_sub B, map_add B]
    change B x (x - y) - B y (x - y) + (B x (x + y) + B y (x + y)) = _
    rw [map_sub, map_sub, map_add, map_add]
    ring
  exact (le_add_of_nonneg_right (h (x + y))).trans_eq hpar

/-- A unit sequence of vanishing energy is Cauchy once the defect converges.
This is the compactness step responsible for excluding a zero-energy sequence. -/
theorem cauchy_of_vanishing {u : ℕ → E} {w : F}
    (hc : 0 < c) (hn : ∀ x, 0 ≤ B x x)
    (hbound : ∀ x, c * ‖x‖ ^ 2 ≤ B x x + ‖R x‖ * ‖x‖)
    (hu : ∀ i, ‖u i‖ = 1)
    (henergy : Tendsto (fun i => B (u i) (u i)) atTop (𝓝 0))
    (hdefect : Tendsto (fun i => R (u i)) atTop (𝓝 w)) : CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  let δ := c * ε ^ 2 / 8
  have hδ : 0 < δ := by unfold δ; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((henergy.eventually (gt_mem_nhds hδ)).and
      (hdefect.eventually (Metric.ball_mem_nhds w hδ)))
  refine ⟨N, fun i hi j hj => ?_⟩
  have hqi : B (u i) (u i) < δ := (hN i hi).1
  have hqj : B (u j) (u j) < δ := (hN j hj).1
  have hdiam : ‖u i - u j‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [hu, hu]
    norm_num
  have hd : ‖R (u i - u j)‖ ≤ δ + δ := by
    rw [map_sub, ← dist_eq_norm]
    exact (dist_triangle_right _ _ w).trans (add_le_add
      (Metric.mem_ball.mp (hN i hi).2).le (Metric.mem_ball.mp (hN j hj).2).le)
  have herr := mul_le_mul hd hdiam (norm_nonneg _) (add_nonneg hδ.le hδ.le)
  rw [dist_eq_norm]
  by_contra! h
  have hl := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε.le h 2) hc.le
  have hsub := sub_bound hn (u i) (u j)
  have htotal := hbound (u i - u j)
  unfold δ at hqi hqj herr
  linarith

variable [CompleteSpace E]

/-- Strict positivity plus a lower bound modulo a compact map yields a
uniform coercivity constant. Compactness is checked on the unit ball,
without assuming invertibility or a spectral gap. -/
theorem of_compact_defect (hc : 0 < c) (hR : IsCompactOperator R)
    (hbound : ∀ x, c * ‖x‖ ^ 2 ≤ B x x + ‖R x‖ * ‖x‖)
    (hpos : ∀ x, x ≠ 0 → 0 < B x x) : IsCoercive B := by
  have hn : ∀ x, 0 ≤ B x x := by
    intro x
    by_cases h : x = 0
    · simp [h]
    exact (hpos x h).le
  by_contra hfail
  have hsmall : ∀ n : ℕ, ∃ x, ‖x‖ = 1 ∧ B x x < 1 / (n + 1 : ℝ) := by
    intro n
    by_contra! h
    exact hfail (of_unit (by positivity) h)
  choose u hu he using hsmall
  have he0 : Tendsto (fun n => B (u n) (u n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => hn (u n)) (fun n => (he n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨K, hK, hsub⟩ :=
    IsCompactOperator.image_closedBall_subset_compact (f := R.toLinearMap) hR 1
  have hcpt : CompactAlong (fun n => R (u n)) K := by
    apply CompactAt.of_isCompact hK
    filter_upwards with n
    exact hsub ⟨u n, by simp [Metric.mem_closedBall, hu n], rfl⟩
  obtain ⟨σ, w, hσ, _, hw⟩ := hcpt id tendsto_id
  have huσ : ∀ n, ‖(u ∘ σ) n‖ = 1 := fun n => hu (σ n)
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete
    (cauchy_of_vanishing hc hn hbound huσ (he0.comp hσ) (w := w) hw)
  have hnorm : ‖x‖ = 1 := tendsto_nhds_unique hx.norm
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (huσ n).symm))
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ one_ne_zero)
  have hcont : Continuous (fun z => B z z) := by fun_prop
  have hzero : B x x = 0 :=
    tendsto_nhds_unique ((hcont.tendsto x).comp hx) (he0.comp hσ)
  exact (hpos x hx0).ne' hzero

/-- Compact perturbation of a coercive form. Strict positivity is required
on the chosen space, for instance after imposing a volume constraint. -/
theorem of_compact_add {P A : E →L[ℝ] E →L[ℝ] ℝ}
    (hP : IsCoercive P) (hA : IsCompactOperator A)
    (hpos : ∀ x, x ≠ 0 → 0 < (P + A) x x) : IsCoercive (P + A) := by
  obtain ⟨d, hd, hP⟩ := hP
  refine of_compact_defect hd hA ?_ hpos
  intro x
  have hb : -(A x x) ≤ ‖A x‖ * ‖x‖ := (neg_le_abs (A x x)).trans (by
    rw [← Real.norm_eq_abs]
    exact (A x).le_opNorm x)
  change d * ‖x‖ ^ 2 ≤ P x x + A x x + ‖A x‖ * ‖x‖
  linarith [hP x]

end Banach

section Hilbert

variable [InnerProductSpace ℝ E]

/-- The real bilinear form represented by P, in the order used by our
variational solver. -/
def form (P : E →L[ℝ] E) : E →L[ℝ] E →L[ℝ] ℝ :=
  (Variational.pivotLoad (ContinuousLinearMap.id ℝ E)).comp P

theorem form_apply (P : E →L[ℝ] E) (x y : E) : form P x y = ⟪P x, y⟫ := rfl

/-- Uniform positivity for continuous finite-dimensional operator families.
Taking a minimum on the product with the unit sphere avoids any need to
choose eigenvectors continuously. -/
theorem uniform_quadratic {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [FiniteDimensional ℝ E] {P : X → E →L[ℝ] E}
    (hP : Continuous P) (hp : ∀ x v, v ≠ 0 → 0 < ⟪P x v, v⟫) :
    ∃ c > 0, ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪P x v, v⟫ := by
  let _ := FiniteDimensional.proper ℝ E
  let S := Metric.sphere (0 : E) 1
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let q := fun z : X × S => ⟪P z.1 z.2, (z.2 : E)⟫
  have hq : Continuous q := by unfold q; fun_prop
  have hpos : ∀ z, 0 < q z := by
    intro z
    apply hp
    have hh : ‖(z.2 : E)‖ = 1 := by simp [S]
    exact norm_ne_zero_iff.mp (hh ▸ one_ne_zero)
  obtain ⟨c, hc, h⟩ := uniform_positive hq hpos
  refine ⟨c, hc, fun x v => ?_⟩
  rw [sq, ← mul_assoc]
  apply scale_from_unit (B := form (P x))
  intro u hu
  exact h (x, ⟨u, by simp [S, hu]⟩)

/-- Construct the inverse, on both sides, with the explicit operator norm
bound supplied by coercivity. No finite dimension or symmetry is required. -/
theorem inverse [CompleteSpace E] {P : E →L[ℝ] E} {c : ℝ}
    (hc : 0 < c) (hP : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪P v, v⟫) :
    ∃ S : E →L[ℝ] E, (∀ v, S (P v) = v) ∧ (∀ v, P (S v) = v) ∧ ‖S‖ ≤ 1 / c := by
  let I := ContinuousLinearMap.id ℝ E
  have hB : IsCoercive (form P) := by
    refine ⟨c, hc, fun v => ?_⟩
    rw [mul_assoc, ← sq]
    exact hP v
  let S := Variational.pivotSolution I (form P) hB
  have heq : ∀ f v, ⟪P (S f), v⟫ = ⟪f, v⟫ :=
    fun f v => Variational.pivotSolution_apply I (form P) hB f v
  refine ⟨S, ?_, ?_, ?_⟩
  · intro v
    exact (Variational.eq_solve (form P) hB (Variational.pivotLoad I (P v))
      (u := v) (fun _ => rfl)).symm
  · exact fun v => ext_inner_right ℝ (heq v)
  · exact Variational.inverse_bound S (fun u v => ⟪P u, v⟫) hc
      (fun f => hP (S f)) (fun f => heq f (S f))

end Hilbert

end NonLocalLib.Kernel.Coercivity
