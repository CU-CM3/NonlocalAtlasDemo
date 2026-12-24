module

public import NonLocalLib.Application.P18P19Radial
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section
open MeasureTheory Filter Topology Set NonLocalLib.Application.P18P19.BondFlow
open scoped NNReal RealInnerProductSpace

/-!
# P19 · Vector bond evolution and the exterior orientation convention

The kernel density on physical offsets is J(|z|/ε)/(ε Vε). Normalize
the longitudinal difference by sqrt(|z|), so the profile is f(r²).
The energy below sums over all base points after zero extension. This
counts both orientations of crossing bonds. The reversal calculation
recovers the factor two in the force of (2.13).
-/

namespace NonLocalLib.Application.P19.Cohesive

open NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P18P19.BondFlow.Interaction

variable {d : ℕ} (dim : 2 ≤ d) (k : Radial)

/-- Vε is the volume of the reference horizon ball, εᵈ ωd. -/
def volumeFactor (d : ℕ) (k : Radial) :=
  k.ε * volume.real (Metric.ball (0 : Space d) k.ε)

theorem volumePos (d : ℕ) (k : Radial) : 0 < volumeFactor d k := by
  have b : 0 < volume (Metric.ball (0 : Space d) k.ε) :=
    Metric.isOpen_ball.measure_pos volume ⟨0, Metric.mem_ball_self k.radius⟩
  exact mul_pos k.radius (ENNReal.toReal_pos b.ne' measure_ball_lt_top.ne)

def radial (d : ℕ) (k : Radial) : Radial :=
  { k with factor := (volumeFactor d k)⁻¹, scale := inv_pos.mpr (volumePos d k) }

def direction (z : Space d) : Space d := ‖z‖⁻¹ • z

def bonds (dim : 2 ≤ d) (k : Radial) : Interaction (Space d) (Space d) where
  m := (radial d k).measure (Space d)
  sfinite := (radial d k).sfinite _
  finite := (radial d k).moment (Space d) (by simpa [Space] using dim)
  e := direction
  direction := measurable_norm.inv.smul measurable_id
  unit := by
    intro z
    by_cases h : z = 0
    · simp [h, direction]
    · exact le_of_eq (by simpa [direction] using norm_smul_inv_norm (𝕜 := ℝ) h)

variable {D : Set (Space d)} (hD : MeasurableSet D) (p : Profile)

def potential (u : Field D) : ℝ :=
  ∫ q, p.value ((bonds dim k).strain u q) ∂(bonds dim k).measure univ

def gradient : Field D → Field D := p.gradient ((bonds dim k).operator hD univ)

def atBase (v : Field D) (q : Space d × Space d) : ℝ :=
  ⟪direction q.1, field v q.2⟫ / Real.sqrt ‖q.1‖

private theorem baseLp (hD : MeasurableSet D) (v : Field D) :
    MemLp (atBase v) 2 ((bonds dim k).measure univ) := by
  have iv : Integrable (fun x => ‖field v x‖ ^ 2) := by
    have eq : (fun x => ‖field v x‖ ^ 2) = D.indicator (fun x => ‖v x‖ ^ 2) := by
      funext x
      by_cases h : x ∈ D <;> simp [field, h]
    rw [eq, integrable_indicator_iff hD]
    exact (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable v)).mp (Lp.memLp v)
  have h : Measurable (field v) := (Lp.stronglyMeasurable v).measurable.indicator hD
  have m : Measurable (atBase v) :=
    ((((bonds dim k).direction.comp measurable_fst).stronglyMeasurable.inner
      (h.comp measurable_snd).stronglyMeasurable).measurable).div measurable_fst.norm.sqrt
  rw [memLp_two_iff_integrable_sq m.aestronglyMeasurable, Interaction.measure, Measure.restrict_univ]
  apply ((bonds dim k).finite.mul_prod iv).mono' (m.pow_const (2 : ℕ)).aestronglyMeasurable
  refine .of_forall fun q => ?_
  have b : |⟪direction q.1, field v q.2⟫| ≤ ‖field v q.2‖ := by
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg _)
      ((bonds dim k).unit _))
  have j := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at j
  rw [Real.norm_of_nonneg (sq_nonneg _), atBase, div_pow,
    Real.sq_sqrt (norm_nonneg _), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left j (by positivity)

private def endpoint (u v : Field D) (q : Space d × Space d) :=
  p.d ((bonds dim k).strain u q) * atBase v q

private theorem flip (u v : Field D) (q : Space d × Space d) :
    endpoint dim k p u v (-q.1, q.2 + q.1) =
    -(p.d ((bonds dim k).strain u q) * (bonds dim k).strain v q) - endpoint dim k p u v q := by
  have ne (z : Space d) : direction (-z) = -direction z := by
    simp [direction]
  have eq : (bonds dim k).strain u (-q.1, q.2 + q.1) = (bonds dim k).strain u q := by
    simp only [strain, bonds, ne, add_neg_cancel_right, norm_neg, inner_neg_left,
      inner_sub_right]
    ring
  unfold endpoint
  rw [eq]
  simp only [atBase, ne, norm_neg, inner_neg_left, strain, bonds, inner_sub_right]
  ring

/-- In the all-base-points convention, reversal of the two endpoints
recovers the factor -2 in (2.13), also for crossing bonds. -/
theorem pairing (u v : Field D) :
    ⟪gradient dim k hD p u, v⟫ =
      -2 * ∫ q, p.d ((bonds dim k).strain u q) * atBase v q ∂(bonds dim k).measure univ := by
  let b := bonds dim k
  let μ := b.measure univ
  let F := endpoint dim k p u v
  let G := fun q => p.d (b.strain u q) * b.strain v q
  let R := fun q : Space d × Space d => (-q.1, q.2 + q.1)
  have dLp : MemLp (fun q => p.d (b.strain u q)) 2 μ := by
    apply (p.forceLp (b.operator hD univ u)).ae_eq
    filter_upwards [b.operator_coe hD univ u] with q h
    rw [h]
  have i : Integrable F μ := dLp.integrable_mul (baseLp dim k hD v)
  have j : Integrable G μ := dLp.integrable_mul (b.estimate hD univ v).1
  have rf : F ∘ R = -G - F := by
    funext q
    exact flip dim k p u v q
  have rev : Integrable (F ∘ R) μ := by rw [rf]; exact j.neg.sub i
  have equal : (∫ q, (F ∘ R) q ∂μ) = ∫ q, F q ∂μ := by
    have equiv : μ = b.m.prod volume := by unfold μ Interaction.measure; rw [Measure.restrict_univ]
    rw [equiv] at i rev ⊢
    let := b.sfinite
    rw [integral_prod _ rev, integral_prod _ i]
    have h (z : Space d) : (∫ x, (F ∘ R) (z, x)) = ∫ x, F (-z, x) :=
      integral_add_right_eq_self (fun x => F (-z, x)) z
    simp_rw [h]
    exact (radial d k).neg (Space d) (fun z => ∫ x, F (z, x))
  have eq : (∫ q, (F ∘ R) q ∂μ) = -(∫ q, G q ∂μ) - ∫ q, F q ∂μ := by
    rw [rf]
    exact (integral_sub j.neg i).trans (by simp only [Pi.neg_apply, integral_neg])
  rw [gradient, (bonds dim k).force hD univ p]
  change (∫ q, G q ∂μ) = -2 * ∫ q, F q ∂μ
  linarith only [eq, equal]

variable {T ρ : ℝ} {b db u v : ℝ → Field D} {u₀ v₀ : Field D}

-- claim: P19-t6-1@2
/-- Repaired Theorem 6.1. A Lipschitz derivative of the scalar
profile suffices at a fixed horizon. Include the force pairing to
make the endpoint orientation convention explicit. -/
theorem existence {K : ℝ≥0} (force : LipschitzWith K p.d)
    (hT : 0 ≤ T) (hb : ContinuousOn b (Icc 0 T)) (ρ : ℝ) (_hρ : 0 < ρ)
    (u₀ v₀ : Field D) :
    WellPosed ρ T b (gradient dim k hD p) u₀ v₀ ∧
    (∀ x y, ⟪gradient dim k hD p x, y⟫ =
      -2 * ∫ q, p.d ((bonds dim k).strain x q) * atBase y q ∂(bonds dim k).measure univ) :=
  ⟨p.wellPosed ((bonds dim k).operator hD univ) force ρ hT hb u₀ v₀, pairing dim k hD p⟩

#print axioms existence

-- claim: P19-t2-4@2
/-- Repaired Theorem 2.4, (2.18)–(2.20). Keep the printed force
and count both orientations of crossing bonds in the potential.
In the velocity test only the displacement inside the body varies. -/
theorem balance (hρ : 0 < ρ)
    (sol : Classical ρ T b (gradient dim k hD p) u₀ v₀ u v)
    (hb : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (db t) (Icc 0 T) t)
    (hd : ContinuousOn db (Icc 0 T)) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∀ x y, ⟪gradient dim k hD p x, y⟫ =
      -2 * ∫ q, p.d ((bonds dim k).strain x q) * atBase y q ∂(bonds dim k).measure univ) ∧
    (potential dim k p (u t) + ρ / 2 * ‖v t‖ ^ 2 - ⟪b t, u t⟫ =
      (potential dim k p u₀ + ρ / 2 * ‖v₀‖ ^ 2 - ⟪b 0, u₀⟫) -
        ∫ r in (0 : ℝ)..t, ⟪db r, u r⟫) := by
  have h := (p.trajectory ((bonds dim k).operator hD univ) hρ sol).work_balance hb hd ht
  unfold total at h
  rw [sol.1, sol.2.1, (bonds dim k).energy hD univ p (u t), (bonds dim k).energy hD univ p u₀] at h
  exact ⟨pairing dim k hD p, h⟩

#print axioms balance

end NonLocalLib.Application.P19.Cohesive

end
