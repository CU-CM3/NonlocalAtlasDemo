module

public import NonLocalLib.Application.F8Barrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# F8 · Uniform interior energy estimate

A lattice comparison transfers the bound for the radial transition
profile to a local minimizer. A second pointwise estimate controls
all interactions from the unit ball, including the exterior tail.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F8Energy
open MeasureTheory Set Metric NonLocalLib.Kernel NonLocalLib.Kernel.LocalFatou
open NonLocalLib.Kernel.PhaseLimit NonLocalLib.Application.F8 NonLocalLib.Application.F8Radial NonLocalLib.Application.F8Layer
open NonLocalLib.Application.F8Barrier
open scoped ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {s ε : ℝ} {W : ℝ → ℝ} {Ω U : Set E} {u v : E → ℝ}

private theorem square (x y a b : ℝ) :
    (min x a - min y b)^2 + (max x a - max y b)^2 ≤ (x-y)^2 + (a-b)^2 := by
  rcases le_total x a with hx|hx <;> rcases le_total y b with hy|hy
  · rw [min_eq_left hx, min_eq_left hy, max_eq_right hx, max_eq_right hy]
  · rw [min_eq_left hx, min_eq_right hy, max_eq_right hx, max_eq_left hy]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · rw [min_eq_right hx, min_eq_left hy, max_eq_left hx, max_eq_right hy]
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  rw [min_eq_right hx, min_eq_right hy, max_eq_left hx, max_eq_left hy, add_comm]

private theorem pointwise (hK : ∀ z, 0 ≤ coefficient Ω s z) (u v : E → ℝ) (z : E × E) :
    density (coefficient Ω s) (u ⊓ v) z + density (coefficient Ω s) (u ⊔ v) z ≤
      density (coefficient Ω s) u z + density (coefficient Ω s) v z := by
  have h := hK z
  unfold density
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add, ← mul_add]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (square (u z.1) (u z.2) (v z.1) (v z.2)) h)

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

private theorem lattice (s ε : ℝ) (hΩ : MeasurableSet Ω) (hw : Continuous W)
    (hu : Measurable u) (hv : Measurable v) :
    J Ω s ε W (u ⊓ v) + J Ω s ε W (u ⊔ v) ≤ J Ω s ε W u + J Ω s ε W v := by
  have hd := coefficient_measurable hΩ s
  have hm : Measurable (u ⊓ v) := hu.inf hv
  have hp : pairs volume (coefficient Ω s) (u ⊓ v) + pairs volume (coefficient Ω s) (u ⊔ v)
      ≤ pairs volume (coefficient Ω s) u + pairs volume (coefficient Ω s) v := by
    unfold pairs
    rw [← lintegral_add_left (density_measurable hd hm),
      ← lintegral_add_left (density_measurable hd hu)]
    exact lintegral_mono (pointwise (coeff_nonneg Ω s) u v)
  have ht : potential (volume.restrict Ω) W (u ⊓ v) + potential (volume.restrict Ω) W (u ⊔ v)
      = potential (volume.restrict Ω) W u + potential (volume.restrict Ω) W v := by
    unfold potential
    rw [← lintegral_add_left (by exact (hw.measurable.comp hm).ennreal_ofReal),
      ← lintegral_add_left (by exact (hw.measurable.comp hu).ennreal_ofReal)]
    refine lintegral_congr fun x => ?_
    rcases le_total (u x) (v x) with h|h
    · simp [Pi.inf_apply, Pi.sup_apply, inf_eq_left.mpr h, sup_eq_right.mpr h]
    simp [Pi.inf_apply, Pi.sup_apply, inf_eq_right.mpr h, sup_eq_left.mpr h, add_comm]
  unfold J
  rw [add_add_add_comm, ← mul_add, ht]
  refine (add_le_add (mul_le_mul_right hp _) le_rfl).trans_eq ?_
  rw [mul_add, add_add_add_comm]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem coefficient_interior (h : ball (0:E) 1 ⊆ Ω) (s : ℝ)
    {z : E × E} (hz : z.1 ∈ ball (0:E) 1) :
    coefficient (ball 0 1) s z ≤ 2 * coefficient Ω s z := by
  have hn : 0 ≤ Fractional.weight (2*s) (z.1-z.2) := by unfold Fractional.weight; positivity
  refine (coeff_le _ s z).trans ?_
  rw [coefficient, ite_eq_left (h hz)]
  split <;> linarith

private theorem transfer {a b c : ℝ} (hc : -1 ≤ c) (hb : -1 ≤ b) :
    (a-b)^2 ≤ 2 * ((a-max b c)^2 + (-1-c)^2) := by
  rcases le_total b c with h|h
  · rw [max_eq_right h]
    have hl : (c-b)^2 ≤ (-1-c)^2 := by
      nlinarith [mul_nonneg (show 0 ≤ 1+b by linarith) (show 0 ≤ 1+2*c-b by linarith)]
    nlinarith [sq_nonneg ((a-c)-(c-b))]
  rw [max_eq_left h]
  nlinarith [sq_nonneg (a-b), sq_nonneg (-1-c)]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem local_pointwise (he : 0 < ε) (h : ball (0:E) 1 ⊆ Ω) (s : ℝ)
    (hb : ∀ x, u x ∈ Icc (-1:ℝ) 1) (z : E × E) :
    density (coefficient (ball 0 1) s) u z ≤
      4 * (density (coefficient Ω s) (u ⊔ ramp ε) z + density (coefficient Ω s) (ramp ε) z) := by
  by_cases hx : z.1 ∈ ball (0:E) 1
  · have ht := coefficient_interior h s hx
    rw [mem_ball, dist_zero_right] at hx
    have hK := coeff_nonneg Ω s z
    have h0 : (u ⊔ ramp ε) z.1 = u z.1 := by
      rw [Pi.sup_apply, inner he hx.le, sup_eq_left.mpr (hb z.1).1]
    unfold density
    rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← mul_add,
      ← ENNReal.ofReal_ofNat (n := 4), ← ENNReal.ofReal_mul (by norm_num),
      h0, inner he hx.le]
    apply ENNReal.ofReal_le_ofReal
    refine (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans ?_
    refine (mul_le_mul_of_nonneg_left (transfer (a := u z.1) (bound ε z.2).1 (hb z.2).1)
      (mul_nonneg (by norm_num) hK)).trans_eq ?_
    change 2 * _ * (2 * _) = 4 * (_ * ((u z.1 - max (u z.2) (ramp ε z.2))^2 + _))
    ring
  simp [density, coefficient, hx]

private theorem transfer_J (he : 0 < ε) (h : ball (0:E) 1 ⊆ Ω) (s : ℝ) (W : ℝ → ℝ)
    (hΩ : MeasurableSet Ω) (hu : Measurable u) (hb : ∀ x, u x ∈ Icc (-1:ℝ) 1) :
    original s ε W u ≤ 4 * (J Ω s ε W (u ⊔ ramp ε) + J Ω s ε W (ramp ε)) := by
  have hm : Measurable (u ⊔ ramp ε) := hu.sup (lip he).continuous.measurable
  have hp : pairs volume (coefficient (ball 0 1) s) u ≤
      4 * (pairs volume (coefficient Ω s) (u ⊔ ramp ε) + pairs volume (coefficient Ω s) (ramp ε)) := by
    unfold pairs
    rw [← lintegral_add_left (density_measurable (coefficient_measurable hΩ s) hm),
      ← lintegral_const_mul' _ _ (by norm_num)]
    exact lintegral_mono (local_pointwise he h s hb)
  have ht : potential (volume.restrict (ball 0 1)) W u ≤
      potential (volume.restrict Ω) W (u ⊔ ramp ε) := by
    unfold potential
    refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono h le_rfl) le_rfl)
    refine le_of_eq (lintegral_congr_ae ?_)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mem_ball, dist_zero_right] at hx
    rw [Pi.sup_apply, inner he hx.le, sup_eq_left.mpr (hb x).1]
  unfold original J
  rw [add_add_add_comm, ← mul_add, mul_add 4, mul_left_comm 4]
  exact add_le_add (mul_le_mul_right hp _)
    ((ht.trans le_self_add).trans (le_mul_of_one_le_left' (by norm_num)))

/-- Definition 1.1, tested on open subsets with compact closure inside
the larger ball. Representatives are chosen in the closed interval. -/
def minimizer (s ε : ℝ) (W : ℝ → ℝ) (u : E → ℝ) :=
  Measurable u ∧ (∀ x, u x ∈ Icc (-1:ℝ) 1) ∧
    ∀ U : Set E, IsOpen U → IsCompact (closure U) → closure U ⊆ ball 0 (1+2*ε) →
      J U s ε W u ≠ ∞ ∧ ∀ v : E → ℝ, Measurable v → (∀ x, v x ∈ Icc (-1:ℝ) 1) →
        EqOn v u Uᶜ → J U s ε W u ≤ J U s ε W v

private theorem compare (he : 0 < ε) (hw : Continuous W) (hu : minimizer s ε W u) :
    original s ε W u ≤ 8 * J (ball 0 (1+ε)) s ε W (ramp ε : E → ℝ) := by
  let U := ball (0:E) (1+ε)
  have hU : closure U ⊆ ball (0:E) (1+2*ε) :=
    closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have hC : IsCompact (closure U) := isBounded_ball.isCompact_closure
  obtain ⟨hm,hb,hmin⟩ := hu
  obtain ⟨hfin,H⟩ := hmin U isOpen_ball hC hU
  have hr : Measurable (ramp ε : E → ℝ) := (lip he).continuous.measurable
  have hle : J U s ε W u ≤ J U s ε W (u ⊓ ramp ε) := by
    refine H _ (hm.inf hr) (fun x => ?_) (fun x hx => ?_)
    · exact ⟨le_inf (hb x).1 (bound ε x).1, inf_le_left.trans (hb x).2⟩
    change x ∉ ball (0:E) (1+ε) at hx
    rw [mem_ball, dist_zero_right] at hx
    rw [Pi.inf_apply, outer he (le_of_not_gt hx), inf_eq_left.mpr (hb x).2]
  have hcomp : J U s ε W (u ⊔ ramp ε) ≤ J U s ε W (ramp ε) :=
    (ENNReal.add_le_add_iff_left hfin).mp ((add_le_add hle le_rfl).trans
      (lattice s ε measurableSet_ball hw hm hr))
  have h : ball (0:E) 1 ⊆ U := ball_subset_ball (by linarith)
  refine (transfer_J he h s W measurableSet_ball hm hb).trans
    ((mul_le_mul_right (add_le_add hcomp le_rfl) _).trans_eq ?_)
  rw [← two_mul, ← mul_assoc, show (4:ℝ≥0∞)*2 = 8 by norm_num]

-- claim: F8-t1-6@2
/-- Theorem 1.6, p. 482, in the small-ε regime. The constant is
independent of ε and the minimizer. The proof uses Definition 1.1,
derives a global fractional bound for the comparison profile and
contains the critical logarithmic normalization. -/
theorem uniform_energy (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (hs : 0 < s) (hs' : s < 1) (hw : Continuous W)
    (h₁ : W 1 = 0) (h₂ : W (-1) = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ Real.exp (-1) →
      ∀ u : E → ℝ, minimizer s ε W u →
        original s ε W u / ENNReal.ofReal (renormalizer s ε) ≤ ENNReal.ofReal C := by
  obtain ⟨C,hC,H⟩ := uniform E hs hs' hw h₁ h₂
  obtain ⟨_,_,H'⟩ := normalization hs hs'
  refine ⟨8*C, by positivity, ?_⟩
  intro ε he he' u hu
  have hden := (H' ε he he').2.2
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hden).ne' ENNReal.ofReal_ne_top]
  refine (compare he hw hu).trans ((mul_le_mul_right (H ε he he' _) _).trans_eq ?_)
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc]

#print axioms uniform_energy

end NonLocalLib.Application.F8Energy
