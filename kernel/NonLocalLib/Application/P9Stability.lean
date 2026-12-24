module

public import NonLocalLib.Application.P9Dynamics
public import NonLocalLib.Kernel.RadialTranslation
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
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

open NonLocalLib.Kernel.RadialDerivative

/-!
# P9 · Horizon-independent stability at unit density

The initial displacement is a restriction of a whole-space H¹
extension, in the Fourier realization of RadialTranslation.
A translation estimate for that extension controls the initial
pair energy using only the fourth moment. No constant involving
the singular second moment appears in the final bound.
-/

variable {d : ℕ} {Ω : Set (V d)}

namespace Kernel

local notation "body" => Measure.prod (volume.restrict Ω) (volume.restrict Ω)

variable (K : Kernel d)

private theorem oneEnd (u : Field 2 Ω) :
    Integrable (fun q : V d × V d => K.kernel (q.2 - q.1) * ‖u q.1‖ ^ 2) body := by
  let f (q : V d × V d) := K.kernel (q.2 - q.1) * ‖u q.1‖ ^ 2
  have m : Measurable f := (K.measurable.comp (measurable_snd.sub measurable_fst)).mul
    (((Lp.stronglyMeasurable u).measurable.comp measurable_fst).norm.pow_const (2 : ℕ))
  have i := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp (Lp.memLp u)
  have eq (x y : V d) : ‖f (x,y)‖ = f (x,y) :=
    Real.norm_of_nonneg (mul_nonneg (K.nonneg _) (sq_nonneg _))
  apply (integrable_prod_iff m.aestronglyMeasurable).mpr
  refine ⟨.of_forall fun x => (K.row (Ω := Ω) x).1.mul_const (‖u x‖ ^ 2), ?_⟩
  simp_rw [eq]
  apply (i.const_mul K.mass).mono' m.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
  refine .of_forall fun x => ?_
  rw [Real.norm_of_nonneg (integral_nonneg fun y => mul_nonneg (K.nonneg _) (sq_nonneg _))]
  dsimp only [f]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_right (K.row x).2 (sq_nonneg _)

def tested (u v : Field 2 Ω) (q : V d × V d) := ⟪v q.1, K.force u q.1 q.2⟫

private theorem testInt (u v : Field 2 Ω) : Integrable (K.tested u v) body := by
  have m := ((Lp.stronglyMeasurable v).measurable.comp measurable_fst).stronglyMeasurable.inner
    (𝕜 := ℝ) (K.measurableForce (Lp.stronglyMeasurable u).measurable).stronglyMeasurable
  have iu := K.oneEnd u
  apply ((iu.add iu.swap).add (K.oneEnd v)).mono' m.aestronglyMeasurable
  refine .of_forall fun q => ?_
  have b := (norm_inner_le_norm (𝕜 := ℝ) (v q.1) (K.force u q.1 q.2)).trans
    (mul_le_mul_of_nonneg_left (K.control u q.1 q.2) (norm_nonneg _))
  apply b.trans
  change _ ≤ K.kernel (q.2-q.1) * ‖u q.1‖^2 + K.kernel (q.1-q.2) * ‖u q.2‖^2 +
    K.kernel (q.2-q.1) * ‖v q.1‖^2
  rw [K.symmetric q.1 q.2]
  have h : ‖v q.1‖ * (‖u q.1‖ + ‖u q.2‖) ≤ ‖u q.1‖^2 + ‖u q.2‖^2 + ‖v q.1‖^2 := by
    linarith only [sq_nonneg (‖u q.1‖ - ‖v q.1‖), sq_nonneg (‖u q.2‖ - ‖v q.1‖),
      sq_nonneg ‖u q.1‖, sq_nonneg ‖u q.2‖]
  linarith only [mul_le_mul_of_nonneg_left h (K.nonneg (q.2-q.1))]

/-- Pair-energy density and its bilinear polarization. -/
def pairEnergy (u v : Field 2 Ω) (q : V d × V d) :=
  K.modulus ‖q.2-q.1‖ * ⟪q.2-q.1, u q.2 - u q.1⟫ * ⟪q.2-q.1, v q.2 - v q.1⟫

private theorem reverse (u v : Field 2 Ω) (q : V d × V d) :
    K.pairEnergy u v q = -(K.tested u v q + K.tested u v q.swap) := by
  simp only [pairEnergy, tested, force, Prod.fst_swap, Prod.snd_swap, real_inner_smul_right]
  rw [← neg_sub q.2 q.1, ← neg_sub (u q.2) (u q.1)]
  simp only [norm_neg, inner_neg_left, inner_neg_right, inner_sub_right]
  rw [real_inner_comm (v q.1), real_inner_comm (v q.2)]
  simp only [inner_sub_right]
  ring

variable {A : Field 2 Ω →L[ℝ] Field 2 Ω}
    (actA : ∀ u, ⇑(A u) =ᵐ[volume.restrict Ω] K.act Ω u)

include actA in
theorem pairing (u v : Field 2 Ω) :
    Integrable (K.pairEnergy u v) body ∧
    (∫ q, K.pairEnergy u v q ∂body) = -2 * ⟪A u,v⟫ := by
  have i := K.testInt u v
  have j : Integrable (fun q => K.tested u v q.swap) body := i.swap
  have h : (∫ q, K.tested u v q ∂body) = ⟪A u,v⟫ := by
    rw [integral_prod _ i, real_inner_comm, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [actA u, (K.square u).rows] with x hx hi
    rw [hx]
    exact integral_inner hi (v x)
  have eq : K.pairEnergy u v = -(K.tested u v + fun q => K.tested u v q.swap) :=
    funext (K.reverse u v)
  rw [eq]
  refine ⟨(i.add j).neg, ?_⟩
  simp only [Pi.neg_apply, Pi.add_apply]
  rw [integral_neg, integral_add i j, integral_prod_swap (K.tested u v), h]
  ring

include actA in
theorem selfAdjoint (u v : Field 2 Ω) : ⟪A u,v⟫ = ⟪u,A v⟫ := by
  have e : K.pairEnergy u v = K.pairEnergy v u := by
    funext q
    unfold pairEnergy
    ring
  have h := (K.pairing actA u v).2
  rw [e, (K.pairing actA v u).2, real_inner_comm u (A v)] at h
  linarith

include actA in
theorem dissipative (pos : ∀ r : ℝ, 0 ≤ r → 0 ≤ K.modulus r) (u : Field 2 Ω) :
    ⟪A u,u⟫ ≤ 0 := by
  have h : 0 ≤ ∫ q, K.pairEnergy u u q ∂body := by
    apply integral_nonneg
    intro q
    rw [pairEnergy, mul_assoc, ← sq]
    exact mul_nonneg (pos _ (norm_nonneg _)) (sq_nonneg _)
  rw [(K.pairing actA u u).2] at h
  linarith

/-- Physical density of the fourth moment (2.10). -/
def fourth (z : V d) := K.kernel z * ‖z‖^2

def weightSq (f : Data (V d)) := (2 * Real.pi * ‖f‖) ^ 2

def extensionCost (f : Data (V d)) (q : V d × V d) :=
  K.kernel (q.2 - q.1) * ‖physical f q.2 - physical f q.1‖^2

private theorem stepCost (f : Data (V d)) (z : V d) :
    Integrable (fun x => ‖physical f (x + z) - physical f x‖^2) ∧
    (∫ x, ‖physical f (x + z) - physical f x‖^2) ≤ ‖z‖^2 * weightSq f := by
  have i := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (step z f))).mp
    (Lp.memLp (step z f))
  have eq : (fun x => ‖step z f x‖^2) =ᵐ[volume]
      (fun x => ‖physical f (x + z) - physical f x‖^2) := by
    filter_upwards [step_ae z f] with x hx
    rw [hx]
    rfl
  refine ⟨i.congr eq, ?_⟩
  have n : (∫ x, ‖step z f x‖^2) = ‖step z f‖^2 := by
    rw [← real_inner_self_eq_norm_sq (step z f), L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
  rw [← integral_congr_ae eq, n]
  exact (pow_le_pow_left₀ (norm_nonneg _) (step_norm z f) 2).trans_eq (by unfold weightSq; ring)

private theorem extEstimate (h : Integrable K.fourth) (f : Data (V d)) :
    Integrable (K.extensionCost f) (volume.prod volume) ∧
    (∫ q, K.extensionCost f q ∂volume.prod volume) ≤ (∫ z, K.fourth z) * weightSq f := by
  let F := K.extensionCost f
  let g (q : V d × V d) := K.kernel q.2 * ‖physical f (q.1 + q.2) - physical f q.1‖^2
  let R (q : V d × V d) := (q.1, q.2 + q.1)
  have r : MeasurePreserving R (volume.prod volume) (volume.prod volume) :=
    measurePreserving_prod_add_right volume volume
  have eq : F ∘ R = g := by
    funext q
    dsimp only [F, R, Function.comp_apply, extensionCost, g]
    rw [add_sub_cancel_right, add_comm q.2 q.1]
  have mf : Measurable F := by
    have m := (Lp.stronglyMeasurable (physical f)).measurable
    exact (K.measurable.comp (measurable_snd.sub measurable_fst)).mul
      (((m.comp measurable_snd).sub (m.comp measurable_fst)).norm.pow_const _)
  have mg : Measurable g := eq ▸ (mf.comp r.measurable)
  have pg (x z : V d) : 0 ≤ g (x,z) := mul_nonneg (K.nonneg _) (sq_nonneg _)
  have row (z : V d) : (∫ x, g (x,z)) ≤ K.fourth z * weightSq f := by
    dsimp only [g, fourth]
    rw [integral_const_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (stepCost f z).2 (K.nonneg _)
  have ig : Integrable (fun z => ∫ x, g (x,z)) := by
    apply (h.mul_const (weightSq f)).mono' mg.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (integral_nonneg (fun x => pg x z))]
    exact row z
  have j : Integrable g (volume.prod volume) := by
    apply (integrable_prod_iff' mg.aestronglyMeasurable).mpr
    refine ⟨.of_forall fun z => (stepCost f z).1.const_mul (K.kernel z), ?_⟩
    simp_rw [Real.norm_of_nonneg (pg _ _)]
    exact ig
  have a : Integrable F (volume.prod volume) :=
    (r.integrable_comp mf.aestronglyMeasurable).mp (eq.symm ▸ j)
  refine ⟨a, ?_⟩
  have em : AEStronglyMeasurable F (Measure.map R (volume.prod volume)) := by
    rw [r.map_eq]
    exact mf.aestronglyMeasurable
  have hi := integral_map r.measurable.aemeasurable em
  rw [r.map_eq] at hi
  change (∫ q, F q ∂volume.prod volume) = ∫ q, (F ∘ R) q ∂volume.prod volume at hi
  rw [eq, integral_prod_symm g j] at hi
  exact hi.trans_le ((integral_mono ig (h.mul_const _) row).trans_eq (integral_mul_const _ _))

/-- Represent the initial datum by the restriction of a whole-space
H¹ extension in the Fourier chart, one coordinate at a time. -/
def Restricts (x : Field 2 Ω) (f : Fin d → Data (V d)) : Prop :=
  ∀ᵐ y ∂volume.restrict Ω, ∀ i, physical (f i) y = ((x y i : ℝ) : ℂ)

private theorem increments (x : Field 2 Ω) (f : Fin d → Data (V d)) (hx : Restricts x f) :
    ∀ᵐ q ∂body, K.pairEnergy x x q ≤ ∑ i, K.extensionCost (f i) q := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hx,
    Measure.quasiMeasurePreserving_snd.ae hx] with q h₁ h₂
  have eq : (∑ i, K.extensionCost (f i) q) =
      K.kernel (q.2-q.1) * ‖x q.2-x q.1‖^2 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [extensionCost, h₁ i, h₂ i, ← Complex.ofReal_sub, Complex.norm_real]
    rfl
  rw [eq, pairEnergy, mul_assoc, ← sq]
  refine (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _)).trans ?_
  have h := pow_le_pow_left₀ (abs_nonneg _)
    (abs_real_inner_le_norm (q.2-q.1) (x q.2-x q.1)) 2
  rw [sq_abs, mul_pow] at h
  unfold kernel
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)

include actA in
theorem energy (x : Field 2 Ω) (f : Fin d → Data (V d)) (hx : Restricts x f)
    (hi : Integrable K.fourth) {M : ℝ} (hm : (∫ z, K.fourth z) ≤ M) :
    -2 * ⟪A x,x⟫ ≤ M * ∑ i, weightSq (f i) := by
  have h (i : Fin d) (_ : i ∈ Finset.univ) :=
    (K.extEstimate hi (f i)).1
  have j := integrable_finsetSum Finset.univ h
  have dom : body ≤ volume.prod volume :=
    Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self
  obtain ⟨ig, eq⟩ := K.pairing actA x x
  rw [← eq]
  refine (integral_mono_ae ig (j.mono_measure dom) (K.increments x f hx)).trans ?_
  have hn : ∀ᵐ q ∂volume.prod volume, (0 : ℝ) ≤ ∑ i, K.extensionCost (f i) q :=
    .of_forall fun q => Finset.sum_nonneg fun i _ => mul_nonneg (K.nonneg _) (sq_nonneg _)
  refine (integral_mono_measure dom hn j).trans ?_
  rw [integral_finsetSum _ h, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  exact (K.extEstimate hi (f i)).2.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))

-- claim: P9-t2-6@2
/-- Revised Theorem 2.6. The displacement and velocity estimate uses a
whole-space extension norm of the initial displacement and a common
fourth moment bound M, but no operator norm depending on δ. -/
theorem stable (x y : Field 2 Ω) (f : Fin d → Data (V d)) (hx : Restricts x f)
    (pos : ∀ r : ℝ, 0 ≤ r → 0 ≤ K.modulus r)
    (hi : Integrable K.fourth) {M : ℝ} (hM : 0 ≤ M) (hm : (∫ z, K.fourth z) ≤ M)
    {T : ℝ} (hT : 0 ≤ T) {b : ℝ → Field 2 Ω} (hb : ContinuousOn b (Icc 0 T)) :
    ∃ (A : Field 2 Ω →L[ℝ] Field 2 Ω) (u v : ℝ → Field 2 Ω),
      (∀ w, ⇑(A w) =ᵐ[volume.restrict Ω] K.act Ω w) ∧
      System A 0 b x y T u v ∧ ContinuousOn (fun t => A (u t) + b t) (Icc 0 T) ∧
      (∀ z w, Mild A b x y T z w → EqOn z u (Icc 0 T) ∧ EqOn w v (Icc 0 T)) ∧
      ∀ t ∈ Icc 0 T, ‖u t‖ + ‖v t‖ ≤ 2 * Real.exp T *
        (√(‖x‖^2 + M/2 * ∑ i, weightSq (f i)) + ‖y‖ + √(squaredLoad b T)) := by
  obtain ⟨B, hB, act⟩ := K.assemble (Ω := Ω) K.square
  have ib : IntervalIntegrable b volume 0 T := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hT]
    exact hb
  obtain ⟨u, v, _, _, unique, reg, _⟩ := sharp hB x y hT ib
  obtain ⟨sys, c⟩ := reg hb
  refine ⟨B, u, v, act, sys, c, unique, ?_⟩
  apply NonLocalLib.Application.P9.uniformStability sys (K.selfAdjoint act) (K.dissipative act pos)
    hb (Real.sqrt_nonneg _)
  have hp : 0 ≤ ∑ i, weightSq (f i) := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.sq_sqrt (by positivity)]
  linarith only [K.energy act x f hx hi hm]

#print axioms stable

end Kernel

end NonLocalLib.Application.P9.Linear

end
