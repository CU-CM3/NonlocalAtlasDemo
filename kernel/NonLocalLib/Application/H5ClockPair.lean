module

public import NonLocalLib.Application.H5ClockFourier
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · Coupled increment estimates in a Hilbert space
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {Y : U → ℝ} {B t a : ℝ}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V} {f : V → ℝ}
    {h Q b q : ℝ}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {g : U → H} {n : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {π : E →L[ℝ] H} {k : E → U → E} {v : E → H} {e : Axes H n}
    {r C : ℝ} {m : ℕ}

/-- The characteristic exponent is that of the *difference* driven
by a common Brownian and Poisson block. The quantity bounded by C
is the diffusion and compensated jump coefficient energy. -/
structure PairedNoise (μ : Measure U) (ν : Measure V) (π : E →L[ℝ] H)
    (k : E → U → E) (v : E → H) (e : Axes H n) (h C : ℝ) : Prop where
  regular : ∀ x y, StronglyMeasurable (fun w => π (k x w-k y w))
  time : 0 ≤ h
  lip : ∀ x y, ‖v x-v y‖ ≤ C * ‖x-y‖
  noise : ∀ x y, Pulses μ (fun w => π (k x w-k y w) - h • (v x-v y)) ν e h (C*‖x-y‖^2)

omit [CompleteSpace H] in
theorem PairedNoise.square (hk : PairedNoise μ ν π k v e h C) (x y : E) :
    MemLp (fun w => π (k x w - k y w)) 2 μ := by
  have hi := ((hk.noise x y).squares ((hk.regular x y).sub stronglyMeasurable_const)).1
  have ha : MemLp ((fun w => π (k x w-k y w) - h • (v x-v y)) +
      (fun _ => h • (v x-v y))) 2 μ := hi.add (memLp_const _)
  simpa [Pi.add_def] using ha

theorem PairedNoise.mean (hk : PairedNoise μ ν π k v e h C) (x y : E) :
    (∫ w, π (k x w-k y w) ∂μ) = h • (v x - v y) := by
  have hi := (hk.square x y).integrable (by norm_num)
  have he := (hk.noise x y).mean ((hk.regular x y).sub stronglyMeasurable_const)
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul,sub_eq_zero] at he
  exact he

theorem PairedNoise.energy (hk : PairedNoise μ ν π k v e h C) (x y : E) :
    (∫ w, ‖π (k x w-k y w)‖^2 ∂μ) ≤ (h^2*C^2+12*h*C) * ‖x-y‖^2 := by
  have hi := (hk.noise x y).squares ((hk.regular x y).sub stronglyMeasurable_const)
  have hz := (hk.noise x y).mean ((hk.regular x y).sub stronglyMeasurable_const)
  have he := shift_sq_mean hi.1 (h • (v x-v y))
  simp only [add_sub_cancel,hz,inner_zero_right,mul_zero,add_zero,norm_smul,
    Real.norm_of_nonneg hk.time,mul_pow] at he
  have hl := pow_le_pow_left₀ (norm_nonneg _) (hk.lip x y) 2
  rw [mul_pow] at hl
  linarith only [he,hi.2,mul_le_mul_of_nonneg_left hl (sq_nonneg h)]

#print axioms PairedNoise.square
#print axioms PairedNoise.mean
#print axioms PairedNoise.energy

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {Y : U → ℝ} {B t a : ℝ}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V} {f : V → ℝ}
    {h Q b q : ℝ}

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {g : U → H} {n : ℕ}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {π : E →L[ℝ] H} {k : E → U → E} {v : E → H} {e : Axes H n}
    {r C : ℝ} {m : ℕ}

def meshCoefficient (r C : ℝ) := r^2*C^2+12*r*C

theorem mesh_coefficient_nonneg (hr : 0 ≤ r) (hC : 0 ≤ C) : 0 ≤ meshCoefficient r C :=
  by unfold meshCoefficient; positivity

theorem mesh_coefficient_bound (hr : 0 ≤ r) (hC : 0 ≤ C) (hm : 0 < m) :
    r/m*C ≤ meshCoefficient r C / m ∧
    (r/m)^2*C^2+12*(r/m)*C ≤ meshCoefficient r C / m := by
  have hm' : 0 < (m:ℝ) := by positivity
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  unfold meshCoefficient
  constructor
  · field_simp
    nlinarith [sq_nonneg (r*C)]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hm₁ (by positivity : 0 ≤ r^2*C^2)]

theorem PairedNoise.block (hk : PairedNoise μ ν π k v e (r/m) C)
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hm : 0 < m) :
    BlockMoments π k μ (meshCoefficient r C / m) := by
  obtain ⟨h₁,h₂⟩ := mesh_coefficient_bound hr hC hm
  refine ⟨hk.square,?_,?_⟩
  · intro x y
    rw [hk.mean,norm_smul,Real.norm_of_nonneg hk.time]
    apply (mul_le_mul_of_nonneg_left (hk.lip x y) hk.time).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _)
  intro x y
  exact (hk.energy x y).trans (mul_le_mul_of_nonneg_right h₂ (sq_nonneg _))

#print axioms mesh_coefficient_nonneg
#print axioms mesh_coefficient_bound
#print axioms PairedNoise.block

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} [IsProbabilityMeasure μ] {ν : Measure V}
    {n p : ℕ} {π : E →L[ℝ] H} {e : Axes H n}
    {k : E → U → E} {v : E → E} {σ : E → Fin p → E} {q : E → V → E}
    {h C : ℝ}

def varForm (s : Fin p → E) (ξ : StrongDual ℝ E) : ℝ :=
  ∑ j, (ξ (s j))^2

def frozenPart (ν : Measure V) (v : E) (σ : Fin p → E) (q : V → E)
    (ξ : StrongDual ℝ E) : ℂ :=
  freq ξ v - ((varForm σ ξ/2:ℝ):ℂ) + ∫ a, expRemainder ξ (q a) ∂ν

/-- At deterministic coefficients a Brownian vector and a compensated
Poisson random measure give this characteristic functional. Only the
individual laws and those of differences on the same block are used. -/
def IncrementLaw (μ : Measure U) (ν : Measure V) (Y : U → E) (v : E)
    (σ : Fin p → E) (q : V → E) (h : ℝ) : Prop :=
  ∀ ξ, charFunDual (μ.map Y) ξ = Complex.exp ((h:ℂ) * frozenPart ν v σ q ξ)

structure CommonNoise (μ : Measure U) (ν : Measure V) (k : E → U → E)
    (v : E → E) (σ : E → Fin p → E) (q : E → V → E) (h : ℝ) : Prop where
  jointly : Measurable (Function.uncurry k)
  single : ∀ x, IncrementLaw μ ν (k x) (v x) (σ x) (q x) h
  coupled : ∀ x y, IncrementLaw μ ν (k x - k y) (v x - v y) (σ x - σ y) (q x - q y) h

structure LipschitzNoise (ν : Measure V) (π : E →L[ℝ] H)
    (v : E → E) (σ : E → Fin p → E) (q : E → V → E) (C : ℝ) : Prop where
  positive : 0 ≤ C
  drift : ∀ x y, ‖π (v x - v y)‖ ≤ C * ‖x-y‖
  measurable : ∀ x, Measurable (q x)
  square : ∀ x, Integrable (fun a => ‖q x a‖^2) ν
  energy : ∀ x y, (∑ j, ‖π (σ x j - σ y j)‖^2) +
    (∫ a, ‖π (q x a - q y a)‖^2 ∂ν) ≤ C * ‖x-y‖^2

omit [BorelSpace E] [SecondCountableTopology E]
    [IsProbabilityMeasure μ] in
theorem CommonNoise.eval (hk : CommonNoise μ ν k v σ q h) (x : E) : Measurable (k x) :=
  hk.jointly.comp (measurable_const.prodMk measurable_id)

omit [CompleteSpace H] in
theorem LipschitzNoise.difference (hl : LipschitzNoise ν π v σ q C) (x y : E) :
    Integrable (fun a => ‖(q x-q y) a‖^2) ν := by
  refine (((hl.square x).add (hl.square y)).const_mul 2).mono' ?_ ?_
  · exact (((hl.measurable x).sub (hl.measurable y)).norm.pow_const _).aestronglyMeasurable
  refine Eventually.of_forall fun a => ?_
  simp only [Pi.sub_apply,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg ‖q x a - q y a‖),Pi.add_apply]
  have ht := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (q x a) (q y a)) 2
  nlinarith only [ht, sq_nonneg (‖q x a‖-‖q y a‖)]

#print axioms CommonNoise.eval
#print axioms LipschitzNoise.difference

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} [IsProbabilityMeasure μ] {ν : Measure V}
    {n p : ℕ} {π : E →L[ℝ] H} {e : Axes H n}
    {k : E → U → E} {v : E → E} {σ : E → Fin p → E} {q : E → V → E}
    {h C : ℝ}
variable {Y : U → E} {b : E} {s : Fin p → E} {f : V → E}

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem scale_eval (ξ : StrongDual ℝ E) (t : ℝ) (x : E) : (t • ξ) x = t * ξ x := rfl

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem varForm_scale (s : Fin p → E) (ξ : StrongDual ℝ E) (t : ℝ) :
    varForm s (t • ξ) = varForm s ξ * t^2 := by
  unfold varForm
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  simp only [scale_eval]
  ring

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem frozen_scale (ν : Measure V) (b : E) (s : Fin p → E) (f : V → E)
    (ξ : StrongDual ℝ E) (h t : ℝ) :
    (h:ℂ) * frozenPart ν b s f (t • ξ) - (((t*(h*ξ b):ℝ):ℂ)*Complex.I) =
      centeredExponent h (varForm s ξ) ν (fun a => ξ (f a)) t := by
  unfold frozenPart centeredExponent
  have he : (∫ a, expRemainder (t • ξ) (f a) ∂ν) = jumpExponent ν (fun a => ξ (f a)) t := by
    simp only [expRemainder,freq_eq,scale_eval,jumpExponent,wave]
  rw [he,varForm_scale,freq_eq,scale_eval]
  push_cast
  ring

omit [IsProbabilityMeasure μ] [SecondCountableTopology E] in
theorem IncrementLaw.scalar (hY : IncrementLaw μ ν Y b s f h) (hm : Measurable Y)
    (hh : 0 ≤ h) (ξ : StrongDual ℝ E)
    (hi : Integrable (fun a => ξ (f a)^2) ν) :
    Projection μ (fun w => ξ (Y w) - h*ξ b) ν (fun a => ξ (f a)) h (varForm s ξ) := by
  refine ⟨hh,Finset.sum_nonneg (fun _ _ => sq_nonneg _),hi,?_⟩
  intro t
  have hs := hY (t • ξ)
  rw [charFunDual_apply,integral_map hm.aemeasurable (by fun_prop)] at hs
  rw [← frozen_scale,Complex.exp_sub,← hs,← integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall fun w => by
    simp only [wave,scale_eval]
    rw [← Complex.exp_sub]
    push_cast
    congr 1
    ring

#print axioms scale_eval
#print axioms varForm_scale
#print axioms frozen_scale
#print axioms IncrementLaw.scalar

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} [IsProbabilityMeasure μ] {ν : Measure V}
    {n p : ℕ} {π : E →L[ℝ] H} {e : Axes H n}
    {k : E → U → E} {v : E → E} {σ : E → Fin p → E} {q : E → V → E}
    {h C : ℝ}
variable {Y : U → E} {b : E} {s : Fin p → E} {f : V → E}

omit [CompleteSpace H] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem Axes.gaussian (e : Axes H n) (π : E →L[ℝ] H) (s : Fin p → E) :
    (∑ i, varForm s ((e.atIndex i).comp π)) = ∑ j, ‖π (s j)‖^2 := by
  unfold varForm
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => (e.parseval _).symm

omit [SecondCountableTopology E] in
theorem mapped_square (hm : Measurable f) (hi : Integrable (fun a => ‖f a‖^2) ν)
    (ξ : StrongDual ℝ E) : Integrable (fun a => ξ (f a)^2) ν := by
  apply (hi.const_mul (‖ξ‖^2)).mono' (((ξ.continuous.measurable.comp hm).pow_const 2).aestronglyMeasurable)
  apply Eventually.of_forall
  intro a
  rw [Real.norm_of_nonneg (sq_nonneg _),← mul_pow,← sq_abs,← Real.norm_eq_abs]
  exact pow_le_pow_left₀ (norm_nonneg _) (ξ.le_opNorm _) 2

omit [CompleteSpace H] [SecondCountableTopology E] in
theorem Axes.jumps (e : Axes H n) (π : E →L[ℝ] H)
    (hm : Measurable f) (hi : Integrable (fun a => ‖f a‖^2) ν) :
    (∑ i, ∫ a, ((e.atIndex i).comp π) (f a)^2 ∂ν) = ∫ a, ‖π (f a)‖^2 ∂ν := by
  rw [← integral_finsetSum _ (fun i _ => mapped_square hm hi ((e.atIndex i).comp π))]
  exact integral_congr_ae (Eventually.of_forall fun _ => (e.parseval _).symm)

#print axioms Axes.gaussian
#print axioms mapped_square
#print axioms Axes.jumps

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} [IsProbabilityMeasure μ] {ν : Measure V}
    {n p : ℕ} {π : E →L[ℝ] H} {e : Axes H n}
    {k : E → U → E} {v : E → E} {σ : E → Fin p → E} {q : E → V → E}
    {h C : ℝ}
variable {Y : U → E} {b : E} {s : Fin p → E} {f : V → E}

omit [CompleteSpace H] [IsProbabilityMeasure μ] [SecondCountableTopology E] in
theorem IncrementLaw.pulses (hY : IncrementLaw μ ν Y b s f h) (hm : Measurable Y)
    (hh : 0 ≤ h) (hf : Measurable f) (hi : Integrable (fun a => ‖f a‖^2) ν)
    (π : E →L[ℝ] H) (e : Axes H n) {Q : ℝ}
    (he : (∑ j, ‖π (s j)‖^2) + (∫ a, ‖π (f a)‖^2 ∂ν) ≤ Q) :
    Pulses μ (fun w => π (Y w) - h • π b) ν e h Q := by
  have hq := (add_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    (integral_nonneg fun _ => sq_nonneg _)).trans he
  let ξ := fun i => (e.atIndex i).comp π
  refine ⟨hh,hq,fun i a => ξ i (f a),fun i => varForm s (ξ i),?_,?_⟩
  · intro i
    have hp := hY.scalar hm hh (ξ i) (mapped_square hf hi _)
    simp only [map_sub,map_smul,smul_eq_mul]
    exact hp
  rw [Finset.sum_add_distrib,e.gaussian,e.jumps π hf hi]
  exact he

omit [CompleteSpace H] [IsProbabilityMeasure μ] in
theorem CommonNoise.paired (hk : CommonNoise μ ν k v σ q h)
    (hl : LipschitzNoise ν π v σ q C) (e : Axes H n) (hh : 0 ≤ h) :
    PairedNoise μ ν π k (fun x => π (v x)) e h C := by
  refine ⟨?_,hh,?_,?_⟩
  · intro x y
    exact π.continuous.comp_stronglyMeasurable
      (((hk.eval x).sub (hk.eval y)).stronglyMeasurable)
  · intro x y
    rw [← map_sub]
    exact hl.drift x y
  intro x y
  rw [← map_sub]
  exact (hk.coupled x y).pulses ((hk.eval x).sub (hk.eval y)) hh
    ((hl.measurable x).sub (hl.measurable y)) (hl.difference x y) π e (hl.energy x y)

#print axioms IncrementLaw.pulses
#print axioms CommonNoise.paired

end NonLocalLib.Application.H5Path
