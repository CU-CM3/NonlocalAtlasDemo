module

public import NonLocalLib.Application.H5NoiseShiftCriterion
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5, taylor estimates at a frozen state
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {m₁ m₂ : Measure (X × ℝ)} [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    {u : X × ℝ → ℝ} {φ ψ : Phase X}
open Metric

variable {z₁ w : X × ℝ}
open scoped ContDiff

theorem taylor_base {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {B : ℝ} (hd : Differentiable ℝ (fderiv ℝ φ))
    (hφ : Differentiable ℝ φ) (hB : 0 ≤ B)
    (hb : ∀ y, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ B) : ∀ x w : E,
    |φ (x+w)-φ x-fderiv ℝ φ x w| ≤ B*‖w‖^2 := by
  intro x w
  have hh (y : E) (hy : y ∈ closedBall x ‖w‖) :
      ‖fderiv ℝ φ y - fderiv ℝ φ x‖ ≤ B*‖w‖ := by
    rw [mem_closedBall,dist_eq_norm] at hy
    exact ((convex_univ : Convex ℝ (univ : Set E)).norm_image_sub_le_of_norm_fderiv_le (𝕜:=ℝ)
      (f:=fderiv ℝ φ) (fun p _ => hd p) (fun p _ => hb p)
      (mem_univ x) (mem_univ y)).trans (mul_le_mul_of_nonneg_left hy hB)
  have hv := (convex_closedBall x ‖w‖).norm_image_sub_le_of_norm_fderiv_le'
    (𝕜:=ℝ) (f:=φ) (φ:=fderiv ℝ φ x)
    (fun p _ => hφ p) hh
    (mem_closedBall_self (norm_nonneg w)) (show x+w ∈ closedBall x ‖w‖ by
      simp only [mem_closedBall,dist_eq_norm,add_sub_cancel_left,le_refl])
  rw [add_sub_cancel_left,Real.norm_eq_abs,mul_assoc,← pow_two] at hv
  exact hv

omit [NormedSpace ℝ X] [BorelSpace X] [MeasurableSpace X] [ProperSpace X] in
theorem bounded_support {Y : Type*} [NormedAddCommGroup Y] {f : X × ℝ → Y}
    (h : HasCompactSupport f) (hc : Continuous f) :
    ∃ M ≥ (0:ℝ), ∀ x, ‖f x‖ ≤ M := by
  obtain ⟨M,hM⟩ := h.isCompact.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max M 0, le_max_right _ _,?_⟩
  intro x
  by_cases hx : x ∈ tsupport f
  · exact (hM _ hx).trans (le_max_left ..)
  rw [image_eq_zero_of_notMem_tsupport hx,norm_zero]
  exact le_max_right _ _

omit [BorelSpace X] [MeasurableSpace X] [ProperSpace X] in
theorem Test2.smooth_gradient (hφ : Test2 φ) : ContDiff ℝ 1 (fderiv ℝ φ) := by
  exact hφ.1.fderiv_right (m:=1) (by norm_num)

omit [BorelSpace X] [MeasurableSpace X] [ProperSpace X] in
theorem Test2.bound_hessian (hφ : Test2 φ) :
    ∃ B ≥ (0:ℝ), ∀ y, ‖fderiv ℝ (fderiv ℝ φ) y‖ ≤ B := by
  apply bounded_support (f:=fderiv ℝ (fderiv ℝ φ))
  · exact (HasCompactSupport.fderiv ℝ (HasCompactSupport.fderiv ℝ hφ.2))
  · exact hφ.smooth_gradient.continuous_fderiv one_ne_zero

omit [BorelSpace X] [MeasurableSpace X] [ProperSpace X] in
theorem Test2.support (hφ : Test2 φ) : ∃ R ≥ (1:ℝ), ∀ x, R < ‖x‖ →
    φ x = 0 ∧ fderiv ℝ φ x = 0 := by
  obtain ⟨r,hr⟩ := (hφ.2.isCompact.union (hφ.2.fderiv ℝ).isCompact).isBounded.subset_closedBall 0
  refine ⟨max 1 r,le_max_left _ _,?_⟩
  intro x hx
  have h0 : x ∉ closedBall (0:X × ℝ) r := by
    rw [mem_closedBall,dist_zero_right]
    exact not_le.mpr ((le_max_right _ _).trans_lt hx)
  exact ⟨image_eq_zero_of_notMem_tsupport (fun h => h0 (hr (Or.inl h))),
    image_eq_zero_of_notMem_tsupport (fun h => h0 (hr (Or.inr h)))⟩

#print axioms taylor_base
#print axioms bounded_support
#print axioms Test2.smooth_gradient
#print axioms Test2.bound_hessian
#print axioms Test2.support

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {W : Frozen X} {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ} {e : Axes H n}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {m₁ m₂ : Measure (X × ℝ)} [IsProbabilityMeasure m₁] [IsProbabilityMeasure m₂]
    {u : X × ℝ → ℝ} {φ ψ : Phase X}
open Metric

variable {z₁ w : X × ℝ}
open scoped ContDiff

omit [BorelSpace X] [ProperSpace X] [CompleteSpace H] in
theorem LipschitzNoise.velocity (h : LipschitzNoise ν π v σ q C)
    (hπ : ∀ x, ‖x‖ ≤ ‖π x‖) :
    Continuous v := by
  apply LipschitzWith.continuous (K:=⟨C,h.positive⟩)
  exact lipschitzWith_iff_norm_sub_le.mpr fun x y => (hπ _).trans (h.drift x y)

#print axioms LipschitzNoise.velocity

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

def Frozen.increment (W : Frozen X) (r : ℝ≥0) (x : X × ℝ) :=
  (W.step r x).map (fun y => y + -x)

omit [ProperSpace X] in
theorem Frozen.inc_prob (W : Frozen X) (r : ℝ≥0) (x : X × ℝ) :
    IsProbabilityMeasure (W.increment r x) := by
  have := W.prob r r.2 x
  exact (Measure.isProbabilityMeasure_map_iff (measurable_id.add_const _).aemeasurable).mpr this

omit [ProperSpace X] in
theorem Frozen.inc_char (W : Frozen X) (r : ℝ≥0) (x : X × ℝ)
    (ξ : StrongDual ℝ (X × ℝ)) :
    charFunDual (W.increment r x) ξ = Complex.exp ((r:ℂ)*W.symbol x ξ) := by
  have := W.prob r r.2 x
  rw [increment,charFunDual_map_add_const,W.exponent r r.2,map_neg,Complex.ofReal_neg,
    ← Complex.exp_add,← Complex.exp_add]
  congr 1
  ring

theorem Frozen.inc_add (W : Frozen X) (r h : ℝ≥0) (x : X × ℝ) :
    W.increment (h+r) x = (W.increment h x) ∗ (W.increment r x) := by
  have := W.inc_prob (h+r) x
  have := W.inc_prob h x
  have := W.inc_prob r x
  apply Measure.ext_of_charFunDual
  funext ξ
  rw [charFunDual_conv,inc_char,inc_char,inc_char,← Complex.exp_add]
  push_cast
  rw [add_mul]

theorem Frozen.inc_zero (W : Frozen X) (x : X × ℝ) :
    W.increment 0 x = Measure.dirac 0 := by
  have := W.inc_prob 0 x
  apply Measure.ext_of_charFunDual
  funext ξ
  simp [inc_char,charFunDual_dirac]

omit [ProperSpace X] in
theorem Frozen.inc_eval (W : Frozen X) (r : ℝ≥0) (x : X × ℝ)
    {f : X × ℝ → ℝ} (hf : Measurable f) :
    (∫ w, f (x+w) ∂W.increment r x) = ∫ y, f y ∂W.step r x := by
  rw [increment,integral_map (by fun_prop)
    (show Measurable (fun w => f (x+w)) from by fun_prop).aestronglyMeasurable]
  simp [add_comm x]

#print axioms Frozen.inc_prob
#print axioms Frozen.inc_char
#print axioms Frozen.inc_add
#print axioms Frozen.inc_zero
#print axioms Frozen.inc_eval

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

def slideAvg (m : Measure (X × ℝ)) (g : X × ℝ → ℝ) (x : X × ℝ) :=
  ∫ w, g (x+w) ∂m

variable {α β : Measure (X × ℝ)} [IsProbabilityMeasure α] [IsProbabilityMeasure β]
    {f : X × ℝ → ℝ}

omit [NormedSpace ℝ X] [BorelSpace X] [ProperSpace X] in
theorem slideAvg_cap (α : Measure (X × ℝ)) [IsProbabilityMeasure α] (hb : ∀ x, |f x| ≤ B)
    (x : X × ℝ) : |slideAvg α f x| ≤ B := int_cap (fun _ => hb _)

omit [NormedSpace ℝ X] in
theorem slideAvg_meas (α : Measure (X × ℝ)) [IsProbabilityMeasure α]
    (hf : Measurable f) : Measurable (slideAvg α f) :=
  ((hf.comp (measurable_fst.add measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν:=α)).measurable

omit [NormedSpace ℝ X] in
theorem slideAvg_conv (hf : Measurable f) (hb : ∀ y, |f y| ≤ B)
    (x : X × ℝ) : slideAvg (α ∗ β) f x = slideAvg α (slideAvg β f) x := by
  have hi : Integrable (fun y => f (x+y)) (α ∗ β) :=
    int_bounded (hf.comp (measurable_id.const_add _)) (fun _ => hb _)
  rw [slideAvg,integral_conv hi]
  simp only [slideAvg,add_assoc]

omit [NormedSpace ℝ X] in
theorem slideAvg_swap (hf : Measurable f) (hb : ∀ y, |f y| ≤ B)
    (x : X × ℝ) : slideAvg α (slideAvg β f) x = slideAvg β (slideAvg α f) x := by
  rw [← slideAvg_conv hf hb,← slideAvg_conv hf hb,Measure.conv_comm]

#print axioms slideAvg_cap
#print axioms slideAvg_meas
#print axioms slideAvg_conv
#print axioms slideAvg_swap

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

omit [BorelSpace X] [ProperSpace X] in
theorem Frozen.grid_meas (W : Frozen X) (h : ℝ≥0) (n : ℕ) :
    Measurable (fun x => W.grid h x n) := by
  induction n with
  | zero => exact Measure.measurable_dirac
  | succ n ih => exact (Measure.measurable_bind' (W.meas h h.2)).comp ih

omit [BorelSpace X] [ProperSpace X] in
theorem Frozen.grid_first (W : Frozen X) (h : ℝ≥0) (x : X × ℝ) (n : ℕ) :
    W.grid h x (n+1) = (W.step h x).bind (fun y => W.grid h y n) := by
  have hm := W.meas h h.2
  induction n with
  | zero => simp [grid,Measure.dirac_bind hm,Measure.bind_dirac]
  | succ n ih =>
    rw [grid,ih,Measure.bind_bind]
    · rfl
    · exact (W.grid_meas h n).aemeasurable
    · exact hm.aemeasurable

def chainValue (W : Frozen X) (h : ℝ≥0) (n : ℕ) (g : Phase X) (x : X × ℝ) :=
  ∫ y, g y ∂W.grid h x n

omit [ProperSpace X] in
theorem chain_meas (W : Frozen X) (h : ℝ≥0) (n : ℕ) (g : Phase X) :
    Measurable (chainValue W h n g) :=
  meas_avg (W.grid_meas h n) (map_continuous g).measurable

omit [ProperSpace X] in
theorem chain_next (W : Frozen X) (h : ℝ≥0) (n : ℕ) (g : Phase X) (x : X × ℝ) :
    chainValue W h (n+1) g x = ∫ y, chainValue W h n g y ∂W.step h x := by
  have := W.prob h h.2 x
  rw [chainValue,W.grid_first]
  exact mix_integral (W.grid_meas h n) (fun y => W.grid_prob h.2 y n)
    (map_continuous g).measurable (phase_le g)

#print axioms Frozen.grid_meas
#print axioms Frozen.grid_first
#print axioms chain_meas
#print axioms chain_next

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

variable {α β : Measure (X × ℝ)} [IsProbabilityMeasure α] [IsProbabilityMeasure β]

omit [NormedSpace ℝ X] [ProperSpace X] in
theorem average_continuous (α : Measure (X × ℝ)) [IsProbabilityMeasure α] :
    Continuous (fun g : Phase X => ∫ x, g x ∂α) := by
  apply LipschitzWith.continuous (K:=1)
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro f g
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul]
  exact avg_sub_bound (avg_finite (map_continuous f).measurable (phase_le f))
    (avg_finite (map_continuous g).measurable (phase_le g)) (phase_le (f-g))

theorem phase_closure (h : ∀ g : Phase X, SmoothTest g →
    |(∫ x, g x ∂α) - ∫ x, g x ∂β| ≤ C*‖g‖) (g : Phase X) :
    |(∫ x, g x ∂α) - ∫ x, g x ∂β| ≤ C*‖g‖ := by
  have hs := isClosed_le ((average_continuous α).sub (average_continuous β)).abs
    (continuous_norm.const_mul C)
  exact closure_minimal (fun x hx => h x hx) hs ((smooth_dense X) g)

#print axioms average_continuous
#print axioms phase_closure

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

variable {Y₀ : U → X × ℝ}

/-- The first two estimates are in coordinates. The actual increment
is tested without a change of its state space. -/
structure ProjectedMoment (ρ : Measure U) (π : X × ℝ →L[ℝ] H)
    (Y : U → X × ℝ) (D B : ℝ) : Prop where
  meas : Measurable Y
  sq : MemLp (fun w => π (Y w)) 2 ρ
  mean : ‖∫ w, π (Y w) ∂ρ‖ ≤ D
  bound : (∫ w, ‖π (Y w)‖^2 ∂ρ) ≤ B

omit [CompleteSpace H] [IsProbabilityMeasure ρ] in
theorem ProjectedMoment.plain (hm : ProjectedMoment ρ π Y₀ D B)
    (hπ : ∀ x, ‖x‖ ≤ ‖π x‖) : MemLp Y₀ 2 ρ :=
  hm.sq.mono hm.meas.aestronglyMeasurable (Eventually.of_forall fun _ => hπ _)

omit [IsProbabilityMeasure ρ] in
theorem ProjectedMoment.linear (hm : ProjectedMoment ρ π Y₀ D B)
    [IsFiniteMeasure ρ] (hπ : ∀ x, ‖x‖ ≤ ‖π x‖) (ℓ : StrongDual ℝ (X × ℝ)) :
    |∫ w, ℓ (Y₀ w) ∂ρ| ≤ ‖ℓ‖ * D := by
  have hi := (hm.plain hπ).integrable (by norm_num)
  rw [ℓ.integral_comp_comm hi,← Real.norm_eq_abs]
  refine (ℓ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ((hπ _).trans ?_) (norm_nonneg _))
  rw [← π.integral_comp_comm hi]
  exact hm.mean

theorem CommonNoise.projected (hk : CommonNoise ρ ν k v σ q h)
    (hl : LipschitzNoise ν π v σ q C) (e : Axes H n) (hh : (h:ℝ) ≤ 1)
    (x : X × ℝ) :
    ProjectedMoment ρ π (k x) (h*‖π (v x)‖)
      (h*(‖π (v x)‖^2 + singleCost π ν σ q x)) := by
  obtain ⟨hm,he,hv⟩ := hk.single_second hl e h.coe_nonneg x
  have hs : MemLp (fun w => π (k x w)) 2 ρ := by
    have h' := hm.add (memLp_const ((h:ℝ) • π (v x)))
    simpa [Pi.add_def,centeredBlock] using h'
  refine ⟨hk.eval x,hs,?_,?_⟩
  · simp only [centeredBlock] at he
    rw [integral_sub (hs.integrable (by norm_num)) (integrable_const _),
      integral_const,probReal_univ,one_smul,sub_eq_zero] at he
    rw [he,norm_smul,Real.norm_of_nonneg h.coe_nonneg]
  have ht := shift_sq_mean hm ((h:ℝ) • π (v x))
  rw [he,hv,inner_zero_right,mul_zero,add_zero,norm_smul,Real.norm_of_nonneg h.coe_nonneg,
    mul_pow] at ht
  simp only [centeredBlock,add_sub_cancel] at ht
  rw [ht,mul_add]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (pow_le_of_le_one h.coe_nonneg hh
    (by decide : 2 ≠ 0)) (sq_nonneg _)) _

#print axioms ProjectedMoment.plain
#print axioms ProjectedMoment.linear
#print axioms CommonNoise.projected

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

structure BlocksAt (W : Frozen X) (π : X × ℝ →L[ℝ] H) (z : X × ℝ)
    (h : ℝ≥0) (D : ℝ) (ρ : Measure U) (k : X × ℝ → U → X × ℝ) : Prop where
  law : ∀ x, ρ.map (k x) = W.increment h x
  meas : ∀ x, Measurable (k x)
  base : ProjectedMoment ρ π (k z) (h*D) (h*D)
  diff : ∀ x, ProjectedMoment ρ π (fun w => k x w-k z w)
    (h*D*‖π (x-z)‖) (h*D*‖π (x-z)‖^2)

structure RegularIncrements (U : Type*) [MeasurableSpace U] (W : Frozen X)
    (π : X × ℝ →L[ℝ] H) : Prop where
  dominates : ∀ x, ‖x‖ ≤ ‖π x‖
  estimates : ∀ z, ∃ D ≥ 1, ∀ h : ℝ≥0, (h:ℝ) ≤ 1 →
    ∃ ρ : Measure U, IsProbabilityMeasure ρ ∧ ∃ k, BlocksAt W π z h D ρ k

theorem CommonNoise.diff_moment (hk : CommonNoise ρ ν k v σ q h)
    (hl : LipschitzNoise ν π v σ q C) (hπ : ∀ x, ‖x‖ ≤ ‖π x‖)
    (e : Axes H n) (hh : (h:ℝ) ≤ 1) (hD : C ≤ D) (hd : C^2+12*C ≤ D)
    (x z : X × ℝ) : ProjectedMoment ρ π (fun w => k x w-k z w)
      (h*D*‖π (x-z)‖) (h*D*‖π (x-z)‖^2) := by
  have hp := hk.paired hl e h.coe_nonneg
  have hC := hl.positive
  refine ⟨(hk.eval x).sub (hk.eval z),hp.square x z,?_,?_⟩
  · rw [hp.mean,norm_smul,Real.norm_of_nonneg h.coe_nonneg,mul_assoc]
    exact mul_le_mul_of_nonneg_left ((hp.lip _ _).trans
      (mul_le_mul hD (hπ _) (norm_nonneg _) (hC.trans hD))) h.coe_nonneg
  refine (hp.energy x z).trans (mul_le_mul ?_
    (pow_le_pow_left₀ (norm_nonneg _) (hπ _) 2) (sq_nonneg _)
    (mul_nonneg h.coe_nonneg (hC.trans hD)))
  apply le_trans _ (mul_le_mul_of_nonneg_left hd h.coe_nonneg)
  have h2 : (h:ℝ)^2 ≤ h := pow_le_of_le_one h.coe_nonneg hh (by decide)
  linarith only [mul_le_mul_of_nonneg_right h2 (sq_nonneg C)]

theorem CommonNoise.inc_law (hk : CommonNoise ρ ν k v σ q h)
    (hw : ∀ z ξ, W.symbol z ξ = frozenPart ν (v z) (σ z) (q z) ξ) (x : X × ℝ) :
    ρ.map (k x) = W.increment h x := by
  have := W.inc_prob h x
  have := (Measure.isProbabilityMeasure_map_iff (hk.eval x).aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure ρ)
  apply Measure.ext_of_charFunDual
  funext ξ
  rw [W.inc_char,hw]
  exact hk.single x ξ

#print axioms CommonNoise.diff_moment
#print axioms CommonNoise.inc_law

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

variable (bk : BlocksAt W π z h D ρ k)
include bk

omit [CompleteSpace H] [IsProbabilityMeasure ρ] [ProperSpace X] in
theorem BlocksAt.read (x : X × ℝ) {f : X × ℝ → ℝ} (hf : Measurable f) :
    (∫ y, f y ∂W.step h x) = ∫ w, f (x+k x w) ∂ρ := by
  rw [← W.inc_eval h x hf,← bk.law,
    integral_map (bk.meas x).aemeasurable
      (show Measurable (fun w => f (x+w)) from by fun_prop).aestronglyMeasurable]

omit [CompleteSpace H] [IsProbabilityMeasure ρ] [ProperSpace X] in
theorem BlocksAt.base_read (x : X × ℝ) {f : X × ℝ → ℝ} (hf : Measurable f) :
    (∫ y, f (x+y) ∂W.increment h z) = ∫ w, f (x+k z w) ∂ρ := by
  rw [← bk.law,integral_map (bk.meas z).aemeasurable
    (show Measurable (fun w => f (x+w)) from by fun_prop).aestronglyMeasurable]

#print axioms BlocksAt.read
#print axioms BlocksAt.base_read

end NonLocalLib.Application.H5Path
