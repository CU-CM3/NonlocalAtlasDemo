module

public import NonLocalLib.Application.H5ClockCompensation
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5 · Finite second moments for small increments
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {U : Type*} [mU : MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {L δ v : ℝ} {f : U → H} {d : H}

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
theorem shift_sq_int (h : MemLp f 2 μ) (d : H) :
    Integrable (fun w => ‖d + f w‖ ^ 2) μ := by
  have hi : MemLp (fun w => d + f w) 2 μ := (memLp_const d).add h
  exact (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi

theorem shift_sq_mean (h : MemLp f 2 μ) (d : H) :
    ∫ w, ‖d + f w‖ ^ 2 ∂μ =
      ‖d‖^2 + 2 * inner ℝ d (∫ w, f w ∂μ) + ∫ w, ‖f w‖^2 ∂μ := by
  have hi := h.integrable (by norm_num)
  have hs := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hc : Integrable (fun w => 2 * inner ℝ d (f w)) μ :=
    (hi.const_inner (𝕜:=ℝ) d).const_mul _
  have hu : Integrable (fun w => ‖d‖^2 + 2 * inner ℝ d (f w)) μ :=
    (integrable_const _).add hc
  simp_rw [norm_add_sq_real]
  rw [integral_add hu hs,integral_add (integrable_const _) hc,integral_const,
    probReal_univ,one_smul,integral_const_mul,integral_inner hi]

theorem shift_sq_control (h : MemLp f 2 μ) (hL : 0 ≤ L)
    (hd : ‖∫ w, f w ∂μ‖ ≤ L * v) (hs : ∫ w, ‖f w‖^2 ∂μ ≤ L * v^2)
    (hv : v^2 ≤ 2*(‖d‖^2+δ^2)) :
    ∫ w, ‖d+f w‖^2 ∂μ ≤ (1+5*L)*‖d‖^2 + 5*L*δ^2 := by
  rw [shift_sq_mean h]
  have he := (le_abs_self _).trans ((abs_real_inner_le_norm d (∫ w, f w ∂μ)).trans
    (mul_le_mul_of_nonneg_left hd (norm_nonneg _)))
  have hh : 2 * (‖d‖*v) + v^2 ≤ 5 * (‖d‖^2+δ^2) := by
    nlinarith only [hv,sq_nonneg (‖d‖-v),sq_nonneg δ]
  linarith only [hs,he,mul_le_mul_of_nonneg_left hh hL]

#print axioms shift_sq_int
#print axioms shift_sq_mean
#print axioms shift_sq_control

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {U : Type*} [mU : MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {L δ v : ℝ} {f : U → H} {d : H}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {π : E →L[ℝ] H} {x y e : E} {k : E → U → E}

def score (π : E →L[ℝ] H) (x : E) := min 1 (‖π x‖^2)

def adjust (k : E → U → E) (δ : ℝ) (x y e : E) (w : U) : E :=
  if ‖x-y-e‖ ≤ δ then e + (k x w - k y w) else 0

structure BlockMoments (π : E →L[ℝ] H) (k : E → U → E) (μ : Measure U) (L : ℝ) : Prop where
  square : ∀ x y, MemLp (fun w => π (k x w-k y w)) 2 μ
  mean : ∀ x y, ‖∫ w, π (k x w-k y w) ∂μ‖ ≤ L * ‖x-y‖
  bound : ∀ x y, ∫ w, ‖π (k x w-k y w)‖^2 ∂μ ≤ L * ‖x-y‖^2

omit [CompleteSpace H] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] in
theorem score_bounds (π : E →L[ℝ] H) (x : E) : 0 ≤ score π x ∧ score π x ≤ 1 :=
  ⟨le_min zero_le_one (sq_nonneg _),min_le_left ..⟩

omit [CompleteSpace H] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] in
theorem near_sq (hπ : ∀ v, ‖v‖ ≤ ‖π v‖) (h : ‖x-y-e‖ ≤ δ) :
    ‖x-y‖^2 ≤ 2*(‖π e‖^2+δ^2) := by
  have hk : ‖x-y‖ ≤ ‖π e‖ + δ := by
    have hh := norm_sub_le (x-y-e) (-e)
    rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hh
    exact hh.trans (by linarith [hπ e])
  have hr := pow_le_pow_left₀ (norm_nonneg _) hk 2
  nlinarith only [hr,sq_nonneg (‖π e‖-δ)]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem BlockMoments.step (h : BlockMoments π k μ L)
    (hπ : ∀ v, ‖v‖ ≤ ‖π v‖) (hL : 0 ≤ L) (δ : ℝ) (x y e : E) :
    (∫ w, score π (adjust k δ x y e w) ∂μ) ≤ (1+5*L)*score π e + 5*L*δ^2 := by
  have hδ : 0 ≤ 5*L*δ^2 := by positivity
  by_cases hm : 1 ≤ ‖π e‖^2
  · have hu := (le_abs_self _).trans (avg_bound (μ:=μ)
      (g:=fun w => score π (adjust k δ x y e w)) (B:=1) (fun w =>
        (abs_of_nonneg (score_bounds _ _).1).le.trans (score_bounds _ _).2))
    rw [score,min_eq_left hm]
    linarith
  rw [score,min_eq_right (not_le.mp hm).le]
  by_cases hh : ‖x-y-e‖ ≤ δ
  · simp only [adjust,ite_eq_left hh,score,map_add]
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ =>
      le_min zero_le_one (sq_nonneg _)) (shift_sq_int (h.square x y) (π e))
      (Eventually.of_forall fun _ => min_le_right ..)).trans ?_
    exact shift_sq_control (h.square x y) hL (h.mean x y) (h.bound x y) (near_sq hπ hh)
  simp only [adjust,ite_eq_right hh,score,map_zero,norm_zero,zero_pow (by decide : 2 ≠ 0),
    min_eq_right zero_le_one,integral_zero]
  positivity

#print axioms score_bounds
#print axioms near_sq
#print axioms BlockMoments.step

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open ProbabilityTheory
variable {Ω U V : Type*} [MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : Ω → V} {w : Ω → U} {g : V × U → ℝ} {b : V → ℝ}

theorem average_fresh (hx : Measurable x) (hw : Measurable w) (hi : IndepFun x w μ)
    (hg : Measurable g) (hb : Measurable b)
    (hr : ∀ p, 0 ≤ g p ∧ g p ≤ 1) (hf : Integrable b (μ.map x))
    (he : ∀ y, ∫ u, g (y,u) ∂μ.map w ≤ b y) :
    (∫ t, g (x t,w t) ∂μ) ≤ ∫ t, b (x t) ∂μ := by
  have : IsProbabilityMeasure (μ.map x) := (Measure.isProbabilityMeasure_map_iff hx.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (μ.map w) := (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).mpr inferInstance
  have hm : Integrable g ((μ.map x).prod (μ.map w)) :=
    avg_finite hg (B:=1) (fun p => (abs_of_nonneg (hr p).1).le.trans (hr p).2)
  rw [← integral_map (hx.prodMk hw).aemeasurable hg.aestronglyMeasurable,
    hi.map_prod_eq_prod_map_map hx.aemeasurable hw.aemeasurable,
    integral_prod g hm,← integral_map hx.aemeasurable hb.aestronglyMeasurable]
  exact integral_mono_of_nonneg
    (Eventually.of_forall fun _ => integral_nonneg fun _ => (hr _).1)
    hf (Eventually.of_forall he)

#print axioms average_fresh

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {U : Type*} [mU : MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {L δ v : ℝ} {f : U → H} {d : H}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {π : E →L[ℝ] H} {x y e : E} {k : E → U → E}

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ρ : Measure Ω}
    [IsProbabilityMeasure ρ] {w : Ω → U} {v₀ v₁ e₀ : Ω → E}

omit [IsProbabilityMeasure μ] [CompleteSpace H] [NormedSpace ℝ E] in
theorem adjust_meas (hk : Measurable (Function.uncurry k)) (δ : ℝ) :
    Measurable (fun p : (E × E × E) × U =>
      adjust k δ p.1.1 p.1.2.1 p.1.2.2 p.2) := by
  have h₁ : Measurable (fun p : (E × E × E) × U => k p.1.1 p.2) :=
    hk.comp (measurable_fst.fst.prodMk measurable_snd)
  have h₂ : Measurable (fun p : (E × E × E) × U => k p.1.2.1 p.2) :=
    hk.comp (measurable_fst.snd.fst.prodMk measurable_snd)
  exact Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
    (measurable_fst.snd.snd.add (h₁.sub h₂)) measurable_const

omit [IsProbabilityMeasure μ] [CompleteSpace H] [SecondCountableTopology E] in
theorem score_meas (π : E →L[ℝ] H) :
    Measurable (score π) := (show Continuous (score π) by unfold score; fun_prop).measurable

omit [IsProbabilityMeasure μ] [CompleteSpace H] [SecondCountableTopology E] in
theorem score_int (π : E →L[ℝ] H) (L : ℝ) {S : Type*} [MeasurableSpace S] {m : Measure S} [IsProbabilityMeasure m]
      {x : S → E} (hx : Measurable x) : Integrable (fun p => (1+5*L)*score π (x p)) m :=
    (avg_finite ((score_meas π).comp hx) (B:=1) (fun _ =>
      (abs_of_nonneg (score_bounds _ _).1).le.trans (score_bounds _ _).2)).const_mul _

omit [IsProbabilityMeasure μ] in
theorem fresh_estimate (hk : Measurable (Function.uncurry k)) (hw : Measurable w)
    (ht : Measurable (fun p => (v₀ p,v₁ p,e₀ p)))
    (hi : IndepFun (fun p => (v₀ p,v₁ p,e₀ p)) w ρ)
    (h : BlockMoments π k (ρ.map w) L)
    (hπ : ∀ v, ‖v‖ ≤ ‖π v‖) (hL : 0 ≤ L) (δ : ℝ) :
    (∫ p, score π (adjust k δ (v₀ p) (v₁ p) (e₀ p) (w p)) ∂ρ) ≤
      (1+5*L)*(∫ p, score π (e₀ p) ∂ρ) + 5*L*δ^2 := by
  have : IsProbabilityMeasure (ρ.map w) :=
    (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).mpr inferInstance
  let b := fun x : E × E × E => (1+5*L)*score π x.2.2 + 5*L*δ^2
  have hb : Measurable b := ((measurable_const.mul
    ((score_meas π).comp measurable_snd.snd)).add measurable_const)
  have : IsProbabilityMeasure (ρ.map (fun p => (v₀ p,v₁ p,e₀ p))) :=
    (Measure.isProbabilityMeasure_map_iff ht.aemeasurable).mpr inferInstance
  have ha := average_fresh ht hw hi ((score_meas π).comp (adjust_meas hk δ)) hb
    (fun _ => score_bounds π _) ((score_int π L measurable_snd.snd).add (integrable_const _))
    (fun y => h.step hπ hL δ y.1 y.2.1 y.2.2)
  apply ha.trans_eq
  dsimp only [b]
  rw [integral_add (score_int π L ht.snd.snd) (integrable_const _), integral_const_mul,
    integral_const,probReal_univ,one_smul]

#print axioms adjust_meas
#print axioms score_meas
#print axioms score_int
#print axioms fresh_estimate

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E]
    {Ω U : Type*} {m i : ℕ} {δ : ℝ}

/-- The left-point sums use the given trajectory. They contain no
Euler state. -/
def residual (u : ℕ → Ω → E) (k : ℕ → E → U → E) (w : ℕ → Ω → U) (z : E)
    (i : ℕ) (p : Ω) :=
  u i p - z - ∑ j ∈ Finset.range i, k j (u j p) (w j p)

def chain (k : ℕ → E → U → E) (w : ℕ → Ω → U) (z : E) : ℕ → Ω → E
  | 0, _ => z
  | i+1, p => k i (chain k w z i p) (w i p) + chain k w z i p

def correction (u : ℕ → Ω → E) (k : ℕ → E → U → E) (w : ℕ → Ω → U) (z : E)
    (δ : ℝ) : ℕ → Ω → E
  | 0, _ => 0
  | i+1, p => adjust (k i) δ (u i p) (chain k w z i p) (correction u k w z δ i p) (w i p)

theorem corrected_gap (u : ℕ → Ω → E) (k : ℕ → E → U → E) (w : ℕ → Ω → U)
    (z : E) (p : Ω) (h : ∀ i ≤ m, ‖residual u k w z i p‖ ≤ δ) :
    u m p - chain k w z m p - correction u k w z δ m p = residual u k w z m p := by
  induction m with
  | zero => simp [correction,chain,residual]
  | succ i ih =>
    replace ih := ih (fun j hj => h j (hj.trans (Nat.le_succ _)))
    have hh : ‖u i p - chain k w z i p - correction u k w z δ i p‖ ≤ δ := by
      rw [ih]; exact h i (Nat.le_succ i)
    rw [correction,adjust,ite_eq_left hh,chain,residual,Finset.sum_range_succ]
    have he : correction u k w z δ i p =
        u i p - chain k w z i p - residual u k w z i p := by
      rw [← ih,sub_sub_cancel]
    rw [he,residual]
    abel

#print axioms corrected_gap

end NonLocalLib.Application.H5Path
