module

public import NonLocalLib.Application.H5ClockFourier
public import NonLocalLib.Application.H5ClockIsometry
public import NonLocalLib.Application.H5ClockNoise
public import NonLocalLib.Application.H5ClockSampling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5, shared increments and deterministic subdivisions
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {Y : U → ℝ} {V : Type*} [MeasurableSpace V] {ν : Measure V} {f : V → ℝ}
    {t h q : ℝ}

theorem chord_bound (y t : ℝ) : ‖chord y t‖ ^ 2 ≤ 6 * y ^ 2 := by
  have he := (Complex.abs_re_le_norm _).trans (wave_error y t)
  simp only [Complex.sub_re, Complex.one_re, Complex.mul_I_re, Complex.ofReal_im,
    neg_zero, sub_zero] at he
  rw [chord, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, wave_sq]
  by_cases ht : t = 0
  · simp [ht]; positivity
  have hh := (abs_le.mp he).1
  calc
    _ ≤ (t⁻¹)^2 * (6*t^2*y^2) :=
      mul_le_mul_of_nonneg_left (by linarith only [hh]) (sq_nonneg _)
    _ = 6 * y ^ 2 := by field_simp

theorem integrated_chord (hm : Measurable f) (hi : Integrable (fun v => (f v)^2) ν) :
    Tendsto (fun t : ℝ => ∫ v, ‖chord (f v) t‖^2 ∂ν) (𝓝[>] 0)
      (𝓝 (∫ v, (f v)^2 ∂ν)) := by
  refine tendsto_integral_filter_of_dominated_convergence (fun v => 6 * (f v)^2)
    ?_ ?_ (hi.const_mul 6) ?_
  · refine Eventually.of_forall fun t => ?_
    unfold chord wave
    exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine Eventually.of_forall fun t => Eventually.of_forall fun v => ?_
    simpa using chord_bound (f v) t
  · refine Eventually.of_forall fun v => ?_
    simpa using (chord_limit (f v)).norm.pow 2

theorem jump_chord (hm : Measurable f) (hi : Integrable (fun v => (f v)^2) ν) (t : ℝ) :
    (∫ v, ‖chord (f v) t‖^2 ∂ν) =
      -2 * (t⁻¹)^2 * (jumpExponent ν f t).re := by
  let R := fun v => wave (f v) t - 1 - (((t*f v:ℝ):ℂ)*Complex.I)
  have hR : Integrable R ν := by
    refine (hi.const_mul (3*t^2)).mono' ?_ (Eventually.of_forall fun v => wave_error (f v) t)
    unfold R wave
    exact Measurable.aestronglyMeasurable (by fun_prop)
  have hr : (∫ v, (R v).re ∂ν) = (jumpExponent ν f t).re :=
    Complex.reCLM.integral_comp_comm hR
  rw [← hr, ← integral_const_mul]
  apply integral_congr_ae
  refine Eventually.of_forall fun v => ?_
  simp only [chord, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, wave_sq,
    R, Complex.sub_re, Complex.one_re, Complex.mul_I_re, Complex.ofReal_im]
  ring

#print axioms chord_bound
#print axioms integrated_chord
#print axioms jump_chord

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open ProbabilityTheory
variable {Ω U V : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {x : Ω → V} {w : Ω → U} {g : V × U → H}

theorem fresh_integral {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [CompleteSpace B] {f : V × U → B}
    (hx : Measurable x) (hw : Measurable w) (hi : IndepFun x w μ)
    (hg : StronglyMeasurable f) (hs : Integrable (fun ω => f (x ω, w ω)) μ) :
    (∫ ω, f (x ω, w ω) ∂μ) = ∫ ω, ∫ u, f (x ω,u) ∂μ.map w ∂μ := by
  have hm := hx.prodMk hw
  have hp := hi.map_prod_eq_prod_map_map hx.aemeasurable hw.aemeasurable
  have hf := (integrable_map_measure hg.aestronglyMeasurable hm.aemeasurable).mpr hs
  rw [hp] at hf
  rw [← integral_map hm.aemeasurable hg.aestronglyMeasurable, hp,
    integral_prod f hf, integral_map hx.aemeasurable]
  exact (hg.integral_prod_right').aestronglyMeasurable

omit [CompleteSpace H] [InnerProductSpace ℝ H] in
theorem fresh_square (hx : Measurable x) (hw : Measurable w) (hi : IndepFun x w μ)
    (hg : StronglyMeasurable g) (hp : ∀ y, MemLp (fun u => g (y,u)) 2 (μ.map w))
    (hs : Integrable (fun ω => ∫ u, ‖g (x ω,u)‖^2 ∂μ.map w) μ) :
    MemLp (fun ω => g (x ω,w ω)) 2 μ := by
  let f := fun p => ‖g p‖^2
  have hm : StronglyMeasurable f := hg.norm.pow _
  have hr := (hg.comp_measurable (hx.prodMk hw)).aestronglyMeasurable (μ:=μ)
  apply (memLp_two_iff_integrable_sq_norm hr).mpr
  apply Integrable.comp_measurable (g:=f) _ (hx.prodMk hw)
  rw [hi.map_prod_eq_prod_map_map hx.aemeasurable hw.aemeasurable,
    integrable_prod_iff hm.aestronglyMeasurable]
  constructor
  · refine Eventually.of_forall fun y => ?_
    exact (memLp_two_iff_integrable_sq_norm (hp y).aestronglyMeasurable).mp (hp y)
  · have hm' := hm.integral_prod_right' (ν:=μ.map w)
    simp only [f, Real.norm_of_nonneg (sq_nonneg _)]
    exact (integrable_map_measure hm'.aestronglyMeasurable hx.aemeasurable).mpr hs

variable {S : Set Ω}

/-- The new driver is independent of every event before the step. -/
def FutureBlock (μ : Measure Ω) (m : MeasurableSpace Ω) (w : Ω → U) : Prop :=
  ∀ s, MeasurableSet[m] s → ∀ b, MeasurableSet b →
    μ (s ∩ w ⁻¹' b) = μ s * μ (w ⁻¹' b)

omit [IsProbabilityMeasure μ] in
theorem FutureBlock.indep (h : FutureBlock μ m w) (hx : Measurable[m] x) :
    IndepFun x w μ := by
  rw [indepFun_iff_measure_inter_preimage_eq_mul]
  exact fun _ _ hS hB => h _ (hx hS) _ hB

theorem FutureBlock.center (h : FutureBlock μ m w) (hle : m ≤ mΩ)
    (hx : Measurable[m] x) (hw : Measurable w) (hs : MeasurableSet[m] S)
    (hg : StronglyMeasurable g) (hi : Integrable (fun ω => g (x ω,w ω)) μ)
    (hz : ∀ y, (∫ u, g (y,u) ∂μ.map w) = 0) :
    (∫ ω in S, g (x ω,w ω) ∂μ) = 0 := by
  let a := S.indicator (fun _ => (1:ℝ))
  let z := fun ω => (a ω, x ω)
  let f := fun p : (ℝ × V) × U => p.1.1 • g (p.1.2,p.2)
  have hm : Measurable[m] z := (measurable_const.indicator hs).prodMk hx
  have hf : StronglyMeasurable f :=
    measurable_fst.fst.stronglyMeasurable.smul
      (hg.comp_measurable (measurable_fst.snd.prodMk measurable_snd))
  have eq : (fun ω => f (z ω,w ω)) = S.indicator (fun ω => g (x ω,w ω)) := by
    funext ω
    by_cases ht : ω ∈ S <;> simp [a,z,f,ht]
  rw [← integral_indicator (hle _ hs), ← eq,
    fresh_integral (hm.mono hle le_rfl) hw (h.indep hm) hf (by rw [eq]; exact hi.indicator (hle _ hs))]
  simp only [f,z, integral_smul, hz, smul_zero, integral_zero]

#print axioms fresh_integral
#print axioms fresh_square
#print axioms FutureBlock.indep
#print axioms FutureBlock.center

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open ProbabilityTheory
variable {Ω U V E : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    [MeasurableSpace U] [MeasurableSpace V] [MeasurableSpace E]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {x : Ω → V} {w : Ω → U} {f g : V × U → E}

omit [IsProbabilityMeasure μ] in
theorem FutureBlock.after (hw : FutureBlock μ m w) {Z : Type*} [MeasurableSpace Z]
    {ψ : U → Z} (hψ : Measurable ψ) : FutureBlock μ m (ψ ∘ w) :=
  fun _ hs _ hb => hw _ hs _ (hψ hb)

/-- A null set in the future sample variable is allowed to depend on
the frozen state. Joint measurability and past/future independence are
both used here. -/
theorem FutureBlock.substitute [MeasurableEq E] (ha : FutureBlock μ m w)
    (hm : m ≤ mΩ) (hx : Measurable[m] x) (hw : Measurable w)
    (hf : Measurable f) (hg : Measurable g)
    (he : ∀ y, ∀ᵐ ω ∂μ, f (y,w ω) = g (y,w ω)) :
    ∀ᵐ ω ∂μ, f (x ω,w ω) = g (x ω,w ω) := by
  have hx' : Measurable x := hx.mono hm le_rfl
  have hi := (ha.indep hx).map_prod_eq_prod_map_map hx'.aemeasurable hw.aemeasurable
  apply ae_of_ae_map (p:=fun z => f z = g z) (hx'.prodMk hw).aemeasurable
  rw [hi]
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun hf hg)).mpr
  refine Eventually.of_forall fun y => ?_
  exact (ae_map_iff hw.aemeasurable (measurableSet_eq_fun
    (hf.comp (measurable_const.prodMk measurable_id))
    (hg.comp (measurable_const.prodMk measurable_id)))).mpr (he y)

#print axioms FutureBlock.after
#print axioms FutureBlock.substitute

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open ProbabilityTheory
variable {Ω U V : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {x : Ω → V} {w : Ω → U} {g : V × U → H}

variable [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

theorem FutureBlock.energy (h : FutureBlock μ m w) (hle : m ≤ mΩ)
    (hx : Measurable[m] x) (hw : Measurable w) (hg : StronglyMeasurable g)
    (hp : ∀ y, MemLp (fun u => g (y,u)) 2 (μ.map w))
    (hz : ∀ y, (∫ u, g (y,u) ∂μ.map w) = 0)
    (hs : Integrable (fun ω => ∫ u, ‖g (x ω,u)‖^2 ∂μ.map w) μ)
    {Z : Ω → H} (hm : Measurable[m] Z) (hi : MemLp Z 2 μ) :
    (∫ ω, ‖Z ω + g (x ω,w ω)‖^2 ∂μ) =
      (∫ ω, ‖Z ω‖^2 ∂μ) + ∫ ω, ∫ u, ‖g (x ω,u)‖^2 ∂μ.map w ∂μ := by
  let f := fun p : (H × V) × U => ‖p.1.1 + g (p.1.2,p.2)‖^2
  have hf : StronglyMeasurable f :=
    (measurable_fst.fst.stronglyMeasurable.add
      (hg.comp_measurable (measurable_fst.snd.prodMk measurable_snd))).norm.pow _
  have hL := hi.add (fresh_square (hx.mono hle le_rfl) hw (h.indep hx) hg hp hs)
  have hZ := (memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi
  have hI : Integrable (fun ω => f ((Z ω,x ω),w ω)) μ :=
    (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL
  have hu := fresh_integral ((hm.prodMk hx).mono hle le_rfl) hw
    (h.indep (hm.prodMk hx)) hf hI
  have : IsProbabilityMeasure (μ.map w) :=
    (Measure.isProbabilityMeasure_map_iff hw.aemeasurable).mpr inferInstance
  refine hu.trans ?_
  rw [← integral_add hZ hs]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  have he := shift_sq_mean (hp (x ω)) (Z ω)
  rw [hz, inner_zero_right, mul_zero, add_zero] at he
  exact he

#print axioms FutureBlock.energy

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open ProbabilityTheory
variable {Ω U V : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {x : ℕ → Ω → V} {w : ℕ → Ω → U} {g : ℕ → V × U → H}
    {ℱ : Filtration ℕ mΩ} {m i : ℕ}

def cellSum (x : ℕ → Ω → V) (w : ℕ → Ω → U) (g : ℕ → V × U → H)
    (m i : ℕ) (ω : Ω) := ∑ j ∈ Finset.range (min i m), g j (x j ω, w j ω)

structure CenteredCells (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (x : ℕ → Ω → V) (w : ℕ → Ω → U) (g : ℕ → V × U → H) (m : ℕ) : Prop where
  before : ∀ i < m, Measurable[ℱ i] (x i)
  after : ∀ i < m, Measurable[ℱ (i+1)] (w i)
  fresh : ∀ i < m, FutureBlock μ (ℱ i) (w i)
  rule : ∀ i < m, StronglyMeasurable (g i)
  square : ∀ i < m, ∀ y, MemLp (fun u => g i (y,u)) 2 (μ.map (w i))
  center : ∀ i < m, ∀ y, (∫ u, g i (y,u) ∂μ.map (w i)) = 0
  finite : ∀ i < m, Integrable (fun ω => ∫ u,
    ‖g i (x i ω,u)‖^2 ∂μ.map (w i)) μ

omit mΩ [MeasurableSpace U] [MeasurableSpace V] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H]
    [BorelSpace H] [SecondCountableTopology H] in
theorem cellSum_succ (x : ℕ → Ω → V) (w : ℕ → Ω → U) (g : ℕ → V × U → H)
    (hi : i < m) :
    cellSum x w g m (i+1) = cellSum x w g m i + fun ω => g i (x i ω, w i ω) := by
  funext ω
  simp only [cellSum, min_eq_left (Nat.succ_le_iff.mpr hi), min_eq_left hi.le, Finset.sum_range_succ, Pi.add_apply]

variable (c : CenteredCells μ ℱ x w g m)
include c

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem CenteredCells.single (hi : i < m) :
    MemLp (fun ω => g i (x i ω,w i ω)) 2 μ :=
  fresh_square ((c.before i hi).mono (ℱ.le i) le_rfl)
    ((c.after i hi).mono (ℱ.le _) le_rfl) ((c.fresh i hi).indep (c.before i hi))
    (c.rule i hi) (c.square i hi) (c.finite i hi)

omit [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem CenteredCells.regular (i : ℕ) :
    StronglyMeasurable[ℱ i] (cellSum x w g m i) ∧ MemLp (cellSum x w g m i) 2 μ := by
  induction i with
  | zero =>
      have he : cellSum x w g m 0 = fun _ => 0 := by funext ω; simp [cellSum]
      rw [he]
      exact ⟨stronglyMeasurable_const, memLp_const _⟩
  | succ i ih =>
      have hle := ℱ.mono (Nat.le_succ i)
      by_cases hi : i < m
      · rw [cellSum_succ x w g hi]
        have hz := ((c.before i hi).mono hle le_rfl).prodMk (c.after i hi)
        exact ⟨(ih.1.mono hle).add ((c.rule i hi).comp_measurable hz), ih.2.add (c.single hi)⟩
      · have he : cellSum x w g m (i+1) = cellSum x w g m i := by
          funext ω
          have h := le_of_not_gt hi
          rw [cellSum, cellSum, min_eq_right h, min_eq_right (h.trans (Nat.le_succ i))]
        rw [he]
        exact ⟨ih.1.mono hle, ih.2⟩

#print axioms cellSum_succ
#print axioms CenteredCells.single
#print axioms CenteredCells.regular

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open ProbabilityTheory
variable {Ω U V : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace U]
    [MeasurableSpace V] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    {x : ℕ → Ω → V} {w : ℕ → Ω → U} {g : ℕ → V × U → H}
    {ℱ : Filtration ℕ mΩ} {m i : ℕ}

variable (c : CenteredCells μ ℱ x w g m)
include c

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
theorem CenteredCells.martingale :
    Martingale (cellSum x w g m) ℱ μ := by
  have hI (i) := (c.regular i).2.integrable (by norm_num)
  apply martingale_of_setIntegral_eq_succ (fun i => (c.regular i).1) hI
  intro i S hs
  by_cases hi : i < m
  · have h := (c.single hi).integrable (by norm_num)
    have he := (c.fresh i hi).center (ℱ.le i) (c.before i hi)
      ((c.after i hi).mono (ℱ.le _) le_rfl) hs (c.rule i hi) h (c.center i hi)
    simp only [cellSum_succ x w g hi, Pi.add_apply]
    rw [integral_add (hI i).integrableOn h.integrableOn,
      he, add_zero]
  · have h := le_of_not_gt hi
    simp only [cellSum, min_eq_right h, min_eq_right (h.trans (Nat.le_succ i))]

theorem CenteredCells.isometry (hi : i ≤ m) :
    (∫ ω, ‖cellSum x w g m i ω‖^2 ∂μ) =
      ∑ j ∈ Finset.range i, ∫ ω, ∫ u, ‖g j (x j ω,u)‖^2 ∂μ.map (w j) ∂μ := by
  induction i with
  | zero => simp [cellSum]
  | succ i ih =>
      have h : i < m := hi
      have r := c.regular i
      have he := (c.fresh i h).energy (ℱ.le i) (c.before i h)
        ((c.after i h).mono (ℱ.le _) le_rfl) (c.rule i h) (c.square i h)
        (c.center i h) (c.finite i h) r.1.measurable r.2
      rw [cellSum_succ x w g h, Finset.sum_range_succ, ← ih h.le]
      exact he

#print axioms CenteredCells.martingale
#print axioms CenteredCells.isometry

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

omit [BorelSpace X] [ProperSpace X] [MeasurableSpace X] in
theorem radial_lipschitz (hR : 0 < R) (x z : X × ℝ) :
    ‖radial R x - radial R z‖ ≤ 2*‖x-z‖ := by
  let A := max R ‖x‖
  let B := max R ‖z‖
  have ha : 0 < A := hR.trans_le (le_max_left _ _)
  have hb : 0 < B := hR.trans_le (le_max_left _ _)
  have hx : ‖x‖ ≤ A := le_max_right _ _
  have hz : ‖z‖ ≤ B := le_max_right _ _
  have hra : R ≤ A := le_max_left _ _
  have hrb : R ≤ B := le_max_left _ _
  have hd : |B-A| ≤ ‖x-z‖ := by
    rw [abs_le]
    have h1 : A ≤ ‖x-z‖+B :=
      max_le (hrb.trans (le_add_of_nonneg_left (norm_nonneg _)))
        ((norm_le_norm_sub_add x z).trans (add_le_add le_rfl hz))
    have h2 : B ≤ ‖x-z‖+A :=
      max_le (hra.trans (le_add_of_nonneg_left (norm_nonneg _)))
        ((norm_le_norm_sub_add z x).trans (by rw [norm_sub_rev]; exact add_le_add le_rfl hx))
    constructor <;> linarith
  have he : radial R x - radial R z =
      (R/A) • (x-z) + (R/A*((B-A)/B)) • z := by
    have hu : R/A*((B-A)/B) = R/A - R/B := by field_simp
    change (R/A) • x - (R/B) • z = _
    rw [hu,sub_smul,smul_sub]
    abel
  have h1 : R/A ≤ 1 := (div_le_one ha).mpr hra
  rw [he,two_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ R/A)]
    exact mul_le_of_le_one_left (norm_nonneg _) h1
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by positivity : 0 < R/A),
    abs_div,abs_of_pos hb,mul_assoc]
  apply (mul_le_of_le_one_left (by positivity) h1).trans
  exact ((mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ |B-A|/B)).trans_eq
    (div_mul_cancel₀ _ hb.ne')).trans hd

#print axioms radial_lipschitz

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
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

/-- The predictable value is taken at t−, not t. -/
def physicalDrift (π : X × ℝ →L[ℝ] H) (v : X × ℝ → X × ℝ)
    (R : ℝ) (Z : Path X) (t : ℝ) := π (v (radial R (sample true t.toNNReal Z)))

omit [CompleteSpace H] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem drift_rescale (Z : Path X) (r : ℝ≥0) (m i : ℕ) :
    prefixMean π v R r m i (preJump r Z) =
      ∫ t in Ioc (0:ℝ) (knot r m i : ℝ), physicalDrift π v R Z t := by
  have hk : (knot r m i : ℝ) = (r:ℝ) * (i/m:ℝ) := by
    rw [knot, NNReal.coe_mul, Real.coe_toNNReal _ (by positivity)]
  rw [hk]
  rcases eq_zero_or_pos r with hr|hr
  · simp [hr,prefixMean]
  have h : (0:ℝ) < r := hr
  have he := intervalIntegral.integral_comp_mul_left (a:=0) (b:=(i:ℝ)/m)
    (physicalDrift π v R Z) h.ne'
  rw [mul_zero,intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_of_le (by positivity)] at he
  have hp (s : ℝ) : physicalDrift π v R Z ((r:ℝ)*s) = π (v (radial R (preJump r Z s))) := by
    rw [physicalDrift, preJump, Real.toNNReal_mul h.le, Real.toNNReal_coe]
  simp_rw [hp] at he
  rw [prefixMean,prefixCell,he,smul_inv_smul₀ h.ne']

#print axioms drift_rescale

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

variable {m n k i j : ℕ} {s : ℝ}

theorem same_knot (r : ℝ≥0) (he : n = m*k) (hk : 0 < k) (i : ℕ) :
    knot r n (i*k) = knot r m i := by
  subst n
  simp only [knot, Nat.cast_mul, mul_div_mul_right _ _ (by positivity : (k:ℝ) ≠ 0)]

theorem index_block (hm : 0 < m) (hs : 0 < s) :
    s ∈ blockCell m (leftIndex m s) := by
  obtain ⟨hu,hv⟩ := leftIndex_bounds hm hs
  refine ⟨hv,?_⟩
  rw [add_div]
  exact sub_le_iff_le_add.mp hu

theorem index_below (hm : 0 < m) (hs : s ∈ Ioc (0:ℝ) 1) : leftIndex m s < m := by
  have h0 : 0 < (m:ℝ) := by positivity
  exact_mod_cast (div_lt_one h0).mp ((leftIndex_bounds hm hs.1).2.trans_le hs.2)

theorem index_refined (he : n = m*k) (hm : 0 < m) (hk : 0 < k) (hs : 0 < s) :
    leftIndex n s / k = leftIndex m s := by
  have hn : 0 < n := he ▸ Nat.mul_pos hm hk
  have hq := index_block hn hs
  have hc := index_block hm hs
  have hn' : 0 < (n:ℝ) := by positivity
  have hm' : 0 < (m:ℝ) := by positivity
  have he' : (n:ℝ) = m*(k:ℝ) := by exact_mod_cast he
  have hk' : 0 < (k:ℝ) := by positivity
  apply Nat.div_eq_of_lt_le
  · have h := mul_lt_mul_of_pos_right ((div_lt_iff₀ hm').mp hc.1) hk'
    have h' := (le_div_iff₀ hn').mp hq.2
    rw [he', ← mul_assoc] at h'
    have h'' : (leftIndex m s:ℝ)*k < (leftIndex n s:ℝ)+1 := h.trans_le h'
    exact Nat.lt_succ_iff.mp (by exact_mod_cast h'')
  · have h := mul_le_mul_of_nonneg_right ((le_div_iff₀ hm').mp hc.2) hk'.le
    have h' := (div_lt_iff₀ hn').mp hq.1
    rw [he', ← mul_assoc] at h'
    exact_mod_cast (h'.trans_le h)

theorem refine_sum {H : Type*} [AddCommGroup H] {G : Type*}
    (P : ℕ → G → H) (u : ℕ → G) (hk : 0 < k) (i : ℕ) :
    (∑ j ∈ Finset.range (i*k), (P (j+1) (u (j/k)) - P j (u (j/k)))) =
    ∑ l ∈ Finset.range i, (P ((l+1)*k) (u l) - P (l*k) (u l)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
    congr 1
    have e := Finset.sum_range_sub (fun j => P (i*k+j) (u i)) k
    rw [Nat.add_zero] at e
    simp only [Nat.succ_mul]
    refine (Finset.sum_congr rfl ?_).trans e
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have h : (i*k+j)/k = i := by
      rw [Nat.mul_comm i, Nat.mul_add_div hk, Nat.div_eq_of_lt hj', Nat.add_zero]
    simp only [h, Nat.add_assoc]

#print axioms same_knot
#print axioms index_block
#print axioms index_below
#print axioms index_refined
#print axioms refine_sum

end NonLocalLib.Application.H5Path
