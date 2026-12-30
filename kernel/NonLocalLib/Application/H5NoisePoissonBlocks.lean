module

public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
public import NonLocalLib.Application.H5ClockMarked
public import NonLocalLib.Application.H5NoiseJointVariance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5, simple marks and the compensated Poisson sum
-/

@[expose] public section
noncomputable section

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

variable {r : ℝ≥0} {G : U → Fin p → ℝ}

variable {N : Set V → U → ℕ}

/-- The independent-count specification of a Poisson random measure
on one driving time interval. Only sets of finite intensity are used. -/
structure PoissonCounts (μ : Measure U) (ν : Measure V) (r : ℝ≥0)
    (N : Set V → U → ℕ) : Prop where
  measured : ∀ D, MeasurableSet D → ν D ≠ ∞ → Measurable (N D)
  law : ∀ D, MeasurableSet D → ν D ≠ ∞ →
    μ.map (N D) = poissonMeasure (r*(ν D).toNNReal)
  independent : ∀ m (D : Fin m → Set V), (∀ i, MeasurableSet (D i)) →
    (∀ i, ν (D i) ≠ ∞) → Pairwise (Function.onFun Disjoint D) →
    iIndepFun (fun i => N (D i)) μ

structure MarkStep (ν : Measure V) (E : Type*) where
  n : ℕ
  cell : Fin n → Set V
  measured : ∀ i, MeasurableSet (cell i)
  finite : ∀ i, ν (cell i) ≠ ∞
  separate : Pairwise (Function.onFun Disjoint cell)
  value : Fin n → E

variable (d : MarkStep ν E)

def MarkStep.mark (x : V) : E :=
  ∑ i, (d.cell i).indicator (fun _ => d.value i) x

def MarkStep.pulse (r : ℝ≥0) (N : Set V → U → ℕ) (u : U) : E :=
  ∑ i, ((N (d.cell i) u:ℝ) - (r:ℝ)*ν.real (d.cell i)) • d.value i

omit [IsProbabilityMeasure μ] [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace E] [NormedAddCommGroup E] in
theorem PoissonCounts.frequency (hp : PoissonCounts μ ν r N)
    {D : Set V} (hd : MeasurableSet D) (hf : ν D ≠ ∞) (z : ℂ) :
    (∫ u, Complex.exp (((N D u:ℂ) - (r:ℂ)*ν.real D) * z) ∂μ) =
      Complex.exp ((r:ℂ)*ν.real D * (Complex.exp z -1-z)) := by
  let g := fun n : ℕ => Complex.exp (((n:ℂ) - (r:ℂ)*ν.real D)*z)
  have he (n : ℕ) : g n = Complex.exp (-((r:ℂ)*ν.real D*z)) * (Complex.exp z)^n := by
    rw [← Complex.exp_natCast_mul,← Complex.exp_add]
    unfold g
    congr 1
    ring
  change (∫ u, g (N D u) ∂μ) = _
  rw [← integral_map (hp.measured D hd hf).aemeasurable
    ((measurable_of_countable g).aestronglyMeasurable),hp.law D hd hf]
  simp_rw [he]
  rw [poisson_power,← Complex.exp_add]
  congr 1
  simp only [NNReal.coe_mul,Complex.ofReal_mul,measureReal_def,
    show ((ν D).toNNReal:ℝ) = (ν D).toReal from rfl]
  ring

#print axioms PoissonCounts.frequency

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

variable {r : ℝ≥0} {G : U → Fin p → ℝ}

variable {N : Set V → U → ℕ}

variable (d : MarkStep ν E)

omit [NormedSpace ℝ E] [BorelSpace E] [MeasurableSpace E] [SecondCountableTopology E] in
theorem MarkStep.mem (x : V) {i : Fin d.n} (hi : x ∈ d.cell i) :
    d.mark x = d.value i := by
  rw [mark, Finset.sum_eq_single i]
  · exact indicator_of_mem hi _
  · intro j _ hji
    exact indicator_of_notMem (fun hj => Set.disjoint_left.mp (d.separate hji) hj hi) _
  · simp

omit [NormedSpace ℝ E] [BorelSpace E] [MeasurableSpace E] [SecondCountableTopology E] in
theorem MarkStep.sum (f : E → ℂ) (hf : f 0 = 0) (x : V) :
    f (d.mark x) = ∑ i, (d.cell i).indicator (fun _ => f (d.value i)) x := by
  by_cases he : ∃ i, x ∈ d.cell i
  · obtain ⟨i,hi⟩ := he
    rw [d.mem x hi,Finset.sum_eq_single i]
    · rw [indicator_of_mem hi]
    · intro j _ hji
      exact indicator_of_notMem (fun hj => Set.disjoint_left.mp (d.separate hji) hj hi) _
    · simp
  have hh (i) : x ∉ d.cell i := fun hi => he ⟨i,hi⟩
  simp [mark,hh,hf]

omit [NormedSpace ℝ E] [BorelSpace E] [MeasurableSpace E] [SecondCountableTopology E] in
theorem MarkStep.sum_integral (f : E → ℂ) (hf : f 0 = 0) :
    (∫ x, f (d.mark x) ∂ν) = ∑ i, (ν.real (d.cell i) : ℂ) * f (d.value i) := by
  simp_rw [d.sum f hf]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [integral_indicator (d.measured i),setIntegral_const,Complex.real_smul]
  intro i _
  exact (integrable_indicator_iff (d.measured i)).mpr (integrableOn_const (d.finite i))

omit [IsProbabilityMeasure μ] in
theorem MarkStep.measurable (hp : PoissonCounts μ ν r N) : Measurable (d.pulse r N) := by
  unfold pulse
  apply Finset.measurable_sum
  intro i _
  have he : Measurable (fun n : ℕ => (n:ℝ)) := measurable_of_countable _
  exact ((he.comp (hp.measured _ (d.measured i) (d.finite i))).sub_const _).smul
    measurable_const

#print axioms MarkStep.mem
#print axioms MarkStep.sum
#print axioms MarkStep.sum_integral
#print axioms MarkStep.measurable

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

variable {r : ℝ≥0} {G : U → Fin p → ℝ}

variable {N : Set V → U → ℕ}

variable (d : MarkStep ν E)

omit [IsProbabilityMeasure μ] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem MarkStep.characteristic (hp : PoissonCounts μ ν r N) (ξ : StrongDual ℝ E) :
    (∫ u, Complex.exp (freq ξ (d.pulse r N u)) ∂μ) =
      Complex.exp ((r:ℂ) * ∫ x, expRemainder ξ (d.mark x) ∂ν) := by
  let g := fun i (n : ℕ) =>
    Complex.exp (((n:ℂ)-(r:ℂ)*ν.real (d.cell i)) * freq ξ (d.value i))
  have hm (i) : Measurable (g i) := measurable_of_countable _
  have hi := (hp.independent _ d.cell d.measured d.finite d.separate).comp g hm
  have hc (i) : AEStronglyMeasurable (g i ∘ N (d.cell i)) μ :=
    ((hm i).comp (hp.measured _ (d.measured i) (d.finite i))).aestronglyMeasurable
  have he (u) : Complex.exp (freq ξ (d.pulse r N u)) =
      ∏ i, (g i ∘ N (d.cell i)) u := by
    rw [pulse,map_sum,Complex.exp_sum]
    exact Finset.prod_congr rfl fun i _ => by
      simp only [g,Function.comp_apply,map_smul,Complex.real_smul,
        Complex.ofReal_sub,Complex.ofReal_natCast,Complex.ofReal_mul]
  have hf : expRemainder ξ 0 = 0 := by simp [expRemainder]
  have hI (i) : (∫ u, (g i ∘ N (d.cell i)) u ∂μ) =
      Complex.exp ((r:ℂ)*ν.real (d.cell i)*expRemainder ξ (d.value i)) :=
    hp.frequency (d.measured i) (d.finite i) _
  simp_rw [he]
  rw [show (∫ u, ∏ i, (g i ∘ N (d.cell i)) u ∂μ) = _ from
    iIndepFun.integral_fun_prod_eq_prod_integral hi hc, d.sum_integral _ hf]
  simp only [hI,← Complex.exp_sum, Finset.mul_sum, mul_assoc]

#print axioms MarkStep.characteristic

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

variable {r : ℝ≥0} {G : U → Fin p → ℝ}

variable {N : Set V → U → ℕ}

variable {m : U → Measure V}
    {d d₁ d₂ : MarkStep ν E}

omit [NormedSpace ℝ E] [BorelSpace E] [MeasurableSpace E] [SecondCountableTopology E] in
theorem step_of_simple (f : SimpleFunc V E) (hf : MemLp (⇑f) 2 ν) :
    ∃ d : MarkStep ν E, d.mark = ⇑f := by
  classical
  let J := f.range.erase 0
  let v := fun i : Fin J.card => (J.equivFin.symm i).val
  let D := fun i => f ⁻¹' {v i}
  have hn (i) : v i ≠ 0 := (Finset.mem_erase.mp (J.equivFin.symm i).property).1
  have hm (i) : MeasurableSet (D i) := f.measurableSet_preimage _
  have hi (i) : ν (D i) ≠ ∞ :=
    (SimpleFunc.finMeasSupp_iff.mp ((SimpleFunc.memLp_iff_finMeasSupp
      (by norm_num : (2:ℝ≥0∞) ≠ ∞)).mp hf) _ (hn i)).ne
  have hd : Pairwise (Function.onFun Disjoint D) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    intro x hx hy
    have h : v i = v j := (show f x = v i from hx).symm.trans hy
    exact hij (J.equivFin.symm.injective (Subtype.ext h))
  let d : MarkStep ν E := ⟨_,D,hm,hi,hd,v⟩
  refine ⟨d,?_⟩
  funext x
  by_cases hx : f x = 0
  · have hh (i) : x ∉ d.cell i := fun h => hn i ((show f x = v i from h).symm.trans hx)
    simp [MarkStep.mark,hh,hx]
  let i : J := ⟨f x, Finset.mem_erase.mpr ⟨hx, f.mem_range_self x⟩⟩
  have he : d.value (J.equivFin i) = f x := by
    change (J.equivFin.symm (J.equivFin i)).val = f x
    rw [Equiv.symm_apply_apply]
  exact (d.mem x (i:=J.equivFin i) he.symm).trans he

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem MarkStep.measured_mark (d : MarkStep ν E) [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] : Measurable d.mark := by
  unfold mark
  exact Finset.measurable_sum _ fun i _ => measurable_const.indicator (d.measured i)

omit [BorelSpace E] [MeasurableSpace E] [SecondCountableTopology E] in
theorem MarkStep.integral [CompleteSpace E] {ρ : Measure V}
    (d : MarkStep ν E) (hρ : ∀ i, ρ (d.cell i) ≠ ∞) :
    Integrable d.mark ρ ∧ (∫ x, d.mark x ∂ρ) = ∑ i, ρ.real (d.cell i) • d.value i := by
  have hi (i) : Integrable ((d.cell i).indicator fun _ => d.value i) ρ :=
    (integrable_indicator_iff (d.measured i)).mpr (integrableOn_const (hρ i))
  refine ⟨integrable_finsetSum _ (fun i _ => hi i),?_⟩
  unfold mark
  rw [integral_finsetSum _ (fun i _ => hi i)]
  exact Finset.sum_congr rfl fun i _ => by
    rw [integral_indicator (d.measured i),setIntegral_const]

#print axioms step_of_simple
#print axioms MarkStep.measured_mark
#print axioms MarkStep.integral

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

variable {r : ℝ≥0} {G : U → Fin p → ℝ}

variable {N : Set V → U → ℕ}

variable {m : U → Measure V}
    {d d₁ d₂ : MarkStep ν E}

/-- Counts agree, set by set, with a single random measure. We do not
take a simultaneous exceptional set over all measurable subsets. -/
structure PointBlock (μ : Measure U) (ν : Measure V) (r : ℝ≥0)
    (N : Set V → U → ℕ) (m : U → Measure V) : Prop where
  counts : PoissonCounts μ ν r N
  agrees : ∀ D, MeasurableSet D → ν D ≠ ∞ →
    ∀ᵐ u ∂μ, m u D = (N D u : ℝ≥0∞)

omit [NormedSpace ℝ E] [BorelSpace E] [MeasurableSpace E] [SecondCountableTopology E] in
theorem MarkStep.square (d : MarkStep ν E) : MemLp d.mark 2 ν := by
  exact memLp_finsetSum Finset.univ fun i _ =>
    memLp_indicator_const 2 (d.measured i).nullMeasurableSet _ (Or.inr (d.finite i))

omit [IsProbabilityMeasure μ] [BorelSpace E] [MeasurableSpace E] [SecondCountableTopology E] in
theorem PointBlock.formula [CompleteSpace E] (ha : PointBlock μ ν r N m)
    (d : MarkStep ν E) : ∀ᵐ u ∂μ, Integrable d.mark (m u) ∧
      d.pulse r N u = (∫ x, d.mark x ∂m u) - (r:ℝ) • (∫ x, d.mark x ∂ν) := by
  filter_upwards [ae_all_iff.mpr fun i => ha.agrees _ (d.measured i) (d.finite i)] with u hu
  have ht := d.integral (ρ:=m u) (fun i => by rw [hu i]; simp)
  refine ⟨ht.1,?_⟩
  rw [ht.2,(d.integral d.finite).2, Finset.smul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    rw [smul_smul,← sub_smul,measureReal_def,measureReal_def,hu i,ENNReal.toReal_natCast]

omit [IsProbabilityMeasure μ] [BorelSpace E] [MeasurableSpace E] [SecondCountableTopology E] in
theorem PointBlock.sub [CompleteSpace E] (ha : PointBlock μ ν r N m)
    (hd : d.mark = d₁.mark - d₂.mark) :
    d.pulse r N =ᵐ[μ] d₁.pulse r N - d₂.pulse r N := by
  filter_upwards [ha.formula d, ha.formula d₁, ha.formula d₂] with u hu h₁ h₂
  rw [hu.2,Pi.sub_apply,h₁.2,h₂.2,hd]
  simp only [Pi.sub_apply]
  rw [integral_sub h₁.1 h₂.1,
    integral_sub (d₁.integral d₁.finite).1 (d₂.integral d₂.finite).1,smul_sub]
  abel

#print axioms MarkStep.square
#print axioms PointBlock.formula
#print axioms PointBlock.sub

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

variable {r : ℝ≥0} {G : U → Fin p → ℝ}

variable {N : Set V → U → ℕ}

variable {m : U → Measure V}
    {d d₁ d₂ : MarkStep ν E}

omit [IsProbabilityMeasure μ] [SecondCountableTopology E] in
theorem law_of_frequency (hm : Measurable Y)
    (hc : ∀ ξ, (∫ u, Complex.exp (freq ξ (Y u)) ∂μ) =
      Complex.exp ((h:ℂ) * frozenPart ν b s f ξ)) :
    IncrementLaw μ ν Y b s f h := by
  intro ξ
  rw [charFunDual_apply, integral_map hm.aemeasurable
    (show Continuous (fun x => Complex.exp ((ξ x:ℂ)*Complex.I)) by fun_prop).aestronglyMeasurable]
  simpa only [freq_eq] using hc ξ

omit [IsProbabilityMeasure μ] in
theorem MarkStep.law (d : MarkStep ν E) (hp : PoissonCounts μ ν r N) :
    IncrementLaw μ ν (d.pulse r N) 0 (0 : Fin 0 → E) d.mark (r:ℝ) := by
  refine law_of_frequency (d.measurable hp) fun ξ => ?_
  simpa [frozenPart, varForm] using d.characteristic hp ξ

theorem MarkStep.ito (d : MarkStep ν E) (hp : PoissonCounts μ ν r N)
    (π : E →L[ℝ] H) (e : Axes H n) :
    MemLp (fun u => π (d.pulse r N u)) 2 μ ∧
    (∫ u, ‖π (d.pulse r N u)‖^2 ∂μ) = (r:ℝ) * (∫ x, ‖π (d.mark x)‖^2 ∂ν) := by
  have hl := (d.law hp).ito (d.measurable hp) r.coe_nonneg d.measured_mark
    ((memLp_two_iff_integrable_sq_norm d.measured_mark.aestronglyMeasurable).mp d.square) π e
  exact ⟨by simpa using hl.1,by simpa using hl.2.2⟩

theorem MarkStep.memLp_pulse (d : MarkStep ν E) (hp : PoissonCounts μ ν r N)
    (hπ : ∀ z, ‖z‖ ≤ ‖π z‖) (e : Axes H n) : MemLp (d.pulse r N) 2 μ :=
  (d.ito hp π e).1.mono (d.measurable hp).aestronglyMeasurable
    (Eventually.of_forall fun _ => hπ _)

omit [NormedSpace ℝ E] [BorelSpace E] [MeasurableSpace E] [SecondCountableTopology E]
    [IsProbabilityMeasure μ] in
theorem ltwo_norm_sq (hh : MemLp Y 2 μ) :
    ‖hh.toLp Y‖ ^ 2 = ∫ u, ‖Y u‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp,hh.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two, inv_eq_one_div, ← Real.sqrt_eq_rpow]
  rw [ENNReal.toReal_ofReal (Real.sqrt_nonneg _), Real.sq_sqrt (integral_nonneg fun _ =>
    sq_nonneg _)]

#print axioms law_of_frequency
#print axioms MarkStep.law
#print axioms MarkStep.ito
#print axioms MarkStep.memLp_pulse
#print axioms ltwo_norm_sq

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

variable {r : ℝ≥0} {G : U → Fin p → ℝ}

variable {N : Set V → U → ℕ}

variable {m : U → Measure V}
    {d d₁ d₂ : MarkStep ν E}

variable {g : V → E} {ha : PointBlock μ ν r N m} {hπ : ∀ z, ‖z‖ ≤ ‖π z‖}

theorem MarkStep.bound (d : MarkStep ν E) (hp : PoissonCounts μ ν r N)
    (hπ : ∀ z, ‖z‖ ≤ ‖π z‖) (e : Axes H n) :
    ‖(d.memLp_pulse hp hπ e).toLp (d.pulse r N)‖ ≤
      Real.sqrt r * ‖π‖ * ‖d.square.toLp d.mark‖ := by
  have h := d.ito hp π e
  have H₁ := (memLp_two_iff_integrable_sq_norm h.1.aestronglyMeasurable).mp h.1
  have H₂ := (memLp_two_iff_integrable_sq_norm d.square.aestronglyMeasurable).mp d.square
  have H₃ := d.memLp_pulse hp hπ e
  have H₄ := (memLp_two_iff_integrable_sq_norm H₃.aestronglyMeasurable).mp H₃
  have H₅ : Integrable (fun x => ‖π (d.mark x)‖^2) ν := by
    apply (H₂.const_mul (‖π‖^2)).mono'
    · exact ((π.continuous.comp_stronglyMeasurable
        d.measured_mark.stronglyMeasurable).norm.pow _).aestronglyMeasurable
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (π.le_opNorm _) 2
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [ltwo_norm_sq, mul_pow, mul_pow, Real.sq_sqrt r.coe_nonneg, ltwo_norm_sq]
  calc
    _ ≤ ∫ u, ‖π (d.pulse r N u)‖^2 ∂μ := integral_mono H₄ H₁
        fun _ => pow_le_pow_left₀ (norm_nonneg _) (hπ _) _
    _ = _ := h.2
    _ ≤ (r:ℝ) * (∫ x, ‖π‖^2 * ‖d.mark x‖^2 ∂ν) := by
      refine mul_le_mul_of_nonneg_left (integral_mono H₅ (H₂.const_mul _) fun x => ?_) r.coe_nonneg
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (π.le_opNorm _) 2
    _ = _ := by rw [integral_const_mul,mul_assoc]

theorem PointBlock.distance [CompleteSpace E] (ha : PointBlock μ ν r N m)
    (hπ : ∀ z, ‖z‖ ≤ ‖π z‖) (e : Axes H n) (d₁ d₂ : MarkStep ν E)
    (h₁ : ∃ s : SimpleFunc V E, d₁.mark = ⇑s) (h₂ : ∃ s : SimpleFunc V E, d₂.mark = ⇑s) :
    dist ((d₁.memLp_pulse ha.counts hπ e).toLp _) ((d₂.memLp_pulse ha.counts hπ e).toLp _) ≤
    Real.sqrt r * ‖π‖ * dist (d₁.square.toLp _) (d₂.square.toLp _) := by
  obtain ⟨s₁,he₁⟩ := h₁
  obtain ⟨s₂,he₂⟩ := h₂
  have hs : ⇑(s₁-s₂) = d₁.mark - d₂.mark := by rw [FunLike.coe_sub,he₁,he₂]
  obtain ⟨d,hd⟩ := step_of_simple (s₁-s₂) (ν:=ν) (by rw [hs]; exact d₁.square.sub d₂.square)
  have he := hd.trans hs
  rw [dist_eq_norm,dist_eq_norm,← MemLp.toLp_sub,← MemLp.toLp_sub,
    ← (d.memLp_pulse ha.counts hπ e).toLp_congr _ (ha.sub he),
    ← d.square.toLp_congr _ (Eventually.of_forall fun x => congrFun he x)]
  exact d.bound ha.counts hπ e

#print axioms MarkStep.bound
#print axioms PointBlock.distance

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

variable {r : ℝ≥0} {G : U → Fin p → ℝ}

variable {N : Set V → U → ℕ}

variable {m : U → Measure V}
    {d d₁ d₂ : MarkStep ν E}

variable {g : V → E} {ha : PointBlock μ ν r N m} {hπ : ∀ z, ‖z‖ ≤ ‖π z‖}

omit [NormedSpace ℝ E] in
def markGrid (hf : Measurable f) (hi : MemLp f 2 ν) (j : ℕ) : MarkStep ν E :=
  (step_of_simple _ (SimpleFunc.memLp_approxOn_range hf hi j)).choose

omit [NormedSpace ℝ E] in
theorem markGrid_eq (hf : Measurable f) (hi : MemLp f 2 ν) (j : ℕ) :
    (markGrid hf hi j).mark =
      ⇑(SimpleFunc.approxOn f hf (range f ∪ {0}) 0 (by simp) j) :=
  (step_of_simple _ (SimpleFunc.memLp_approxOn_range hf hi j)).choose_spec

omit [NormedSpace ℝ E] in
theorem markGrid_limit (hf : Measurable f) (hi : MemLp f 2 ν) (x : V) :
    Tendsto (fun j => (markGrid hf hi j).mark x) atTop (𝓝 (f x)) := by
  simp_rw [markGrid_eq]
  exact SimpleFunc.tendsto_approxOn hf _ (subset_closure (mem_union_left _ (mem_range_self _)))

omit [NormedSpace ℝ E] in
theorem markGrid_bound (hf : Measurable f) (hi : MemLp f 2 ν) (x : V) (j : ℕ) :
    ‖(markGrid hf hi j).mark x‖ ≤ 2 * ‖f x‖ := by
  rw [markGrid_eq,two_mul]
  exact SimpleFunc.norm_approxOn_zero_le hf _ x j

omit [NormedSpace ℝ E] in
theorem markGrid_tendsto (hf : Measurable f) (hi : MemLp f 2 ν) :
    Tendsto (fun j => (markGrid hf hi j).square.toLp _) atTop (𝓝 (hi.toLp f)) := by
  refine (SimpleFunc.tendsto_approxOn_range_Lp (by norm_num : (2:ℝ≥0∞) ≠ ∞)
    hf hi).congr' (Eventually.of_forall fun j => ?_)
  exact MemLp.toLp_congr _ _ (Eventually.of_forall fun a => congrFun (markGrid_eq hf hi j).symm a)

theorem PointBlock.cauchy [CompleteSpace E] (ha : PointBlock μ ν r N m)
    (hπ : ∀ z, ‖z‖ ≤ ‖π z‖) (e : Axes H n) (hf : Measurable f) (hi : MemLp f 2 ν) :
    CauchySeq (fun j => ((markGrid hf hi j).memLp_pulse ha.counts hπ e).toLp _) := by
  have ht := (markGrid_tendsto hf hi).cauchySeq
  let B := Real.sqrt r * ‖π‖
  have hb : 0 ≤ B := by unfold B; positivity
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨j,hj⟩ := Metric.cauchySeq_iff'.mp ht (ε/(B+1)) (by positivity)
  use j
  intro k hk
  refine (ha.distance hπ e _ _ ⟨_,markGrid_eq hf hi k⟩ ⟨_,markGrid_eq hf hi j⟩).trans_lt ?_
  have h := (lt_div_iff₀ (by positivity : 0 < B+1)).mp (hj k hk)
  change B * _ < _
  linarith [dist_nonneg (x:=(markGrid hf hi k).square.toLp _) (y:=(markGrid hf hi j).square.toLp _)]

#print axioms markGrid_eq
#print axioms markGrid_limit
#print axioms markGrid_bound
#print axioms markGrid_tendsto
#print axioms PointBlock.cauchy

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

variable {r : ℝ≥0} {G : U → Fin p → ℝ}

variable {N : Set V → U → ℕ}

variable {m : U → Measure V}
    {d d₁ d₂ : MarkStep ν E}

variable {g : V → E} {ha : PointBlock μ ν r N m} {hπ : ∀ z, ‖z‖ ≤ ‖π z‖}

/-- Version of the integral against the compensated point measure. The
approximants below are fixed by the integrand, independently of the time interval. -/
structure PointIntegral (μ : Measure U) (ν : Measure V) (r : ℝ≥0) (N : Set V → U → ℕ)
    (f : V → E) (Y : U → E) : Prop where
  mark : Measurable f
  square : MemLp f 2 ν
  measured : Measurable Y
  tendsto : TendstoInMeasure μ (fun j => (markGrid mark square j).pulse r N) atTop Y

theorem PointBlock.compensated [CompleteSpace E] (ha : PointBlock μ ν r N m)
    (hπ : ∀ z, ‖z‖ ≤ ‖π z‖) (e : Axes H n) (hf : Measurable f) (hi : MemLp f 2 ν) :
    ∃ Y : U → E, PointIntegral μ ν r N f Y := by
  obtain ⟨Z,hZ⟩ := cauchySeq_tendsto_of_complete (ha.cauchy hπ e hf hi)
  refine ⟨⇑Z,hf,hi,(Lp.stronglyMeasurable _).measurable,?_⟩
  exact (tendstoInMeasure_of_tendsto_Lp hZ).congr
    (fun j => ((markGrid hf hi j).memLp_pulse ha.counts hπ e).coeFn_toLp)
    (Eventually.of_forall fun _ => rfl)

omit [IsProbabilityMeasure μ] in
theorem PointIntegral.congr {Z : U → E} (hY : PointIntegral μ ν r N f Y)
    (hZ : Measurable Z) (hYZ : Y =ᵐ[μ] Z) : PointIntegral μ ν r N f Z :=
  ⟨hY.mark,hY.square,hZ,hY.tendsto.congr (fun _ => Eventually.of_forall fun _ => rfl) hYZ⟩

omit [IsProbabilityMeasure μ] in
theorem PointIntegral.sublimit (hY : PointIntegral μ ν r N f Y) {a : ℕ → ℕ}
    (ha : StrictMono a) : ∃ b : ℕ → ℕ, StrictMono b ∧ ∀ᵐ u ∂μ,
    Tendsto (fun j => (markGrid hY.mark hY.square (a (b j))).pulse r N u) atTop (𝓝 (Y u)) :=
  (hY.tendsto.comp ha.tendsto_atTop).exists_seq_tendsto_ae

omit [IsProbabilityMeasure μ] in
theorem PointIntegral.unique {Z : U → E} (hY : PointIntegral μ ν r N f Y)
    (hZ : PointIntegral μ ν r N f Z) : Y =ᵐ[μ] Z := by
  obtain ⟨a,ha,h₁⟩ := hY.tendsto.exists_seq_tendsto_ae
  obtain ⟨b,hb,h₂⟩ := hZ.sublimit ha
  filter_upwards [h₁,h₂] with u hu hv
  exact tendsto_nhds_unique (hu.comp hb.tendsto_atTop) hv

#print axioms PointBlock.compensated
#print axioms PointIntegral.congr
#print axioms PointIntegral.sublimit
#print axioms PointIntegral.unique

end NonLocalLib.Application.H5Path
