module

public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import NonLocalLib.Application.H5NoisePoissonBlocks
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5, limits of the simple sums and simultaneous versions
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

variable {m : U → Measure V}
    {d d₁ d₂ : MarkStep ν E}

variable {g : V → E} {ha : PointBlock μ ν r N m} {hπ : ∀ z, ‖z‖ ≤ ‖π z‖}
variable {Z : U → E}

/-- Pointwise subsequence with an L² envelope on the mark side. -/
def PointSeries (μ : Measure U) (ν : Measure V) (r : ℝ≥0) (N : Set V → U → ℕ)
    (f : V → E) (Y : U → E) : Prop :=
  Measurable Y ∧ ∃ (D : ℕ → MarkStep ν E) (B : V → ℝ), MemLp B 2 ν ∧
    (∀ j x, ‖(D j).mark x‖ ≤ B x) ∧
    (∀ x, Tendsto (fun j => (D j).mark x) atTop (𝓝 (f x))) ∧
    ∀ᵐ u ∂μ, Tendsto (fun j => (D j).pulse r N u) atTop (𝓝 (Y u))

omit [IsProbabilityMeasure μ] in
theorem PointIntegral.series (hY : PointIntegral μ ν r N f Y) : PointSeries μ ν r N f Y := by
  obtain ⟨a,ha,hl⟩ := hY.tendsto.exists_seq_tendsto_ae
  exact ⟨hY.measured,fun j => markGrid hY.mark hY.square (a j),fun x => 2 * ‖f x‖,
    hY.square.norm.const_mul 2,fun j x => markGrid_bound _ _ x (a j),
    fun x => (markGrid_limit _ _ x).comp ha.tendsto_atTop,hl⟩

omit [NormedSpace ℝ E] in
theorem markGrid_sub (hf : Measurable f) (hi : MemLp f 2 ν)
    (hg : Measurable g) (hj : MemLp g 2 ν) (i : ℕ) :
    ∃ d : MarkStep ν E, d.mark = (markGrid hf hi i).mark - (markGrid hg hj i).mark := by
  have hu := (markGrid hf hi i).square.sub (markGrid hg hj i).square
  rw [markGrid_eq,markGrid_eq,← FunLike.coe_sub] at hu ⊢
  exact step_of_simple _ hu

omit [IsProbabilityMeasure μ] in
theorem PointIntegral.series_sub [CompleteSpace E] (hY : PointIntegral μ ν r N f Y)
    (hZ : PointIntegral μ ν r N g Z) (ha : PointBlock μ ν r N m) :
    PointSeries μ ν r N (f-g) (Y-Z) := by
  obtain ⟨a,hs,h₁⟩ := hY.tendsto.exists_seq_tendsto_ae
  obtain ⟨b,ht,h₂⟩ := hZ.sublimit hs
  have hab := (hs.comp ht).tendsto_atTop
  choose D hD using fun j => markGrid_sub hY.mark hY.square hZ.mark hZ.square (a (b j))
  refine ⟨hY.measured.sub hZ.measured,D,fun x => 2 * ‖f x‖ + 2 * ‖g x‖,
    (hY.square.norm.const_mul 2).add (hZ.square.norm.const_mul 2),?_,?_,?_⟩
  · intro j x
    rw [hD,Pi.sub_apply]
    exact (norm_sub_le _ _).trans (add_le_add (markGrid_bound _ _ x _) (markGrid_bound _ _ x _))
  · intro x
    simp_rw [hD,Pi.sub_apply]
    exact ((markGrid_limit _ _ x).comp hab).sub ((markGrid_limit _ _ x).comp hab)
  · filter_upwards [h₁,h₂,ae_all_iff.mpr fun j => ha.sub (hD j)] with u hu hv he
    exact ((hu.comp ht.tendsto_atTop).sub hv).congr' (Eventually.of_forall fun j => (he j).symm)

#print axioms PointIntegral.series
#print axioms markGrid_sub
#print axioms PointIntegral.series_sub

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
variable {Z : U → E}

/-- Independence is tested on the finite count vectors, prior to any
stochastic integration. No joint law of a pair of SDE solutions is an input. -/
structure MixedBlock (μ : Measure U) (ν : Measure V) (r : ℝ≥0)
    (G : U → Fin p → ℝ) (N : Set V → U → ℕ) (m : U → Measure V) : Prop where
  normal : GaussianBlock μ G r
  points : PointBlock μ ν r N m
  split : ∀ l (D : Fin l → Set V), (∀ i, MeasurableSet (D i)) →
    (∀ i, ν (D i) ≠ ∞) → Pairwise (Function.onFun Disjoint D) →
    IndepFun G (fun u i => N (D i) u) μ

omit [IsProbabilityMeasure μ] [BorelSpace E] [MeasurableSpace E] [SecondCountableTopology E] in
theorem MixedBlock.split_pulse (hB : MixedBlock μ ν r G N m) (d : MarkStep ν E)
    (s : Fin p → E) (ξ : StrongDual ℝ E) :
    IndepFun (fun u => Complex.exp (freq ξ (gaussianMove s (G u))))
      (fun u => Complex.exp (freq ξ (d.pulse r N u))) μ := by
  let a := fun w => Complex.exp (freq ξ (gaussianMove s w))
  let c := fun z : Fin d.n → ℕ => Complex.exp (freq ξ
    (∑ i, ((z i:ℝ)-(r:ℝ)*ν.real (d.cell i)) • d.value i))
  have ha : Measurable a :=
    (show Continuous a by unfold a gaussianMove; fun_prop).measurable
  exact (hB.split _ d.cell d.measured d.finite d.separate).comp ha
    (show Measurable c from measurable_of_countable _)

def levyStep (r : ℝ≥0) (b : E) (s : Fin p → E) (G : U → Fin p → ℝ) (Y : U → E)
    (u : U) := (r:ℝ) • b + gaussianMove s (G u) + Y u

omit [IsProbabilityMeasure μ] in
theorem MixedBlock.simple (hB : MixedBlock μ ν r G N m) (d : MarkStep ν E)
    (b : E) (s : Fin p → E) (ξ : StrongDual ℝ E) :
    (∫ u, Complex.exp (freq ξ (levyStep r b s G (d.pulse r N) u)) ∂μ) =
      Complex.exp (((r:ℝ):ℂ) * frozenPart ν b s d.mark ξ) := by
  let a := fun u => Complex.exp (freq ξ (gaussianMove s (G u)))
  let c := fun u => Complex.exp (freq ξ (d.pulse r N u))
  have hc : Measurable c := Complex.continuous_exp.measurable.comp
    ((freq ξ).continuous.measurable.comp (d.measurable hB.points.counts))
  have ha : Measurable a := Complex.continuous_exp.measurable.comp
    ((freq ξ).continuous.measurable.comp ((measurable_gaussianMove _).comp hB.normal.measured))
  have hi : (∫ u, a u * c u ∂μ) = (∫ u, a u ∂μ) * ∫ u, c u ∂μ :=
    (hB.split_pulse d s ξ).integral_fun_mul_eq_mul_integral
      ha.aestronglyMeasurable hc.aestronglyMeasurable
  have he (u) : Complex.exp (freq ξ (levyStep r b s G (d.pulse r N) u)) =
      Complex.exp (((r:ℝ):ℂ)*freq ξ b) * (a u * c u) := by
    unfold levyStep a c
    rw [map_add,map_add,map_smul,Complex.real_smul,add_assoc,Complex.exp_add,Complex.exp_add]
  simp_rw [he]
  rw [integral_const_mul, hi]
  unfold a c
  rw [hB.normal.projected,d.characteristic hB.points.counts,
    ← Complex.exp_add,← Complex.exp_add]
  congr 1
  unfold frozenPart
  push_cast
  ring

#print axioms MixedBlock.split_pulse
#print axioms MixedBlock.simple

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
variable {Z : U → E}
variable {D : ℕ → MarkStep ν E} {B : V → ℝ}

theorem mark_exponent_limit (hB : MemLp B 2 ν) (hd : ∀ j x, ‖(D j).mark x‖ ≤ B x)
    (hl : ∀ x, Tendsto (fun j => (D j).mark x) atTop (𝓝 (f x)))
    (ξ : StrongDual ℝ E) :
    Tendsto (fun j => ∫ x, expRemainder ξ ((D j).mark x) ∂ν) atTop
      (𝓝 (∫ x, expRemainder ξ (f x) ∂ν)) := by
  have hi : Integrable (fun x => (B x)^2) ν := by
    simpa using (memLp_two_iff_integrable_sq_norm hB.aestronglyMeasurable).mp hB
  have hc : Continuous (expRemainder ξ) := by unfold expRemainder; fun_prop
  refine tendsto_integral_of_dominated_convergence (fun x => 3 * ‖freq ξ‖^2 * (B x)^2)
    (fun j => (hc.measurable.comp (D j).measured_mark).aestronglyMeasurable)
    (hi.const_mul _) (fun j => Eventually.of_forall fun x => ?_)
    (Eventually.of_forall fun x => (hc.tendsto _).comp (hl x))
  exact (exp_remainder_le _ _).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hd j x) _) (by positivity))

omit [IsProbabilityMeasure μ] in
theorem measurable_levyStep (hg : Measurable G) (hY : Measurable Y)
    (b : E) (s : Fin p → E) (r : ℝ≥0) : Measurable (levyStep r b s G Y) :=
  (measurable_const.add ((measurable_gaussianMove s).comp hg)).add hY

theorem MixedBlock.limit (hB : MixedBlock μ ν r G N m) (hY : PointSeries μ ν r N f Y)
    (b : E) (s : Fin p → E) : IncrementLaw μ ν (levyStep r b s G Y) b s f (r:ℝ) := by
  obtain ⟨hY,D,B,hi,hd,hl,hz⟩ := hY
  refine law_of_frequency (measurable_levyStep hB.normal.measured hY _ _ _) fun ξ => ?_
  let ψ := fun x => Complex.exp (freq ξ x)
  have hc : Continuous ψ := by unfold ψ; fun_prop
  have ht : Tendsto (fun j => ∫ u, ψ (levyStep r b s G ((D j).pulse r N) u) ∂μ)
      atTop (𝓝 (∫ u, ψ (levyStep r b s G Y u) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1:ℝ)) (fun j =>
      (hc.measurable.comp (measurable_levyStep hB.normal.measured
        ((D j).measurable hB.points.counts) b s r)).aestronglyMeasurable)
      (integrable_const _) (fun j => Eventually.of_forall fun u => ?_) ?_
    · simp only [ψ,freq_eq,Complex.norm_exp_ofReal_mul_I,le_refl]
    · filter_upwards [hz] with u hu
      exact (hc.tendsto _).comp (tendsto_const_nhds.add hu)
  have hc' : Continuous (fun z : ℂ => Complex.exp (((r:ℝ):ℂ) *
      (freq ξ b - ((varForm s ξ/2:ℝ):ℂ) + z))) := by fun_prop
  refine tendsto_nhds_unique ht ?_
  exact ((hc'.tendsto _).comp (mark_exponent_limit hi hd hl ξ)).congr'
    (Eventually.of_forall fun j => (hB.simple (D j) b s ξ).symm)

#print axioms mark_exponent_limit
#print axioms measurable_levyStep
#print axioms MixedBlock.limit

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
variable {Z : U → E}
variable {D : ℕ → MarkStep ν E} {B : V → ℝ}

theorem MixedBlock.pure (hB : MixedBlock μ ν r G N m) (hY : PointSeries μ ν r N f Y) :
    IncrementLaw μ ν Y 0 (0 : Fin p → E) f (r:ℝ) := by
  have h0 : levyStep r 0 0 G Y = Y := by ext u; simp [levyStep,gaussianMove]
  simpa only [h0] using hB.limit hY 0 0

theorem MixedBlock.estimate (hB : MixedBlock μ ν r G N m) (hY : PointSeries μ ν r N f Y)
    (hf : Measurable f) (hi : Integrable (fun a => ‖f a‖^2) ν)
    (hπ : ∀ z, ‖z‖ ≤ ‖π z‖) (e : Axes H n) :
    MemLp Y 2 μ ∧ (∫ u, ‖Y u‖^2 ∂μ) ≤ (r:ℝ) * ∫ a, ‖π (f a)‖^2 ∂ν := by
  have ht := (hB.pure hY).ito hY.1 r.coe_nonneg hf hi π e
  have hm : MemLp (fun u => π (Y u)) 2 μ := by simpa using ht.1
  have hy := hm.mono hY.1.aestronglyMeasurable (Eventually.of_forall fun u => hπ _)
  refine ⟨hy, (integral_mono
    ((memLp_two_iff_integrable_sq_norm hy.aestronglyMeasurable).mp hy)
    ((memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mp hm)
    (fun u => pow_le_pow_left₀ (norm_nonneg _) (hπ _) _)).trans_eq ?_⟩
  simpa using ht.2.2

theorem MixedBlock.lipschitz [CompleteSpace E] (hB : MixedBlock μ ν r G N m)
    (hl : LipschitzNoise ν π v σ q C) (hπ : ∀ z, ‖z‖ ≤ ‖π z‖)
    (e : Axes H n) {x y : E} (hY : PointIntegral μ ν r N (q x) Y)
    (hZ : PointIntegral μ ν r N (q y) Z) :
    MemLp (Y-Z) 2 μ ∧
    (∫ u, ‖(Y-Z) u‖^2 ∂μ) ≤ (r:ℝ) * C * dist x y ^ 2 := by
  have ht := hB.estimate (hY.series_sub hZ hB.points) (hY.mark.sub hZ.mark)
    (hl.difference x y) hπ e
  refine ⟨ht.1,ht.2.trans ?_⟩
  rw [mul_assoc,dist_eq_norm]
  exact mul_le_mul_of_nonneg_left
    ((le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)).trans (hl.energy x y))
    r.coe_nonneg

#print axioms MixedBlock.pure
#print axioms MixedBlock.estimate
#print axioms MixedBlock.lipschitz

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
variable {Z : U → E}

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem telescoping_value {F : ℕ → E} {z : E}
    (hs : Summable (fun i => ‖F i-z‖)) :
    F 0 + ∑' i, (F (i+1) - F i) = z := by
  have ht : Tendsto F atTop (𝓝 z) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hs.tendsto_atTop_zero
  have hd : Summable (fun i => ‖F (i+1)-F i‖) := by
    refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_)
      (((summable_nat_add_iff 1).mpr hs).add hs)
    rw [← sub_sub_sub_cancel_right (F (i+1)) (F i) z]
    exact norm_sub_le _ _
  have he : HasSum (fun i => F (i+1)-F i) (z-F 0) := by
    apply (hasSum_iff_tendsto_nat_of_summable_norm hd).mpr
    simp_rw [Finset.sum_range_sub]
    exact ht.sub_const _
  rw [he.tsum_eq,add_sub_cancel]

omit [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [IsProbabilityMeasure μ] in
theorem geometric_series_ae {F : ℕ → U → E} {Z : U → E} {A : ℝ}
    (hA : 0 ≤ A) (hF : ∀ j, MemLp (F j-Z) 2 μ)
    (hd : ∀ j, (∫ u, ‖(F j-Z) u‖^2 ∂μ) ≤ A * ((1/2:ℝ)^j)^2) :
    ∀ᵐ u ∂μ, F 0 u + ∑' j, (F (j+1) u-F j u) = Z u := by
  have hs : Summable (fun j : ℕ => Real.sqrt A * (1/2:ℝ)^j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1/2:ℝ) < 1)).mul_left _
  have ht : ∑' j, eLpNorm (F j-Z) 2 μ ≠ ∞ := by
    apply ne_of_lt
    refine lt_of_le_of_lt (tsum_le_tsum (fun j => ?_))
      (show ∑' j : ℕ, ENNReal.ofReal (Real.sqrt A * (1/2:ℝ)^j) < ∞ by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs]
        exact ENNReal.ofReal_lt_top)
    rw [← ENNReal.ofReal_toReal (hF j).eLpNorm_ne_top, ← Lp.norm_toLp _ (hF j)]
    refine ENNReal.ofReal_le_ofReal (le_of_sq_le_sq ?_ (by positivity))
    rw [ltwo_norm_sq,mul_pow,Real.sq_sqrt hA]
    exact hd j
  filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top (by norm_num) ht] with u hu
  exact telescoping_value (F:=fun j => F j u) hu

#print axioms telescoping_value
#print axioms geometric_series_ae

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
variable {Z : U → E}

omit [NormedSpace ℝ E] [IsProbabilityMeasure μ] in
theorem borel_version_of_square [CompleteSpace E] (F : E → U → E)
    (hm : ∀ x, Measurable (F x)) (hA : 0 ≤ C)
    (hd : ∀ x y, MemLp (F x-F y) 2 μ ∧
      (∫ u, ‖(F x-F y) u‖^2 ∂μ) ≤ C * dist x y ^ 2) :
    ∃ Z : E → U → E, Measurable (Function.uncurry Z) ∧ ∀ x, F x =ᵐ[μ] Z x := by
  classical
  let a := TopologicalSpace.denseSeq E
  have he (j : ℕ) (x : E) : ∃ i, dist x (a i) < (1/2:ℝ)^j :=
    Metric.denseRange_iff.mp (TopologicalSpace.denseRange_denseSeq E) x _ (by positivity)
  let idx := fun j x => Nat.find (he j x)
  have hi (j) : Measurable (idx j) :=
    measurable_find (he j) (fun i => measurableSet_lt (measurable_id.dist
      (measurable_const (a:=a i))) measurable_const)
  let Y := fun j (z : E × U) => F (a (idx j z.1)) z.2
  have hY (j) : Measurable (Y j) := by
    have h : Measurable (fun z : ℕ × U => F (a z.1) z.2) :=
      measurable_from_prod_countable_right (fun i => hm (a i))
    exact h.comp (((hi j).comp measurable_fst).prodMk measurable_snd)
  refine ⟨fun x u => Y 0 (x,u) + ∑' j, (Y (j+1) (x,u) - Y j (x,u)),
    (hY 0).add (Measurable.tsum fun j => (hY (j+1)).sub (hY j)),?_⟩
  intro x
  apply EventuallyEq.symm
  refine geometric_series_ae (F:=fun j u => Y j (x,u)) (Z:=F x) (μ:=μ) hA
    (fun j => (hd (a (idx j x)) x).1) (fun j => ?_)
  apply (hd (a (idx j x)) x).2.trans
  rw [dist_comm]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ dist_nonneg (Nat.find_spec (he j x)).le _) hA

theorem MixedBlock.field [CompleteSpace E] (hB : MixedBlock μ ν r G N m)
    (hl : LipschitzNoise ν π v σ q C) (hπ : ∀ z, ‖z‖ ≤ ‖π z‖) (e : Axes H n) :
    ∃ Z : E → U → E, Measurable (Function.uncurry Z) ∧
      ∀ x, PointIntegral μ ν r N (q x) (Z x) := by
  choose F hF using fun x => hB.points.compensated hπ e (hl.measurable x)
    ((memLp_two_iff_integrable_sq_norm (hl.measurable x).aestronglyMeasurable).mpr (hl.square x))
  obtain ⟨Z,hz,he⟩ := borel_version_of_square (μ:=μ) F (fun x => (hF x).measured)
    (mul_nonneg r.coe_nonneg hl.positive) (fun x y => hB.lipschitz hl hπ e (hF x) (hF y))
  exact ⟨Z,hz,fun x => (hF x).congr (hz.comp (measurable_const.prodMk measurable_id)) (he x)⟩

#print axioms borel_version_of_square
#print axioms MixedBlock.field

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
variable {Z : U → E}
variable {J : E → U → E} {b₀ : E → E}

omit [CompleteSpace H] [SecondCountableTopology E] [BorelSpace E] in
theorem LipschitzNoise.continuous_sigma (hl : LipschitzNoise ν π v σ q C)
    (hπ : ∀ z, ‖z‖ ≤ ‖π z‖) : Continuous σ := by
  apply continuous_pi
  intro i
  apply LipschitzWith.continuous (K:=Real.toNNReal (Real.sqrt C))
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _),dist_eq_norm,dist_eq_norm]
  refine (hπ _).trans (le_of_sq_le_sq ?_ (by positivity))
  rw [mul_pow,Real.sq_sqrt hl.positive]
  exact (Finset.single_le_sum (f:=fun j => ‖π (σ x j - σ y j)‖^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans
    ((le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans (hl.energy x y))

def stateStep (r : ℝ≥0) (b₀ : E → E) (σ : E → Fin p → E) (G : U → Fin p → ℝ)
    (J : E → U → E) (x : E) := levyStep r (b₀ x) (σ x) G (J x)

theorem stateStep_measurable (hv : Measurable b₀) (hs : Continuous σ) (hg : Measurable G)
    (hJ : Measurable (Function.uncurry J)) (r : ℝ≥0) :
    Measurable (Function.uncurry (stateStep r b₀ σ G J)) := by
  have ha : Measurable (fun z : E × U => gaussianMove (σ z.1) (G z.2)) := by
    have hc : Continuous (fun z : E × (Fin p → ℝ) => gaussianMove (σ z.1) z.2) := by
      unfold gaussianMove
      fun_prop
    exact hc.measurable.comp (measurable_fst.prodMk (hg.comp measurable_snd))
  exact ((measurable_const.smul (hv.comp measurable_fst)).add ha).add hJ

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [MeasurableSpace U] in
theorem stateStep_sub (x y : E) :
    stateStep r b₀ σ G J x - stateStep r b₀ σ G J y =
      levyStep r (b₀ x-b₀ y) (σ x-σ y) G (J x-J y) := by
  ext u
  simp only [stateStep,Pi.sub_apply,levyStep,gaussianMove,smul_sub, Finset.sum_sub_distrib]
  abel

theorem MixedBlock.common [CompleteSpace E] (hB : MixedBlock μ ν r G N m)
    (hv : Measurable b₀) (hs : Continuous σ) (hJ : Measurable (Function.uncurry J))
    (hi : ∀ x, PointIntegral μ ν r N (q x) (J x)) :
    CommonNoise μ ν (stateStep r b₀ σ G J) b₀ σ q (r:ℝ) where
  jointly := stateStep_measurable hv hs hB.normal.measured hJ r
  single x := hB.limit (hi x).series _ _
  coupled x y := by
    rw [stateStep_sub]
    exact hB.limit ((hi x).series_sub (hi y) hB.points) _ _

#print axioms LipschitzNoise.continuous_sigma
#print axioms stateStep_measurable
#print axioms stateStep_sub
#print axioms MixedBlock.common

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
variable {Z : U → E}
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {ρ : Measure Ω} [IsProbabilityMeasure ρ]
    {w w₁ w₂ : Ω → U} {Y₁ Y₂ : U → E} {r₁ r₂ : ℝ≥0}

/-- Time consistency is required of counts on individual finite-intensity
sets. The null set may depend on the set and on the three time points. -/
def JoinsCounts (ρ : Measure Ω) (ν : Measure V) (N : Set V → U → ℕ)
    (w w₁ w₂ : Ω → U) : Prop :=
  ∀ D, MeasurableSet D → ν D ≠ ∞ →
    ∀ᵐ ω ∂ρ, N D (w ω) = N D (w₁ ω) + N D (w₂ ω)

omit [IsProbabilityMeasure ρ] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [MeasurableSpace U] in
theorem JoinsCounts.pulse (hN : JoinsCounts ρ ν N w w₁ w₂) (hr : r = r₁+r₂)
    (d : MarkStep ν E) : ∀ᵐ ω ∂ρ,
    d.pulse r N (w ω) = d.pulse r₁ N (w₁ ω) + d.pulse r₂ N (w₂ ω) := by
  filter_upwards [ae_all_iff.mpr fun i => hN _ (d.measured i) (d.finite i)] with ω hω
  unfold MarkStep.pulse
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← add_smul,hω i,hr,NNReal.coe_add,Nat.cast_add,add_mul]
  congr 1
  ring

omit [IsProbabilityMeasure ρ] in
theorem PointIntegral.append (hY : PointIntegral (ρ.map w) ν r N f Y)
    (h₁ : PointIntegral (ρ.map w₁) ν r₁ N f Y₁)
    (h₂ : PointIntegral (ρ.map w₂) ν r₂ N f Y₂)
    (hw : Measurable w) (hw₁ : Measurable w₁) (hw₂ : Measurable w₂)
    (hN : JoinsCounts ρ ν N w w₁ w₂) (hr : r = r₁+r₂) :
    ∀ᵐ ω ∂ρ, Y (w ω) = Y₁ (w₁ ω) + Y₂ (w₂ ω) := by
  obtain ⟨a,ha,h⟩ := hY.tendsto.exists_seq_tendsto_ae
  obtain ⟨b,hb,h'⟩ := h₁.sublimit ha
  obtain ⟨c,hc,h''⟩ := h₂.sublimit (ha.comp hb)
  filter_upwards [ae_of_ae_map hw.aemeasurable h,ae_of_ae_map hw₁.aemeasurable h',
    ae_of_ae_map hw₂.aemeasurable h'',ae_all_iff.mpr fun i =>
    hN.pulse hr (markGrid hY.mark hY.square i)] with ω hω hω₁ hω₂ he
  refine tendsto_nhds_unique (hω.comp (hb.comp hc).tendsto_atTop)
    (((hω₁.comp hc.tendsto_atTop).add hω₂).congr' ?_)
  exact Eventually.of_forall fun j => (he (a (b (c j)))).symm

#print axioms JoinsCounts.pulse
#print axioms PointIntegral.append

end NonLocalLib.Application.H5Path
