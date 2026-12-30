module

public import NonLocalLib.Application.H5NoiseStochasticSums
public import NonLocalLib.Application.H5PathNaturalData
public import NonLocalLib.Application.H5PathStrong
public import NonLocalLib.Application.H5PathVariance
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5, compactly supported tests and exit probabilities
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

theorem clamp_loss {x y B : ℝ} (h : |x| ≤ B) :
    |x - max (-B) (min B y)| ≤ |x-y| := by
  rw [abs_le] at h
  rcases le_total y (-B) with h'|h'
  · rw [max_eq_left ((min_le_right _ _).trans h'),
      abs_of_nonneg (sub_nonneg.mpr h.1),abs_of_nonneg (sub_nonneg.mpr (h'.trans h.1))]
    linarith
  rcases le_total B y with hb|hb
  · rw [min_eq_left hb,max_eq_right (h.1.trans h.2),
      abs_of_nonpos (sub_nonpos.mpr h.2),abs_of_nonpos (sub_nonpos.mpr (h.2.trans hb))]
    linarith
  rw [min_eq_right hb,max_eq_right h']

omit [NormedSpace ℝ X] in
theorem phase_approx (hu : Measurable u) (hB : 0 ≤ B)
    (hb : ∀ x, |u x| ≤ B) (he : 0 < ε) :
    ∃ φ : Phase X, ‖φ‖ ≤ B ∧
      (∫ x, ‖u x-φ x‖ ∂(m₁+m₂)) ≤ ε := by
  have hi : Integrable u (m₁+m₂) :=
    (integrable_const B).mono' hu.aestronglyMeasurable (Eventually.of_forall hb)
  obtain ⟨g,hg,hl,hc,hi'⟩ := hi.exists_hasCompactSupport_integral_sub_le he
  let v := fun x => max (-B) (min B (g x))
  have hv : Continuous v := by unfold v; fun_prop
  have hz : Tendsto v (cocompact _) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [hg.isCompact.compl_mem_cocompact] with x hx
      have h : g x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp only [v,h,min_eq_right hB,max_eq_right (neg_nonpos.mpr hB)])
  let φ : Phase X := ⟨⟨v,hv⟩,hz⟩
  refine ⟨φ,phase_size φ hB ?_,?_⟩
  · intro x
    change |v x| ≤ B
    exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  apply le_trans _ hl
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    (hi.sub hi').norm
  exact Eventually.of_forall fun x => clamp_loss (y:=g x) (hb x)

omit [NormedSpace ℝ X] in
theorem variation_bound (h : ∀ φ : Phase X,
    |(∫ x, φ x ∂m₁) - ∫ x, φ x ∂m₂| ≤ C*‖φ‖)
    (hC : 0 ≤ C) (hu : Measurable u) (hB : 0 ≤ B) (hb : ∀ x, |u x| ≤ B) :
    |(∫ x, u x ∂m₁) - ∫ x, u x ∂m₂| ≤ C*B := by
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨φ,hφ,hl⟩ := phase_approx (m₁:=m₁) (m₂:=m₂) hu hB hb he
  have hv (ρ : Measure (X × ℝ)) [IsProbabilityMeasure ρ] :
      Integrable (fun x => ‖u x-φ x‖) ρ ∧
      |(∫ x, u x ∂ρ) - ∫ x, φ x ∂ρ| ≤ ∫ x, ‖u x-φ x‖ ∂ρ := by
    have hi := avg_finite (μ:=ρ) hu hb
    have hj := avg_finite (μ:=ρ) (map_continuous φ).measurable (phase_le φ)
    refine ⟨(hi.sub hj).norm,?_⟩
    rw [← integral_sub hi hj]
    rw [← Real.norm_eq_abs]
    exact norm_integral_le_integral_norm (μ:=ρ) (fun x => u x - φ x)
  rw [integral_add_measure (hv m₁).1 (hv m₂).1] at hl
  have hj := (h φ).trans (mul_le_mul_of_nonneg_left hφ hC)
  have ha := (hv m₁).2
  have hh := (hv m₂).2
  rw [abs_le] at hj ha hh ⊢
  constructor <;> linarith

#print axioms clamp_loss
#print axioms phase_approx
#print axioms variation_bound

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

def pathTest (u : X × ℝ → ℝ) (t : ℝ) (p : Path X) := u (p t.toNNReal)

def expect (P : Measure (Path X)) (u : X × ℝ → ℝ) (t : ℝ) :=
  ∫ p, pathTest u t p ∂P

omit [NormedSpace ℝ X] in
theorem LinearCost.borel (h : LinearCost A c C) (hC : 0 ≤ C) (hc : ∀ y, Governs A y (L y))
    (hu : Measurable u) (hB : 0 ≤ B) (hb : ∀ x, |u x| ≤ B) (ht : 0 < t) (z : X × ℝ) :
    |expect (L z) (u ∘ move c) t - expect (L (move c z)) u t| ≤ C*t*B := by
  let f := move (X:=X) c ∘ obs t.toNNReal
  let g := obs (X:=X) t.toNNReal
  let M := (L z).map f
  let N := (L (move c z)).map g
  have := (hc z).prob
  have := (hc (move c z)).prob
  have hf : Measurable f := (move_meas c).comp (obs_meas _)
  have hg : Measurable g := obs_meas _
  have : IsProbabilityMeasure M := (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr
    inferInstance
  have : IsProbabilityMeasure N := (Measure.isProbabilityMeasure_map_iff hg.aemeasurable).mpr
    inferInstance
  have hh (φ : Phase X) : |(∫ x, φ x ∂M) - ∫ x, φ x ∂N| ≤ C*t*‖φ‖ := by
    unfold M N
    rw [integral_map hf.aemeasurable (map_continuous φ).measurable.aestronglyMeasurable,
      integral_map hg.aemeasurable (map_continuous φ).measurable.aestronglyMeasurable]
    change |(∫ p, translate c φ (p t.toNNReal) ∂L z) -
      (∫ p, φ (p t.toNNReal) ∂L (move c z))| ≤ _
    rw [start_eval hc _ _ _,start_eval hc _ _ _,Real.coe_toNNReal _ ht.le]
    exact (phase_le _ z).trans (h t ht φ)
  have h' := variation_bound hh (by positivity) hu hB hb
  unfold M N at h'
  rw [integral_map hf.aemeasurable hu.aestronglyMeasurable,
    integral_map hg.aemeasurable hu.aestronglyMeasurable] at h'
  exact h'

#print axioms LinearCost.borel

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {L : Family X} {P : Measure (Path X)}
    {C B R δ ε c t s : ℝ} {g f : Phase X}
    {r u h : ℝ≥0} {m n i : ℕ} {z x : X × ℝ}
    {K : X → Measure (X × ℝ)} {du : Measure ℝ≥0}

omit [NormedSpace ℝ X] in
theorem Canonical.restart (hc : Canonical A L) (hl : Measurable L)
    (z : X × ℝ) (h : ℝ≥0) {G : (X × ℝ) × Path X → ℝ}
    (hm : Measurable G) (hb : ∀ y, |G y| ≤ B) :
    (∫ p, G (p h,future h p) ∂L z) =
    ∫ p, ∫ q, G (p h,q) ∂L (p h) ∂L z := by
  have D := hc.data hl
  let H := filtration L z
  have := (hc.laws z).prob
  have hs : Stopping H (fun _ => h) := by
    intro v
    by_cases hv : h ≤ v <;> simp [hv]
  have h₀ : AtStop H (fun _ => h) (H h) := by
    intro E hE v
    by_cases hv : h ≤ v
    · simpa [hv] using (D.usual z).increasing hv E hE
    · simp [hv]
  have ht := (D.tests z).strong hc hl (D.usual z) (D.adapted z) (D.regular z)
  have hg : @Measurable _ _ ((H h).prod Subtype.instMeasurableSpace) _
      (fun p : Path X × Path X => G (p.1 h,p.2)) := by
    exact hm.comp (((D.adapted z h).comp measurable_fst).prodMk measurable_snd)
  simpa using ht (fun _ => h) hs (H h) ((D.usual z).ambient h) h₀ univ MeasurableSet.univ
    _ hg ⟨B,fun _ => hb _⟩

def meshAvg (L : Family X) (u : Path X → ℝ) (x : X × ℝ) := ∫ p, u p ∂L x

omit [NormedSpace ℝ X] [BorelSpace X] [ProperSpace X] in
theorem Canonical.avg_meas (hc : Canonical A L) (hl : Measurable L)
    {u : Path X → ℝ} (hu : Measurable u) : Measurable (meshAvg L u) := by
  let k : Kernel (X × ℝ) (Path X) := ⟨L,hl⟩
  have : IsMarkovKernel k := ⟨fun z => (hc.laws z).prob⟩
  exact ((hu.comp (measurable_snd (α:=X × ℝ))).stronglyMeasurable.integral_kernel_prod_right'
    (κ:=k)).measurable

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem int_bounded {U : Type*} [MeasurableSpace U] {M : Measure U} [IsFiniteMeasure M]
    {u : U → ℝ} (hu : Measurable u) (hb : ∀ x, |u x| ≤ B) : Integrable u M :=
  Integrable.of_bound hu.aestronglyMeasurable B (Eventually.of_forall fun x => by
    simpa using hb x)

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem int_cap {U : Type*} [MeasurableSpace U] {M : Measure U} [IsProbabilityMeasure M]
    {u : U → ℝ} (hb : ∀ x, |u x| ≤ B) : |∫ x, u x ∂M| ≤ B := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const B)
    (Eventually.of_forall fun x => ?_)).trans (by simp)
  exact (Real.norm_eq_abs _).trans_le (hb x)

#print axioms Canonical.restart
#print axioms Canonical.avg_meas
#print axioms int_bounded
#print axioms int_cap

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {L : Family X} {P : Measure (Path X)}
    {C B R δ ε c t s : ℝ} {g f : Phase X}
    {r u h : ℝ≥0} {m n i : ℕ} {z x : X × ℝ}
    {K : X → Measure (X × ℝ)} {du : Measure ℝ≥0}

/-- Count only the part of a positive observable displacement above δ. -/
def excess (g : Phase X) (δ : ℝ) (x y : X × ℝ) := max (g y-g x-δ) 0

def tick (h : ℝ≥0) (i : ℕ) : ℝ≥0 := i*h

def crossings (g : Phase X) (δ : ℝ) (h : ℝ≥0) (m : ℕ) (p : Path X) :=
  ∑ i ∈ Finset.range m, excess g δ (p (tick h i)) (p (tick h (i+1)))

theorem tick_succ (h : ℝ≥0) (i : ℕ) : tick h (i+1) = h + tick h i := by
  simp [tick,add_mul,add_comm]

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem excess_bound (hd : 0 ≤ δ) (g : Phase X) (x y : X × ℝ) :
    |excess g δ x y| ≤ 2*‖g‖ := by
  unfold excess
  rw [abs_of_nonneg (le_max_right _ _)]
  exact max_le (by linarith [(abs_le.mp (phase_le g x)).1,
    (abs_le.mp (phase_le g y)).2]) (by positivity)

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem crossings_nonneg (g : Phase X) (δ : ℝ) (h : ℝ≥0) (m : ℕ) (p : Path X) :
    0 ≤ crossings g δ h m p := Finset.sum_nonneg fun _ _ => le_max_right _ _

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem crossings_bound (g : Phase X) (hd : 0 ≤ δ) (h : ℝ≥0) (m : ℕ) (p : Path X) :
    |crossings g δ h m p| ≤ m * (2*‖g‖) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using Finset.sum_le_sum (s:=Finset.range m)
    (fun i _ => excess_bound hd g (p (tick h i)) (p (tick h (i+1))))

omit [NormedSpace ℝ X] [ProperSpace X] in
theorem crossings_meas (g : Phase X) (δ : ℝ) (h : ℝ≥0) (n : ℕ) :
    Measurable (crossings g δ h n) := by
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (((g.continuous.measurable.comp (slot_meas _)).sub
    (g.continuous.measurable.comp (slot_meas _))).sub_const _).max measurable_const

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem crossings_next (g : Phase X) (δ : ℝ) (h : ℝ≥0) (m : ℕ) (p : Path X) :
    crossings g δ h (m+1) p =
      excess g δ (p 0) (p h) + crossings g δ h m (future h p) := by
  have he (u) : future h p u = p (h+u) :=
    ((p.property.right _).comp (from_right _)).limUnder_eq
  unfold crossings
  rw [Finset.sum_range_succ',add_comm]
  congr 1
  · simp [tick]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [he,he,← tick_succ,← tick_succ]

#print axioms tick_succ
#print axioms excess_bound
#print axioms crossings_nonneg
#print axioms crossings_bound
#print axioms crossings_meas
#print axioms crossings_next

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {L : Family X} {P : Measure (Path X)}
    {C B R δ ε c t s : ℝ} {g f : Phase X}
    {r u h : ℝ≥0} {m n i : ℕ} {z x : X × ℝ}
    {K : X → Measure (X × ℝ)} {du : Measure ℝ≥0}

variable {p : Path X} {S : Finset ℝ≥0}
open Metric

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem path_right (p : Path X) (u : ℝ≥0) :
    Tendsto p (𝓝[≥] u) (𝓝 (p u)) := by
  rw [show Ici u = Ioi u ∪ {u} by ext; simp [le_iff_eq_or_lt],nhdsWithin_union,
    nhdsWithin_singleton]
  exact tendsto_sup.mpr ⟨p.property.right u,tendsto_pure_nhds _ _⟩

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem path_left (p : Path X) (u : ℝ≥0) :
    Tendsto p (𝓝[<] u) (𝓝 (sample true u p)) := by
  rcases eq_zero_or_pos u with h|h
  · subst u
    simp
  obtain ⟨z,hz⟩ := p.property.left _ h
  rw [show sample true u p = z from (hz.comp (from_left h)).limUnder_eq]
  exact hz

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem path_near (p : Path X) (g : Phase X) (hd : 0 < δ) (u : ℝ≥0) :
    ∃ O : Set ℝ≥0, IsOpen O ∧ u ∈ O ∧ ∀ a ∈ O, ∀ b ∈ O,
      a ≤ b → excess g δ (p a) (p b) ≠ 0 → u ∈ Ioc a b := by
  have hl := ((map_continuous g).tendsto _).comp (path_left p u)
  have hr := ((map_continuous g).tendsto _).comp (path_right p u)
  have he : ∀ᶠ a in 𝓝 u,
      (a < u → |g (p a)-g (sample true u p)| < δ/2) ∧
      (u ≤ a → |g (p a)-g (p u)| < δ/2) := by
    simpa only [Function.comp_apply,Real.dist_eq,mem_Iio,mem_Ici] using
      (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hl _ (half_pos hd))).and
      (eventually_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hr _ (half_pos hd)))
  obtain ⟨O,hO,ho,hU⟩ := _root_.mem_nhds_iff.mp he
  refine ⟨O,ho,hU,fun a ha b hb hab h => ?_⟩
  have hgt : δ < g (p b)-g (p a) :=
    lt_of_not_ge fun he => h (max_eq_right (sub_nonpos.mpr he))
  have ha' := hO ha
  have hb' := hO hb
  constructor
  · by_contra! hne
    linarith [(abs_lt.mp (ha'.2 hne)).1,(abs_lt.mp (hb'.2 (hne.trans hab))).2]
  · by_contra! hne
    linarith [(abs_lt.mp (ha'.1 (hab.trans_lt hne))).1,(abs_lt.mp (hb'.1 hne)).2]

def Captures (p : Path X) (g : Phase X) (δ : ℝ) (r : ℝ≥0) (S : Finset ℝ≥0) :=
  ∃ ε > (0:ℝ), ∀ a b : ℝ≥0, a ≤ b → b ≤ r → dist a b < ε →
    excess g δ (p a) (p b) ≠ 0 → ∃ u ∈ S, u ∈ Ioc a b

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem enough_anchors (p : Path X) (g : Phase X) (hd : 0 < δ) (r : ℝ≥0) :
    ∃ S, Captures p g δ r S := by
  choose O ho hu he using path_near p g hd
  obtain ⟨S,_,hS⟩ := (isCompact_Icc (a:=0) (b:=r)).elim_nhds_subcover O
    (fun x _ => (ho x).mem_nhds (hu x))
  have h : Icc 0 r ⊆ ⋃ s : S, O s := by
    intro t ht
    obtain ⟨u,h⟩ := mem_iUnion.mp (hS ht)
    obtain ⟨hs,hu'⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨⟨u,hs⟩,hu'⟩
  obtain ⟨ε,hε,hs⟩ := lebesgue_number_lemma_of_metric isCompact_Icc
    (fun i : S => ho i.val) h
  refine ⟨S,ε,hε,fun a b hab hb had h' => ?_⟩
  obtain ⟨u,hU⟩ := hs b ⟨zero_le,hb⟩
  exact ⟨u,u.property,he u a (hU had) b (hU (mem_ball_self hε)) hab h'⟩

#print axioms path_right
#print axioms path_left
#print axioms path_near
#print axioms enough_anchors

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {L : Family X} {P : Measure (Path X)}
    {C B R δ ε c t s : ℝ} {g f : Phase X}
    {r u h : ℝ≥0} {m n i : ℕ} {z x : X × ℝ}
    {K : X → Measure (X × ℝ)} {du : Measure ℝ≥0}

def crossingMean (L : Family X) (g : Phase X) (δ : ℝ) (h : ℝ≥0) (m : ℕ) :=
  meshAvg L (crossings g δ h m)

omit [NormedSpace ℝ X] [ProperSpace X] in
theorem crossings_int [IsProbabilityMeasure P] (g : Phase X) (hd : 0 ≤ δ)
    (h : ℝ≥0) (m : ℕ) (l : ℕ) : Integrable
    (fun p => (crossings g δ h m p)^l) P :=
  int_bounded (B:=(m*(2*‖g‖))^l) ((crossings_meas g δ h m).pow_const _) fun p => by
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (crossings_bound g hd h m p) _

omit [NormedSpace ℝ X] in
theorem Canonical.crossing_rec (hc : Canonical A L) (hl : Measurable L)
    (g : Phase X) (hd : 0 ≤ δ) (h : ℝ≥0) (m l : ℕ) (z : X × ℝ) :
    (∫ p, (crossings g δ h (m+1) p)^l ∂L z) =
    ∫ p, ∫ q, (excess g δ z (p h) + crossings g δ h m q)^l ∂L (p h) ∂L z := by
  let G := fun w : (X × ℝ) × Path X => (excess g δ z w.1 + crossings g δ h m w.2)^l
  have hm : Measurable G := by
    have hu : Measurable (excess g δ z) :=
      ((g.continuous.measurable.sub_const _).sub_const _).max measurable_const
    exact ((hu.comp measurable_fst).add ((crossings_meas _ _ _ _).comp measurable_snd)).pow_const _
  have hb (w) : |G w| ≤ (2*‖g‖+m*(2*‖g‖))^l := by
    unfold G
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans
      (add_le_add (excess_bound hd _ _ _) (crossings_bound _ hd _ _ _))) _
  refine (integral_congr_ae ?_).trans (hc.restart hl z h hm hb)
  filter_upwards [(hc.laws z).initial] with p hp
  rw [crossings_next,hp]

omit [NormedSpace ℝ X] in
theorem Canonical.crossing_mean (hc : Canonical A L) (hl : Measurable L)
    (g : Phase X) (hd : 0 ≤ δ) (h : ℝ≥0) (m : ℕ) (z : X × ℝ) :
    crossingMean L g δ h (m+1) z =
      ∫ p, excess g δ z (p h) + crossingMean L g δ h m (p h) ∂L z := by
  have ht := hc.crossing_rec hl g hd h m 1 z
  simp only [pow_one] at ht
  refine ht.trans ?_
  apply integral_congr_ae
  refine Eventually.of_forall fun p => ?_
  have := (hc.laws (p h)).prob
  dsimp only
  rw [integral_add (integrable_const (μ:=L (p h)) (excess g δ z (p h))) (int_bounded
    (crossings_meas _ _ _ _) (crossings_bound g hd h m)),integral_const,probReal_univ,one_smul]
  rfl

#print axioms crossings_int
#print axioms Canonical.crossing_rec
#print axioms Canonical.crossing_mean

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {L : Family X} {P : Measure (Path X)}
    {C B R δ ε c t s : ℝ} {g f : Phase X}
    {r u h : ℝ≥0} {m n i : ℕ} {z x : X × ℝ}
    {K : X → Measure (X × ℝ)} {du : Measure ℝ≥0}

/-- Cost of the observable's prediction variance over one remaining horizon. -/
def forwardVar (A : Action (Phase X)) (g : Phase X) (u : ℝ≥0) (z : X × ℝ) :=
  A.T u (g*g) z - (A.T u g z)^2

def toll (g : Phase X) (δ : ℝ) := 8 * ‖g‖ / δ^2

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem excess_price (hd : 0 < δ) {x y : X × ℝ} {a b : ℝ}
    (ha : |a - g x| ≤ δ/4) (hb : |b - g y| ≤ δ/4) :
    excess g δ x y ≤ toll g δ * (b-a)^2 := by
  by_cases h : g y - g x ≤ δ
  · rw [excess,max_eq_right (sub_nonpos.mpr h)]
    unfold toll
    positivity
  have he : δ/2 ≤ b-a := by linarith [(abs_le.mp ha).2,(abs_le.mp hb).1]
  refine (le_abs_self _).trans ((excess_bound hd.le _ _ _).trans ?_)
  rw [toll, div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have ht := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) (norm_nonneg g)
  linarith

omit [NormedSpace ℝ X] [ProperSpace X] in
theorem phase_slot [IsProbabilityMeasure P] (g : Phase X) (u : ℝ≥0) :
    Integrable (fun p => g (p u)) P :=
  int_bounded (g.continuous.measurable.comp (slot_meas _)) fun _ => phase_le _ _

omit [NormedSpace ℝ X] [BorelSpace X] [ProperSpace X] in
theorem Canonical.phase_next (hc : Canonical A L) (g : Phase X) (u h : ℝ≥0) (z : X × ℝ) :
    (∫ p, A.T u g (p h) ∂L z) = A.T ((h+u:ℝ≥0):ℝ) g z := by
  rw [hc.at_time,NNReal.coe_add,A.add h.coe_nonneg u.coe_nonneg]

omit [NormedSpace ℝ X] [ProperSpace X] in
theorem Canonical.variance_budget (hc : Canonical A L) (g : Phase X) (u h : ℝ≥0) (z : X × ℝ)
    {F : Path X → ℝ} (hi : Integrable F (L z)) (K : ℝ)
    (he : ∀ p, F p ≤ K * ((A.T u g (p h) - A.T ((h+u:ℝ≥0):ℝ) g z)^2 +
      forwardVar A g u (p h))) :
    (∫ p, F p ∂L z) ≤ K * forwardVar A g (h+u) z := by
  have := (hc.laws z).prob
  let a := A.T ((h+u:ℝ≥0):ℝ) g z
  have hu := phase_slot (P:=L z) (A.T u (g*g)) h
  have hv := (phase_slot (P:=L z) (A.T u g) h).const_mul (2*a)
  have hsub : Integrable (fun p => A.T u (g*g) (p h) - 2*a*A.T u g (p h)) (L z) := hu.sub hv
  have hw := integrable_const (μ:=L z) (a^2)
  refine (integral_mono hi (((hu.sub hv).add hw).const_mul K) fun p => ?_).trans_eq ?_
  · refine (he p).trans_eq ?_
    change _ = K * (A.T u (g*g) (p h) - 2*a*A.T u g (p h)+a^2)
    unfold forwardVar a
    ring
  · rw [integral_const_mul]
    congr 1
    change (∫ p, A.T u (g*g) (p h) - 2*a*A.T u g (p h)+a^2 ∂L z) = _
    rw [integral_add hsub hw,integral_sub hu hv, integral_const_mul, hc.phase_next,
      hc.phase_next,integral_const,probReal_univ,one_smul]
    unfold forwardVar a
    ring

#print axioms excess_price
#print axioms phase_slot
#print axioms Canonical.phase_next
#print axioms Canonical.variance_budget

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {L : Family X} {P : Measure (Path X)}
    {C B R δ ε c t s : ℝ} {g f : Phase X}
    {r u h : ℝ≥0} {m n i : ℕ} {z x : X × ℝ}
    {K : X → Measure (X × ℝ)} {du : Measure ℝ≥0}

structure ShortWindow (A : Action (Phase X)) (g : Phase X) (δ : ℝ) (r : ℝ≥0) : Prop where
  close : ∀ u ≤ r, ∀ z, |A.T (u:ℝ≥0) g z - g z| ≤ δ/4
  price : ∀ u ≤ r, ∀ z, toll g δ * forwardVar A g u z ≤ δ

theorem tick_monotone (h : ℝ≥0) : Monotone (tick h) :=
  fun _ _ hn => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by positivity)

theorem shrinking_nn {p : ℝ≥0 → Prop} (hp : ∀ᶠ r in 𝓝 (0:ℝ≥0), p r) :
    ∀ᶠ r in 𝓝 (0:ℝ≥0), ∀ u ≤ r, p u := by
  obtain ⟨ε,he,hε⟩ := Metric.eventually_nhds_iff.mp hp
  refine Metric.eventually_nhds_iff.mpr ⟨ε,he,fun r hr u hu => hε ?_⟩
  change dist (r:ℝ) (0:ℝ) < ε at hr
  change dist (u:ℝ) (0:ℝ) < ε
  simpa [Real.dist_eq,abs_of_nonneg u.coe_nonneg] using
    (show (u:ℝ) < ε from (NNReal.coe_le_coe.mpr hu).trans_lt
      (by simpa [Real.dist_eq,abs_of_nonneg r.coe_nonneg] using hr))

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem phase_zero (A : Action (Phase X)) (g : Phase X) :
    Tendsto (fun u : ℝ≥0 => A.T u g) (𝓝 0) (𝓝 g) := by
  have ht : Tendsto (fun u : ℝ≥0 => (u:ℝ)) (𝓝 0) (𝓝[Ici 0] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun u => u.coe_nonneg⟩
    simpa using NNReal.continuous_coe.tendsto (0:ℝ≥0)
  simpa only [A.unit,Function.comp_def] using ((A.cont g) 0 le_rfl).tendsto.comp ht

omit [NormedSpace ℝ X] [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem short_windows (A : Action (Phase X)) (g : Phase X) (hd : 0 < δ) :
    ∀ᶠ r in 𝓝 (0:ℝ≥0), ShortWindow A g δ r := by
  have ha := (phase_zero A g).sub_const g
  have hv := (((phase_zero A (g*g)).sub ((phase_zero A g).mul (phase_zero A g))).norm).const_mul
    (toll g δ)
  rw [sub_self] at ha
  simp only [sub_self,norm_zero,mul_zero] at hv
  filter_upwards [shrinking_nn (ha.norm.eventually_le_const
    (by rw [norm_zero]; positivity : ‖(0:Phase X)‖ < δ/4)),
    shrinking_nn (hv.eventually_le_const hd)] with r h₁ h₂
  refine ⟨fun u hu z => (phase_le (A.T u g-g) z).trans (h₁ u hu), fun u hu z => ?_⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by unfold toll; positivity)) (h₂ u hu)
  rw [forwardVar,pow_two]
  exact (le_abs_self _).trans (phase_le (A.T u (g*g)-A.T u g*A.T u g) z)

#print axioms tick_monotone
#print axioms shrinking_nn
#print axioms phase_zero
#print axioms short_windows

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {L : Family X} {P : Measure (Path X)}
    {C B R δ ε c t s : ℝ} {g f : Phase X}
    {r u h : ℝ≥0} {m n i : ℕ} {z x : X × ℝ}
    {K : X → Measure (X × ℝ)} {du : Measure ℝ≥0}

omit [NormedSpace ℝ X] [ProperSpace X] in
theorem first_excess_meas (g : Phase X) (δ : ℝ) (z : X × ℝ) (h : ℝ≥0) :
    Measurable (fun p : Path X => excess g δ z (p h)) :=
  (((g.continuous.measurable.comp (slot_meas _)).sub_const _).sub_const _).max measurable_const

omit [NormedSpace ℝ X] [ProperSpace X] in
theorem first_excess_int [IsProbabilityMeasure P] (g : Phase X)
    (hd : 0 ≤ δ) (z : X × ℝ) (h : ℝ≥0) :
    Integrable (fun p => excess g δ z (p h)) P :=
  int_bounded (first_excess_meas _ _ _ _) fun _ => excess_bound hd _ _ _

omit [NormedSpace ℝ X] [ProperSpace X] in
theorem Canonical.mean_int (hc : Canonical A L) (hl : Measurable L)
    [IsProbabilityMeasure P] (g : Phase X) (hd : 0 ≤ δ) (h : ℝ≥0) (n : ℕ) :
    Integrable (fun p => crossingMean L g δ h n (p h)) P := by
  apply int_bounded ((hc.avg_meas hl (crossings_meas g δ h n)).comp (slot_meas h))
    (B:=n * (2*‖g‖))
  intro p
  have := (hc.laws (p h)).prob
  exact int_cap (crossings_bound g hd h n)

omit [NormedSpace ℝ X] in
theorem Canonical.crossing_price (hc : Canonical A L) (hl : Measurable L)
    (hd : 0 < δ) (hw : ShortWindow A g δ r) (h : ℝ≥0)
    (m : ℕ) (ht : tick h m ≤ r) (z : X × ℝ) :
    crossingMean L g δ h m z ≤ toll g δ * forwardVar A g (tick h m) z := by
  induction m generalizing z with
  | zero =>
    simp [crossingMean,meshAvg,crossings,forwardVar,tick,A.unit,pow_two]
  | succ m ih =>
    have := (hc.laws z).prob
    have hm := (tick_monotone h (Nat.le_succ m)).trans ht
    rw [hc.crossing_mean hl _ hd.le,tick_succ]
    rw [tick_succ] at ht
    refine hc.variance_budget _ _ _ _
      ((first_excess_int g hd.le z h).add (hc.mean_int hl g hd.le h m)) _ fun p => ?_
    rw [mul_add]
    exact add_le_add (excess_price hd (hw.close _ ht z) (hw.close _ hm (p h))) (ih hm _)

omit [NormedSpace ℝ X] in
theorem Canonical.crossing_cap (hc : Canonical A L) (hl : Measurable L)
    (hd : 0 < δ) (hw : ShortWindow A g δ r) (ht : tick h m ≤ r) (z : X × ℝ) :
    |crossingMean L g δ h m z| ≤ δ := by
  rw [abs_of_nonneg (show 0 ≤ crossingMean L g δ h m z from
    integral_nonneg (crossings_nonneg g δ h m))]
  exact (hc.crossing_price hl hd hw h m ht z).trans (hw.price _ ht z)

#print axioms first_excess_meas
#print axioms first_excess_int
#print axioms Canonical.mean_int
#print axioms Canonical.crossing_price
#print axioms Canonical.crossing_cap

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {L : Family X} {P : Measure (Path X)}
    {C B R δ ε c t s : ℝ} {g f : Phase X}
    {r u h : ℝ≥0} {m n i : ℕ} {z x : X × ℝ}
    {K : X → Measure (X × ℝ)} {du : Measure ℝ≥0}

omit [NormedSpace ℝ X] [ProperSpace X] in
theorem crossing_cond [IsProbabilityMeasure P] (hd : 0 < δ)
    (ha : 0 ≤ s) (hb : s ≤ 2*‖g‖)
    (hp : (∫ p, crossings g δ h m p ∂P) ≤ δ)
    (ht : (∫ p, (crossings g δ h m p)^2 ∂P) ≤
      (2*‖g‖+2*δ) * (∫ p, crossings g δ h m p ∂P)) :
    (∫ p, (s+crossings g δ h m p)^2 ∂P) ≤
      (2*‖g‖+2*δ) * (s + ∫ p, crossings g δ h m p ∂P) := by
  have hi := int_bounded (M:=P) (crossings_meas g δ h m) (crossings_bound g hd.le h m)
  have hj : Integrable (fun p => s^2+2*s*crossings g δ h m p) P :=
    (integrable_const _).add (hi.const_mul _)
  simp_rw [add_sq]
  rw [integral_add hj (crossings_int g hd.le _ _ _),
    integral_add (integrable_const _) (hi.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul]
  nlinarith only [ht,mul_le_mul_of_nonneg_left hp ha,mul_le_mul_of_nonneg_left hb ha]

omit [NormedSpace ℝ X] in
theorem Canonical.crossing_second (hc : Canonical A L) (hl : Measurable L)
    (hd : 0 < δ) (hw : ShortWindow A g δ r) (h : ℝ≥0)
    (m : ℕ) (ht : tick h m ≤ r) (z : X × ℝ) :
    (∫ p, (crossings g δ h m p)^2 ∂L z) ≤
      (2*‖g‖+2*δ) * crossingMean L g δ h m z := by
  induction m generalizing z with
  | zero => simp [crossingMean,meshAvg,crossings]
  | succ m ih =>
    have := (hc.laws z).prob
    have hm := (tick_monotone h (Nat.le_succ m)).trans ht
    let J := fun p : Path X => ∫ q,
      (excess g δ z (p h) + crossings g δ h m q)^2 ∂L (p h)
    have hm' : Measurable J := by
      let k : Kernel (Path X) (Path X) := ⟨fun p => L (p h), hl.comp (slot_meas _)⟩
      have : IsMarkovKernel k := ⟨fun p => (hc.laws _).prob⟩
      have he := (((first_excess_meas g δ z h).comp measurable_fst).add
        ((crossings_meas g δ h m).comp measurable_snd)).pow_const (2:ℕ)
      exact (he.stronglyMeasurable.integral_kernel_prod_right' (κ:=k)).measurable
    have hi : Integrable J (L z) := by
      refine int_bounded hm' (B:=(2*‖g‖+m*(2*‖g‖))^2) fun p => ?_
      have := (hc.laws (p h)).prob
      apply int_cap
      intro q
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_add_le _ _).trans
        (add_le_add (excess_bound hd.le _ _ _) (crossings_bound _ hd.le _ _ _))) _
    rw [hc.crossing_rec hl _ hd.le, hc.crossing_mean hl _ hd.le,← integral_const_mul]
    refine integral_mono hi (((first_excess_int g hd.le z h).add
      (hc.mean_int hl g hd.le h m)).const_mul _) fun p => ?_
    have := (hc.laws (p h)).prob
    exact crossing_cond hd (le_max_right _ _) (le_of_abs_le (excess_bound hd.le _ _ _))
      (le_of_abs_le (hc.crossing_cap hl hd hw hm _)) (ih hm _)

#print axioms crossing_cond
#print axioms Canonical.crossing_second

end NonLocalLib.Application.H5Path
