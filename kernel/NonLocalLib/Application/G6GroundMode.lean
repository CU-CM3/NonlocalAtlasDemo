module

public import NonLocalLib.Application.G6ClusterLimits
public import NonLocalLib.Application.G6SegmentIdentity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Zero weak gradient on a connected domain and the two ground modes
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
variable {z : ℕ → E} {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E}
open Module SamplingLimit
attribute [local instance] pointsLaw_prob

open scoped RealInnerProductSpace

open Metric
open NonLocalLib.Kernel.BondScale
open scoped ContDiff
variable {m : Bool} {u v : E → ℝ} {g j : E → E}

theorem constant_gradient (D : Set E) (c : ℝ) :
    Gradient D (fun _ => c) (0 : E → E) := by
  refine ⟨MemLp.zero,fun z => ⟨by simp,fun f hf => ?_⟩⟩
  have hm : Continuous (fderiv ℝ f) := hf.regular.continuous_fderiv (by simp)
  have hi : Integrable (diff f z) volume :=
    (hm.clm_apply (continuous_const (y:=z))).integrable_of_hasCompactSupport
      ((hf.compact.fderiv ℝ).comp_left (g:=fun w : E →L[ℝ] ℝ => w z) rfl)
  have he := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f:=f) (g:=fun _ => c) (v:=z) (hi.mul_const c) (by simp)
    ((hf.regular.continuous.integrable_of_hasCompactSupport hf.compact).mul_const c)
    (fun x _ => hf.regular.differentiable (by simp) x) (fun _ _ => differentiableAt_const _)
  simpa [diff] using he

theorem Gradient.replace (hg : Gradient D u g)
    (he : ∀ᵐ x ∂volume, x ∈ D → g x = 0) : Gradient D u (0 : E → E) := by
  refine ⟨MemLp.zero,fun z => ⟨by simp,fun f hf => ?_⟩⟩
  rw [← (hg.deriv z).parts f hf]
  apply integral_congr_ae
  filter_upwards [he] with x hx
  by_cases hd : x ∈ D
  · rw [hx hd];rfl
  have hz : f x = 0 := by
    by_contra hh
    exact hd (hf.inside (subset_tsupport f hh))
  simp [hz]

#print axioms constant_gradient
#print axioms Gradient.replace

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
variable {z : ℕ → E} {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E}
open Module SamplingLimit
attribute [local instance] pointsLaw_prob

open scoped RealInnerProductSpace

open Metric
open NonLocalLib.Kernel.BondScale
open scoped ContDiff
variable {m : Bool} {u v : E → ℝ} {g j : E → E}

def Plateau (u : E → ℝ) (c : ℝ) : Set E :=
  {x | ∃ B : Set E, IsOpen B ∧ x ∈ B ∧ ∀ᵐ y ∂volume, y ∈ B → u y = c}

theorem local_constant (hu : Square u) (hm : Measurable u) (hd : IsOpen D)
    (hg : Gradient D u (0 : E → E)) {x : E} (hx : x ∈ D) :
    ∃ c, x ∈ Plateau u c := by
  obtain ⟨r,hr,hB⟩ := Metric.isOpen_iff.mp hd x hx
  let B := ball x r
  let R : E → E → Prop := fun h z => z ∈ B → z+h ∈ B → u (z+h) = u z
  have hR : MeasurableSet {p : E × E | R p.1 p.2} := by
    have hb : MeasurableSet B := measurableSet_ball
    have he : Measurable (fun p : E × E => p.2+p.1) := measurable_snd.add measurable_fst
    exact (measurable_snd hb).imp ((he hb).imp
      (measurableSet_eq_fun (hm.comp he) (hm.comp measurable_snd)))
  have hpath (h : E) : ∀ᵐ z ∂volume, R h z := by
    filter_upwards [hg.path_identity hu hd h] with z hz h1 h2
    have ha : z ∈ strip D h := by
      intro t ht
      exact hB (by simpa only [add_sub_cancel_left] using
        (convex_ball x r).add_smul_sub_mem h1 h2 ht)
    have he := hz ha
    simpa [pathMean,sub_eq_zero] using he
  have hf : ∀ᵐ z ∂volume, ∀ᵐ h ∂volume, R h z :=
    (Measure.ae_ae_comm (p:=R) hR).mp (Eventually.of_forall hpath)
  have he : ∃ z ∈ B, ∀ᵐ h ∂volume, R h z := by
    by_contra hh
    exact (isOpen_ball.measure_pos volume ⟨x,mem_ball_self hr⟩).ne'
      (measure_mono_null (show B ⊆ {z | ¬ ∀ᵐ h ∂volume, R h z} from
        fun z hz hf' => hh ⟨z,hz,hf'⟩) (ae_iff.mp hf))
  obtain ⟨z,hz,hf'⟩ := he
  refine ⟨u z,B,isOpen_ball,mem_ball_self hr,?_⟩
  filter_upwards [(measurePreserving_sub_right volume z).quasiMeasurePreserving.ae hf'] with y hy hy'
  have hzy : z + (y-z) = y := add_sub_cancel _ _
  simpa only [hzy] using hy hz (by rw [hzy];exact hy')

theorem open_plateau (u : E → ℝ) (c : ℝ) : IsOpen (Plateau u c) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro x ⟨B,hB,hx,he⟩
  exact ⟨B,fun y hy => ⟨B,hB,hy,he⟩,hB,hx⟩

theorem overlap {x : E} {c d : ℝ} (hc : x ∈ Plateau u c) (hd : x ∈ Plateau u d) : c = d := by
  obtain ⟨B,hB,hx,he⟩ := hc
  obtain ⟨A,hA,hy,hf⟩ := hd
  by_contra hn
  have hz : ∀ᵐ y ∂volume, y ∉ B ∩ A := by
    filter_upwards [he,hf] with y he' hf' hm
    exact hn ((he' hm.1).symm.trans (hf' hm.2))
  exact ((hB.inter hA).measure_pos volume ⟨x,hx,hy⟩).ne' (by simpa using ae_iff.mp hz)

theorem constant_on (hu : Square u) (hm : Measurable u) (hd : IsOpen D)
    (hc : IsConnected D) (hg : Gradient D u (0 : E → E)) :
    ∃ c, ∀ᵐ x ∂volume, x ∈ D → u x = c := by
  obtain ⟨x,hx⟩ := hc.nonempty
  obtain ⟨c,hc'⟩ := local_constant hu hm hd hg hx
  let B := ⋃ d : {d : ℝ // d ≠ c}, Plateau u d
  have hB : IsOpen B := isOpen_iUnion fun _ => open_plateau _ _
  have hs : D ⊆ Plateau u c ∪ B := by
    intro y hy
    obtain ⟨d,hd'⟩ := local_constant hu hm hd hg hy
    by_cases he : d = c
    · exact Or.inl (he ▸ hd')
    exact Or.inr (mem_iUnion.mpr ⟨⟨d,he⟩,hd'⟩)
  have sub : D ⊆ Plateau u c := by
    intro y hy
    by_contra hn
    obtain ⟨z,_,h1,h2⟩ := hc.isPreconnected _ _ (open_plateau _ _) hB hs
      ⟨x,hx,hc'⟩ ⟨y,hy,(hs hy).resolve_left hn⟩
    obtain ⟨d,hd'⟩ := mem_iUnion.mp h2
    exact d.property (overlap hd' h1)
  choose A ha hx' he using fun y : D => sub y.property
  obtain ⟨J,hJ,hcov⟩ := (HereditarilyLindelofSpace.isLindelof D).elim_countable_subcover
    A ha (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx' _⟩)
  refine ⟨c,?_⟩
  have hq : ∀ᵐ y ∂volume, ∀ i ∈ J, y ∈ A i → u y = c :=
    (ae_ball_iff hJ).mpr fun i _ => he i
  filter_upwards [hq] with y hy h
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp (hcov h)
  exact hy i hi hi'

#print axioms local_constant
#print axioms open_plateau
#print axioms overlap
#print axioms constant_on

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
variable {z : ℕ → E} {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E}
open Module SamplingLimit
attribute [local instance] pointsLaw_prob

open NonLocalLib.Kernel.VariationalSpectrum NonLocalLib.Kernel.GraphOperator
open scoped RealInnerProductSpace

open Neumann
open scoped ContDiff
variable {m : Bool} {u v : E → ℝ} {g j : E → E}

def ground (h : Region D μ ρ a b) (m : Bool) : Lp ℝ 2 μ :=
  (restore_mem h m (memLp_const (1:ℝ))).toLp _

theorem ground_rep (h : Region D μ ρ a b) (m : Bool) :
    ⇑(ground h m) =ᵐ[μ] restore D ρ m (fun _ => 1) :=
  (restore_mem h m (memLp_const (1:ℝ))).coeFn_toLp

theorem ground_positive (h : Region D μ ρ a b) (m : Bool) :
    ∀ᵐ x ∂μ, 0 < ground h m x := by
  filter_upwards [ground_rep h m,h.concentrated] with x he hx
  rw [he]
  cases m
  · exact zero_lt_one
  simp only [restore,ite_eq_left,indicator_of_mem hx,mul_one]
  exact Real.sqrt_pos.mpr (h.lower.trans_le (h.limits x hx).1)

theorem ground_ne (h : Region D μ ρ a b) (m : Bool) : ground h m ≠ 0 := by
  intro he
  have hp := ground_positive h m
  rw [he] at hp
  obtain ⟨_,hp',hz⟩ := (hp.and (Lp.coeFn_zero ℝ 2 μ)).exists
  exact hp'.ne (Eq.symm hz)

theorem ground_graph (h : Region D μ ρ a b) (m : Bool) :
    (ground h m,0) ∈ weakSpace h m := by
  refine ⟨0,(constant_gradient D 1).change ?_,?_⟩
  · filter_upwards [arg_eq h m (ground_rep h m)] with x he hx
    exact ((he hx).trans (restore_inverse h m _ hx)).symm
  change ⇑(0 : Lp E 2 (volume : Measure E)) =ᵐ[volume] D.indicator ρ • (0:E → E)
  rw [smul_zero]
  exact Lp.coeFn_zero _ _ _

theorem null_line (h : Region D μ ρ a b) (m : Bool) {y : Lp ℝ 2 μ}
    (he : (y,0) ∈ weakSpace h m) : ∃ c : ℝ, y = c • ground h m := by
  obtain ⟨g,hg,hw⟩ := he
  change Gradient D (argument ρ m y) g at hg
  change ⇑(0 : Lp E 2 (volume : Measure E)) =ᵐ[volume] D.indicator ρ • g at hw
  have hz : ∀ᵐ x ∂volume, x ∈ D → g x = 0 := by
    filter_upwards [hw,(Lp.coeFn_zero E 2 (volume : Measure E))] with x hx hc hd
    rw [hc,Pi.zero_apply] at hx
    change 0 = D.indicator ρ x • g x at hx
    rw [indicator_of_mem hd] at hx
    exact (smul_eq_zero.mp hx.symm).resolve_left (h.lower.trans_le (h.limits _ hd).1).ne'
  have hu := arg_mem h m (Lp.memLp y)
  have hv := (hg.replace hz).change (h.inside_ae (h.rep_eq hu).symm)
  obtain ⟨c,hc⟩ := constant_on (h.square hu) (h.rep_meas hu) h.domain h.connected hv
  have ht : ∀ᵐ x ∂μ, x ∈ D → rep D μ (argument ρ m y) x = c := by
    have ha : μ ≪ volume := by rw [h.law]; exact withDensity_absolutelyContinuous _ _
    exact ha.ae_le hc
  refine ⟨c,Lp.ext ?_⟩
  filter_upwards [ht,h.rep_eq hu,h.concentrated,Lp.coeFn_smul c (ground h m),
    ground_rep h m] with x hx hm hd hs hr
  rw [hs,Pi.smul_apply,hr,smul_eq_mul]
  have hh := hm.symm.trans (hx hd)
  cases m
  · change y x = c*1
    rw [mul_one]
    exact hh
  change y x / Real.sqrt (ρ x) = c at hh
  change y x = c*(Real.sqrt (D.indicator ρ x)*1)
  rw [mul_one,indicator_of_mem hd]
  exact (div_eq_iff (Real.sqrt_pos.mpr (h.lower.trans_le (h.limits _ hd).1)).ne').mp hh

#print axioms ground_rep
#print axioms ground_positive
#print axioms ground_ne
#print axioms ground_graph
#print axioms null_line

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
variable {z : ℕ → E} {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E}
open Module SamplingLimit
attribute [local instance] pointsLaw_prob

open NonLocalLib.Kernel.VariationalSpectrum NonLocalLib.Kernel.GraphOperator
open scoped RealInnerProductSpace

open Neumann
open scoped ContDiff
variable {m : Bool} {u v : E → ℝ} {g j : E → E}

variable {S : Sampling μ (pointsLaw z) (stepSize ε)}
    {C : Cloud S} {T : Matrices} {s : ℕ → ℝ} {F : ℕ → (E → ℝ) → ℝ}
    {c : ℝ} {A : Represents C F T s} {k : ℕ}
variable {h : Region D μ ρ a b} {L : Tower (weakSpace h m)}

theorem first_zero (L : Tower (weakSpace h m)) : L.r 0 = 0 := by
  have ha : ground h m ∈ (L.A 0)ᗮ := by simp [L.zero]
  have hb := (L.small 0).lower _ ha _ (ground_graph h m)
  rw [norm_zero,zero_pow (by decide : 2 ≠ 0)] at hb
  apply le_antisymm _ (L.small 0).nonneg
  exact nonpos_of_mul_nonpos_left hb (sq_pos_of_pos (norm_pos_iff.mpr (ground_ne h m)))

theorem at_zero (L : Tower (weakSpace h m)) {y : Lp ℝ 2 μ} (hy : y ∈ L.space 0) :
    ∃ c : ℝ, y = c • ground h m := by
  obtain ⟨v,hv⟩ := L.equation hy
  have hp := hv.pair
  rw [zero_mul] at hp
  have he := norm_eq_zero.mp (sq_eq_zero_iff.mp hp)
  exact null_line h m (he ▸ hv.1)

theorem null_nonvanishing (L : Tower (weakSpace h m)) {y : Lp ℝ 2 μ}
    (hy : y ∈ L.space (L.r 0)) (hn : ‖y‖ = 1) :
    ∀ᵐ x ∂μ, y x ≠ 0 := by
  rw [first_zero] at hy
  obtain ⟨c,rfl⟩ := at_zero L hy
  have hc : c ≠ 0 := fun hz => by simp [hz] at hn
  filter_upwards [Lp.coeFn_smul c (ground h m),ground_positive h m] with x he hx
  rw [he,Pi.smul_apply,smul_eq_mul]
  exact mul_ne_zero hc hx.ne'

theorem next_positive (L : Tower (weakSpace h m)) : 0 < L.r 1 := by
  apply lt_of_le_of_ne (L.small 1).nonneg
  intro he
  have h0 : ∃ c : ℝ, L.x 0 = c • ground h m := by
    have hh := (L.law 0).pair
    rw [first_zero,zero_mul] at hh
    have hv := norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
    exact null_line h m (hv ▸ (L.law 0).1)
  have h1 : ∃ d : ℝ, L.x 1 = d • ground h m := by
    have hh := (L.law 1).pair
    rw [← he,zero_mul] at hh
    have hv := norm_eq_zero.mp (sq_eq_zero_iff.mp hh)
    exact null_line h m (hv ▸ (L.law 1).1)
  obtain ⟨c,hc⟩ := h0
  obtain ⟨d,hd⟩ := h1
  have hc' : c ≠ 0 := by
    intro hh
    have := L.unit 0
    simp [hc,hh] at this
  have hd' : d ≠ 0 := by
    intro hh
    have := L.unit 1
    simp [hd,hh] at this
  have H := L.orthonormal.inner_eq_zero (by decide : (0:ℕ) ≠ 1)
  rw [hc,hd,real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq] at H
  exact mul_ne_zero hc' (mul_ne_zero hd' (pow_ne_zero _ (norm_ne_zero_iff.mpr (ground_ne h m)))) H

open NonLocalLib.Application.G6.Clustering
variable {I : Type*} [Fintype I] [Nonempty I] [LinearOrder I] {p : I → ℕ}
    {f : ℕ → I → E → ℝ} {v : ℕ → I → Coordinates I} {l : ℕ → E → I}

omit [LinearOrder I] [Nonempty I] [Fintype I] in
theorem with_ground {U : I → Lp ℝ 2 μ} (hu : GoodModes L p U)
    (hz : 0 ∈ range p) : Regular m U := by
  intro _
  obtain ⟨i,hi⟩ := hz
  have hmem := hu.2 i
  rw [hi] at hmem
  filter_upwards [null_nonvanishing L hmem (hu.1.norm_eq_one i)] with x hx he
  exact hx (congrArg (fun y : Coordinates I => y i) he)

theorem Comparison.including_first (V : Comparison A (weakForm D ρ m) c)
    (L : Tower (weakSpace h m)) (hp : Function.Injective p) (hz : 0 ∈ range p) :
    ClusteringLimit A L p :=
  V.partition_limit L hp (fun _ hu => with_ground hu hz)

#print axioms first_zero
#print axioms at_zero
#print axioms null_nonvanishing
#print axioms next_positive
#print axioms with_ground
#print axioms Comparison.including_first

end NonLocalLib.Application.G6.Physical
