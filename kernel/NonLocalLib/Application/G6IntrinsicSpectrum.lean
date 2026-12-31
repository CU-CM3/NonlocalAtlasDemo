module

public import Mathlib.Probability.Independence.InfinitePi
public import NonLocalLib.Application.G6ContinuumLevels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The continuum spectrum depends only on the domain and the density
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

open NonLocalLib.Kernel.VariationalSpectrum NonLocalLib.Kernel.GraphOperator
open scoped RealInnerProductSpace

open Neumann
open scoped ContDiff
variable {m : Bool} {u v : E → ℝ} {g j : E → E}

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The canonical countable product is one realization of the sampling hypothesis. -/
theorem product_draws (μ : Measure E) [IsProbabilityMeasure μ] :
    Draws (Measure.infinitePi (fun _ : ℕ => μ)) μ (fun i z => z i) := by
  exact ⟨measurePreserving_eval_infinitePi (fun _ : ℕ => μ),
    ProbabilityTheory.iIndepFun_infinitePi (P:=fun _ : ℕ => μ)
      (X:=fun _ : ℕ => @id E) (fun _ => measurable_id)⟩

theorem bandwidth_witness {d : ℕ} (hd : 0 < d) : ∃ ε, Bandwidth d ε := by
  let r := cloudRate d
  let ε n := if 0 < r n then Real.sqrt (r n) else 1
  have ht : Tendsto (fun n => Real.sqrt (r n)) atTop (𝓝 0) := by
    simpa [r] using (vanishing_rate hd).sqrt
  have hp : ∀ᶠ n in atTop, 0 < r n := positive_rate _
  refine ⟨ε,fun n _ => ?_,ht.congr' ?_,ht.congr' ?_⟩
  · unfold ε
    split
    · exact Real.sqrt_pos.mpr ‹_›
    exact zero_lt_one
  · filter_upwards [hp] with n hn
    exact (ite_eq_left hn).symm
  filter_upwards [hp] with n hn
  change Real.sqrt (r n) = r n / ε n
  unfold ε
  rw [ite_eq_left hn,eq_div_iff (Real.sqrt_pos.mpr hn).ne',
    Real.mul_self_sqrt hn.le]

theorem tent_profile (d : ℕ) : RadialData (fun t => max (1-t) 0) d := by
  refine ⟨fun _ _ => le_max_right _ _,by norm_num,
    ((continuous_const.sub continuous_id).max continuous_const).continuousWithinAt,?_,?_⟩
  · intro s _ t _ h
    exact max_le_max (sub_le_sub_left h _) le_rfl
  let f := fun r : ℝ => r^(d+1) * max (1-r) 0
  have hf : Continuous f := (continuous_id.pow _).mul
    ((continuous_const.sub continuous_id).max continuous_const)
  have hi : IntegrableOn f (Icc 0 1) volume := hf.integrableOn_Icc
  have hm := (integrable_indicator_iff measurableSet_Icc).mpr hi
  apply (hm.integrableOn (s:=Ioi 0)).congr
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  by_cases hs : x ≤ 1
  · exact indicator_of_mem (show x ∈ Icc (0:ℝ) 1 from ⟨le_of_lt hx,hs⟩) f
  rw [indicator_of_notMem (show x ∉ Icc (0:ℝ) 1 from fun h => hs h.2)]
  simp [max_eq_right (sub_nonpos.mpr (not_le.mp hs).le)]

#print axioms product_draws
#print axioms bandwidth_witness
#print axioms tent_profile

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

/-- The only input is the continuum domain and density. The spaces do
not depend on the approximating cloud, choice of basis or radial profile. -/
def Intrinsic (h : Region D μ ρ a b) (m : Bool) : Prop :=
  Tight (weakSpace h m) ∧ Nonempty (Tower (weakSpace h m)) ∧
  ∀ L M : Tower (weakSpace h m), L.r = M.r ∧ L.space = M.space ∧
    Tendsto L.r atTop atTop ∧ ∀ r : ℝ,
      (r ∈ range L.r ↔ ∃ y w, y ≠ 0 ∧ Equation (weakSpace h m) r y w) ∧
      FiniteDimensional ℝ (L.space r) ∧
      finrank ℝ (L.space r) = Nat.card {i // L.r i = r}

theorem Comparison.intrinsic (V : Comparison A (weakForm D ρ m) c)
    (h : Region D μ ρ a b) : Intrinsic h m := by
  obtain ⟨ht,hN⟩ := V.spectrum h
  refine ⟨ht,hN,fun L M => ⟨?_,?_,?_,fun r => ⟨?_,L.multiplicity ht r⟩⟩⟩
  · funext i
    exact mul_left_cancel₀ V.positive.ne' (tendsto_nhds_unique (V.values L i) (V.values M i))
  · funext r
    apply le_antisymm
    · intro y hy
      obtain ⟨w,hw⟩ := L.equation hy
      exact M.identify ht hw
    intro y hy
    obtain ⟨w,hw⟩ := M.equation hy
    exact L.identify ht hw
  · apply tendsto_atTop.mpr
    intro r
    obtain ⟨i,hi⟩ := L.gap ht r
    exact (eventually_ge_atTop i).mono fun _ hj => hi.le.trans (L.ordered hj)
  constructor
  · rintro ⟨i,rfl⟩
    refine ⟨L.x i,L.v i,?_,L.law i⟩
    exact norm_ne_zero_iff.mp (by rw [L.unit];exact one_ne_zero)
  rintro ⟨y,w,hy,he⟩
  by_contra hn
  have hh := L.identify ht he
  have hq : range (fun i : {i // L.r i = r} => L.x i) = ∅ :=
    eq_empty_of_forall_notMem fun _ ⟨i,_⟩ => hn ⟨i,i.property⟩
  rw [Tower.space,hq,Submodule.span_empty,Submodule.mem_bot] at hh
  exact hy hh

theorem intrinsic (h : Region D μ ρ a b) : Intrinsic h false ∧ Intrinsic h true := by
  let := h.nontrivial
  obtain ⟨ε,hε⟩ := bandwidth_witness (show 0 < finrank ℝ E from
    lt_of_lt_of_le (by decide : 0 < 2) h.dimension)
  obtain ⟨u,hu⟩ := exists_ne (0:E)
  have he : ‖‖u‖⁻¹ • u‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
  obtain ⟨_,hs⟩ := (sampled h (product_draws μ)).exists
  obtain ⟨S,C,_,_⟩ := hs ε hε
  obtain ⟨p,q⟩ := joint_spectra h C (tent_profile _) he
  exact ⟨p.intrinsic h,q.intrinsic h⟩

#print axioms Comparison.intrinsic
#print axioms intrinsic

end NonLocalLib.Application.G6.Physical
