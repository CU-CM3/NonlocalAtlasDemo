module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import NonLocalLib.Application.G6WeakSpaces
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Localized test functions, construction and convergence of the levels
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

theorem Test.weak (hf : Test D u) : Gradient D u (gradient u) := by
  let R := (InnerProductSpace.toDual ℝ E).symm
  have hc : Continuous (gradient u) := R.continuous.comp
    (hf.regular.continuous_fderiv (by simp))
  have hs : HasCompactSupport (gradient u) :=
    (hf.compact.fderiv ℝ).comp_left (map_zero R)
  have hm := hc.memLp_of_hasCompactSupport (p:=2) (μ:=volume) hs
  refine ⟨hm,fun z => ⟨hm.const_inner z,fun f h => ?_⟩⟩
  simp_rw [real_inner_comm (gradient u _) z,inner_gradient_left]
  exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    ((h.direction z).integrable_mul hf.mem) (h.mem.integrable_mul (hf.direction z))
    (h.mem.integrable_mul hf.mem)
    (fun _ _ => h.regular.differentiable (by simp) _)
    (fun _ _ => hf.regular.differentiable (by simp) _)

theorem Region.sites (h : Region D μ ρ a b) (n : ℕ) :
    ∃ p : Fin n → E, Function.Injective p ∧ ∀ i, p i ∈ D := by
  let := h.nontrivial
  have hD : D.Infinite := by
    intro hf
    have hz : μ D = 0 := by
      rw [h.law]
      exact withDensity_absolutelyContinuous _ _ (hf.countable.measure_zero _)
    have hu : μ D = μ univ := measure_congr (by
      filter_upwards [h.concentrated] with x hx
      simp [hx])
    rw [measure_univ] at hu
    exact one_ne_zero (hu.symm.trans hz)
  let p := hD.natEmbedding D
  exact ⟨fun i => p i.val,fun _ _ he => Fin.ext (p.injective (Subtype.ext he)),
    fun i => (p i.val).property⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem test_sites {I : Type*} [Fintype I] {p : I → E} (hp : Function.Injective p)
    (hD : IsOpen D) (hi : ∀ i, p i ∈ D) (i : I) :
    ∃ f, Test D f ∧ f (p i) = 1 ∧ ∀ j, j ≠ i → f (p j) = 0 := by
  let V := p '' {j | j ≠ i}
  have hc : IsClosed V := ((Set.toFinite _).image p).isClosed
  have h : D ∩ Vᶜ ∈ 𝓝 (p i) := by
    refine inter_mem (hD.mem_nhds (hi i)) (hc.isOpen_compl.mem_nhds ?_)
    rintro ⟨j,hj,he⟩
    exact hj (hp he)
  obtain ⟨f,hf,hs,hr,_,he⟩ := exists_contDiff_tsupport_subset (n:=⊤) h
  refine ⟨f,⟨hr,hs,hf.trans inter_subset_left⟩,he,fun j hj => ?_⟩
  by_contra hn
  exact (hf (subset_tsupport f hn)).2 ⟨j,hj,rfl⟩

theorem open_zero (hD : IsOpen D) (hu : Continuous u)
    (he : ∀ᵐ x ∂volume, x ∈ D → u x = 0) {y : E} (hy : y ∈ D) : u y = 0 := by
  by_contra hn
  have ho := hD.inter (isOpen_ne_fun hu (continuous_const (y:=(0:ℝ))))
  have hp := ho.measure_pos (volume : Measure E) ⟨y,hy,hn⟩
  apply hp.ne'
  rw [ae_iff] at he
  refine measure_mono_null ?_ he
  intro x hx
  exact fun hf => hx.2 (hf hx.1)

#print axioms Test.weak
#print axioms Region.sites
#print axioms test_sites
#print axioms open_zero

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

omit [IsProbabilityMeasure μ] in
theorem realize_test (h : Region D μ ρ a b) (m : Bool) (hf : Test D u) :
    ∃ x v, (x,v) ∈ weakSpace h m ∧ ⇑x =ᵐ[μ] restore D ρ m u := by
  have hu : MemLp u 2 μ := (h.from_volume ⟨hf.regular.continuous.measurable,hf.mem.integrable_sq⟩).1
  let hx := restore_mem h m hu
  let hv := weighted_mem h hf.weak.mem
  refine ⟨hx.toLp _,hv.toLp _,⟨gradient u,hf.weak.change ?_,hv.coeFn_toLp⟩,hx.coeFn_toLp⟩
  filter_upwards [arg_eq h m hx.coeFn_toLp] with x hh hd
  exact (restore_inverse h m u hd).symm.trans (hh hd).symm

omit [IsProbabilityMeasure μ] in
theorem independent_tests (h : Region D μ ρ a b) (m : Bool) {I : Type*} [Fintype I]
    (p : I → E) (hi : ∀ i, p i ∈ D) (f : I → E → ℝ) (hf : ∀ i, Test D (f i))
    (hp : ∀ i, f i (p i) = 1) (hq : ∀ i j, j ≠ i → f i (p j) = 0)
    (y : I → Lp ℝ 2 μ) (hy : ∀ i, ⇑(y i) =ᵐ[μ] restore D ρ m (f i)) :
    LinearIndependent ℝ y := by
  refine Fintype.linearIndependent_iff.mpr ?_
  intro c he i
  let v := fun x => ∑ j, c j * f j x
  have hs : (fun x => ∑ j, c j * restore D ρ m (f j) x) =ᵐ[μ] (0:E → ℝ) := by
    have hr := Lp.coeFn_finsetSum Finset.univ (fun j => c j • y j)
    rw [he] at hr
    filter_upwards [hr,Lp.coeFn_zero ℝ 2 μ,ae_all_iff.mpr hy,
      ae_all_iff.mpr (fun j => Lp.coeFn_smul (c j) (y j))] with x h₁ h₂ h₃ h₄
    rw [Finset.sum_apply] at h₁
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) (h₁.symm.trans h₂)
    rw [h₄,Pi.smul_apply,smul_eq_mul,h₃]
  have hv : ∀ᵐ x ∂volume, x ∈ D → v x = 0 := by
    filter_upwards [h.inside_ae hs] with x hx hd
    have hu := hx hd
    change ∑ j, c j * restore D ρ m (f j) x = 0 at hu
    cases m
    · exact hu
    have hr := Real.sqrt_pos.mpr (h.lower.trans_le (h.limits x hd).1)
    apply (mul_eq_zero.mp (show Real.sqrt (ρ x) * v x = 0 from ?_)).resolve_left hr.ne'
    simp only [v,Finset.mul_sum]
    exact Eq.trans (Finset.sum_congr rfl fun j _ => by
      simp only [restore,↓reduceIte,indicator_of_mem hd];ring) hu
  have hc : Continuous v := continuous_finsetSum _ fun j _ =>
    continuous_const.mul (hf j).regular.continuous
  have hu := open_zero h.domain hc hv (hi i)
  rw [show v (p i) = c i by
    unfold v
    rw [Finset.sum_eq_single i, hp, mul_one]
    · exact fun j _ hj => by rw [hq _ _ (Ne.symm hj),mul_zero]
    simp] at hu
  exact hu

theorem wide (h : Region D μ ρ a b) (m : Bool) : Wide (weakSpace h m) := by
  intro A hA
  let n := finrank ℝ A + 1
  obtain ⟨p,hp,hi⟩ := h.sites n
  choose f hf hl hr using test_sites hp h.domain hi
  choose y v hy he using fun i => realize_test h m (hf i)
  have hli := independent_tests h m p hi f hf hl hr y he
  by_contra! hn
  let Y : Fin n → A := fun i => ⟨y i,hn _ _ (hy i)⟩
  have hl' : LinearIndependent ℝ Y := LinearIndependent.of_comp A.subtype hli
  have hh := hl'.fintype_card_le_finrank
  rw [Fintype.card_fin] at hh
  exact (Nat.not_succ_le_self _) hh

#print axioms realize_test
#print axioms independent_tests
#print axioms wide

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

theorem Comparison.spectrum (V : Comparison A (weakForm D ρ m) c)
    (h : Region D μ ρ a b) : Tight (weakSpace h m) ∧ Nonempty (Tower (weakSpace h m)) := by
  have t := (actual h m).tight V.closed
  exact ⟨t,construct t (wide h m)⟩

omit [IsProbabilityMeasure μ] in
theorem Comparison.values (V : Comparison A (weakForm D ρ m) c)
    (L : Tower (weakSpace h m)) (k : ℕ) :
    Tendsto (fun n => s n * A.value k n) atTop (𝓝 (c * L.r k)) :=
  V.estimates.values _ _ (L.level (actual h m) k)

theorem Comparison.weak_limit (V : Comparison A (weakForm D ρ m) c)
    {u : {u : E → ℝ // MemLp u 2 μ}}
    (hu : Mode (limitForm μ (weakForm D ρ m)) (L.r k) u) :
    ‖u.property.toLp u.val‖ = 1 ∧ u.property.toLp u.val ∈ L.space (L.r k) := by
  obtain ⟨v,he⟩ := equation_of_mode (actual h m) hu (L.small k).nonneg
  exact ⟨hu.unit,L.identify (V.spectrum h).1 he⟩

def lifted (S : Sampling μ (pointsLaw z) (stepSize ε)) (n : ℕ) (v : E → ℝ) :=
  ((S.finite_mem n v).comp_measurePreserving (S.push n)).toLp (v ∘ S.move n)

theorem reference_iff (h : Region D μ ρ a b) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    (hs : ∀ n, MapsTo (S.move n) D D) (y : Lp ℝ 2 μ) (v : ℕ → E → ℝ) :
    Tendsto (fun n => tl μ (pointsLaw z (φ n)) y (v n)) atTop (𝓝 0) ↔
    Tendsto (fun n => lifted S (φ n) (v n)) atTop (𝓝 y) := by
  have hr := tl_iff (v:=v) S h.bounded.isCompact_closure
    (h.concentrated.mono fun _ hx => subset_closure hx) (cloud_in h S hs)
    hφ (by simpa using Lp.memLp y : MemLp (⇑y) (↑(2:ℕ)) μ)
  rw [hr,← lift_iff (fun n => (S.finite_mem (φ n) (v n)).comp_measurePreserving
    (S.push _)) (Lp.memLp y),Lp.toLp_coeFn]
  rfl

theorem Comparison.every_limit (V : Comparison A (weakForm D ρ m) c)
    (L : Tower (weakSpace h m)) {φ : ℕ → ℕ} (hφ : StrictMono φ)
    {v : ℕ → E → ℝ} {y : Lp ℝ 2 μ}
    (hv : ∀ᶠ n in atTop, Eigenvector C T (φ n) (A.value k (φ n)) (v n))
    (ht : Tendsto (fun n => lifted S (φ n) (v n)) atTop (𝓝 y)) :
    ‖y‖ = 1 ∧ y ∈ L.space (L.r k) := by
  let u : {u : E → ℝ // MemLp u 2 μ} := ⟨y,Lp.memLp y⟩
  have he : (limitForm μ (fun f => ENNReal.ofReal c * weakForm D ρ m f)).lift u = y :=
    Lp.toLp_coeFn _ (Lp.memLp y)
  have hm := V.gamma.mode_limit (r:=fun n => s (φ n) * A.value k (φ n)) hφ v u
    (hv.mono fun _ hv => A.mode hv.1 hv.2) ((V.values L k).comp hφ.tendsto_atTop)
    (by rw [he];exact ht)
  have hu : Mode (limitForm μ (weakForm D ρ m)) (L.r k) u :=
    hm.unscale V.positive (fun _ => rfl) (fun _ => rfl)
  have hh := V.weak_limit (L:=L) hu
  change ‖(Lp.memLp y).toLp (⇑y)‖ = 1 ∧ (Lp.memLp y).toLp (⇑y) ∈ _ at hh
  rwa [Lp.toLp_coeFn] at hh

theorem Comparison.extract (V : Comparison A (weakForm D ρ m) c) (L : Tower (weakSpace h m))
    {φ : ℕ → ℕ} (hφ : StrictMono φ) {v : ℕ → E → ℝ}
    (hv : ∀ᶠ n in atTop, Eigenvector C T (φ n) (A.value k (φ n)) (v n)) :
    ∃ (y : Lp ℝ 2 μ) (ψ : ℕ → ℕ), StrictMono ψ ∧ ‖y‖ = 1 ∧ y ∈ L.space (L.r k) ∧
      Tendsto (fun n => lifted S (φ (ψ n)) (v (ψ n))) atTop (𝓝 y) := by
  obtain ⟨u,ψ,hψ,hm,ht⟩ := V.gamma.mode_compact (r:=fun n => s (φ n) * A.value k (φ n)) hφ v
    (hv.mono fun _ hv => A.mode hv.1 hv.2) ((V.values L k).comp hφ.tendsto_atTop)
  have hh := V.weak_limit (L:=L) (k:=k) (u:=u)
    (hm.unscale V.positive (fun _ => rfl) (fun _ => rfl))
  exact ⟨u.property.toLp u.val,ψ,hψ,hh.1,hh.2,ht⟩

#print axioms Comparison.spectrum
#print axioms Comparison.values
#print axioms Comparison.weak_limit
#print axioms reference_iff
#print axioms Comparison.every_limit
#print axioms Comparison.extract

end NonLocalLib.Application.G6.Physical
