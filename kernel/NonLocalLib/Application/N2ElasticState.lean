module

public import NonLocalLib.Application.N2ElasticMean
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace ContDiff NNReal Classical

namespace NonLocalLib.Application.N2
open Isotropic BondScale SourceForm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ : ℝ} {u v : E → ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)

namespace Elastic

local notation "I" => Fin (finrank ℝ E)

variable {r : ℝ}

local notation "P" => (Measure.prod volume volume : Measure (E × E))
local notation "d" => (finrank ℝ E : ℝ)

/-- Trace of D* on a bond, with the diagonal value set to zero. -/
def traceBond (U : VectorField E) (x y : E) :=
  (∑ i, ⟪axis i,y-x⟫ * (U i y - U i x)) / ‖y-x‖

def weightedVolume (k : ℝ → ℝ) (r : ℝ) (x : E) :=
  ∫ y in ball x r, scaled (finrank ℝ E) k r ‖y-x‖ * ‖y-x‖ ^ 2

def weightedTrace (k : ℝ → ℝ) (r : ℝ) (U : VectorField E) (x : E) :=
  ∫ y in ball x r, traceBond U x y *
    (d / weightedVolume k r x * scaled (finrank ℝ E) k r ‖y-x‖ * ‖y-x‖)

def neighborhood (Ω : Set E) (k : ℝ → ℝ) (r : ℝ) (U : VectorField E) (t : E × E) :=
  if t.1 ∈ Ω ∧ t.2 ∈ ball t.1 r then
    scaled (finrank ℝ E) k r ‖t.2-t.1‖ * traceBond U t.2 t.1 ^ 2 else 0

/-- Sδ with zero exterior values and finite energy in physical coordinates. -/
structure EnergySpace (Ω : Set E) (k : ℝ → ℝ) (r : ℝ) (U : VectorField E) : Prop where
  off : Supported Ω U
  finite : Integrable (neighborhood Ω k r U) P

/-- The full-neighborhood version of (4.1). The outer integral is over Ω. -/
def stateForm (Ω : Set E) (k : ℝ → ℝ) (K α : E → ℝ) (r : ℝ) (U V : VectorField E) :=
  ∫ x in Ω, (K x - α x * weightedVolume k r x / d ^ 2) *
    (weightedTrace k r U x * weightedTrace k r V x) +
    α x * ∫ y in ball x r, scaled (finrank ℝ E) k r ‖y-x‖ * traceBond U y x * traceBond V y x

omit [Nontrivial E] in
section

theorem traceBond_swap (U : VectorField E) (x y : E) :
    traceBond U y x = traceBond U x y := by
  unfold traceBond
  rw [← neg_sub y x,norm_neg]
  exact congrArg (fun v : ℝ => v / ‖y-x‖)
    (Finset.sum_congr rfl fun i _ => by rw [inner_neg_right,← neg_sub (U i y) (U i x),neg_mul_neg])

theorem traceBond_eq (U : VectorField E) (x y : E) :
    traceBond U x y = ‖y-x‖ * extension U x y := by
  unfold traceBond extension
  by_cases z : ‖y-x‖ = 0
  · simp [z]
  field_simp

theorem state_pair (k : ℝ → ℝ) (r : ℝ) (U V : VectorField E) (x y : E) :
    scaled (finrank ℝ E) k r ‖y-x‖ * traceBond U y x * traceBond V y x =
    weight k r x y * (extension U x y * extension V x y) := by
  rw [weight,traceBond_swap,traceBond_swap V,traceBond_eq,traceBond_eq]
  ring

theorem neighborhood_ae (p : Profile E k) (hr : 0 < r) (U : VectorField E) :
    neighborhood Ω k r U =ᵐ[P] fun t => if t.1 ∈ Ω then squarePair k r U t else 0 := by
  have no : ∀ᵐ t ∂P, dist t.2 t.1 ≠ r := by
    refine (Measure.ae_prod_iff_ae_ae (p:=fun t : E × E => dist t.2 t.1 ≠ r) (measurableSet_eq_fun
      (measurable_snd.dist measurable_fst) measurable_const).compl).mpr ?_
    filter_upwards with x
    rw [ae_iff]
    simp only [ne_eq,not_not]
    exact Measure.addHaar_sphere_of_ne_zero volume x hr.ne'
  filter_upwards [no] with t h
  rcases lt_or_gt_of_ne h with near | far
  · have m := mem_ball.mpr near
    by_cases hx : t.1 ∈ Ω
    · simp only [neighborhood,hx,m,and_self,ite_true,squarePair,sq,← mul_assoc,state_pair]
    · simp [neighborhood,hx]
  · have m := mt mem_ball.mp far.not_gt
    rw [dist_eq_norm] at far
    simp [neighborhood,m,squarePair,weight,scaled,p.cutoff _ ((one_lt_div hr).mpr far)]

theorem energy_iff (s : MeasurableSet Ω) (p : Profile E k) (hr : 0 < r) (U : VectorField E) :
    EnergySpace Ω k r U ↔ Admits s k r U := by
  have eq := (integrable_congr (neighborhood_ae (Ω:=Ω) p hr U)).trans (restricted_iff s p hr U)
  exact ⟨fun h => ⟨h.off,eq.mp h.finite⟩,fun h => ⟨h.off,eq.mpr h.finite⟩⟩

end

theorem weightedTrace_eq (p : Profile E k) (hr : 0 < r) (U : VectorField E) (x : E) :
    weightedTrace k r U x = theta k r U x := by
  have b : weightedVolume k r x = d := weighted_volume p hr _
  have dp : 0 < d := Nat.cast_pos.mpr (finrank_pos (R:=ℝ))
  unfold weightedTrace theta
  rw [b, div_self dp.ne']
  apply integral_congr_ae
  filter_upwards with y
  rw [traceBond_eq,weight]
  ring

omit [Nontrivial E] in
theorem shear_integrable (s : MeasurableSet Ω) (p : Profile E k) (hr : 0 < r)
    {K α : E → ℝ} (h : Coeff Ω K α) {U V : VectorField E}
    (u : MemLp (strain U r) 2 (momentLaw E k)) (v : MemLp (strain V r) 2 (momentLaw E k)) :
    IntegrableOn (fun x => α x * ∫ y in ball x r, weight k r x y *
      (extension U x y * extension V x y)) Ω := by
  have l : MemLp (fun z => material Ω α (strain V r z)) 2 (momentLaw E k) :=
    (material Ω α).comp_memLp' v
  obtain ⟨i,_⟩ := (relative hr U).cross
    ((relative hr V).weighted s h.shear h.shear_bound) p hr u l
  apply (integrable_indicator_iff s).mp
  apply i.integral_prod_left.congr
  filter_upwards with x
  by_cases hx : x ∈ Ω
  · rw [indicator_of_mem hx,← neighbor p hr x (fun y => extension U x y * extension V x y),
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    simp only [productPair,Function.uncurry,ite_eq_left hx]
    ring
  · simp [hx,productPair]

theorem state_form (s : MeasurableSet Ω) (p : Profile E k) (hr : 0 < r)
    {K α : E → ℝ} (h : Coeff Ω K α) {U V : VectorField E}
    (u : EnergySpace Ω k r U) (v : EnergySpace Ω k r V) :
    stateForm Ω k K α r U V =
      action k (dilatation Ω K α) (material Ω α) (strain U r) (strain V r) := by
  have hu := ((energy_iff s p hr _).mp u).mem p
  have hv := ((energy_iff s p hr _).mp v).mem p
  have first : IntegrableOn (fun x => (K x - α x / d) * (theta k r U x * theta k r V x)) Ω := by
    apply (weight_integrable s (h.bulk.sub (h.shear.div_const d)) h.bulk_shift_bound
      (∫ z, strain U r z ∂momentLaw E k) (∫ z, strain V r z ∂momentLaw E k)).congr
    filter_upwards [ae_restrict_of_ae (μ:=volume) (s:=Ω) (mean_value p hr hu),
      ae_restrict_of_ae (μ:=volume) (s:=Ω) (mean_value p hr hv)] with x a b
    rw [a,b,Pi.sub_apply]
  have coeff (x) : α x * weightedVolume k r x / d ^ 2 = α x / d := by
    have b : weightedVolume k r x = d := weighted_volume p hr _
    have dp : 0 < d := Nat.cast_pos.mpr (finrank_pos (R:=ℝ))
    rw [b]
    field_simp
  rw [bond_form s p hr h hu hv,bondForm,← integral_add first (shear_integrable s p hr h hu hv)]
  simp only [stateForm,coeff,weightedTrace_eq p hr,state_pair]

#print axioms state_form

structure BondGalerkin (Ω : Set E) (k : ℝ → ℝ) (K α : E → ℝ)
    (W : Submodule ℝ (VectorField E)) (f : VectorField E) (r : ℝ) (U : VectorField E) :
    Prop where
  member : U ∈ W
  tested : ∀ V ∈ W, stateForm Ω k K α r U V = load f V

theorem bond_iff (s : MeasurableSet Ω) (p : Profile E k) (hr : 0 < r)
    {K α : E → ℝ} (h : Coeff Ω K α) {W : Submodule ℝ (VectorField E)}
    (adm : ∀ U ∈ W, EnergySpace Ω k r U) (f U : VectorField E) :
    BondGalerkin Ω k K α W f r U ↔
    Galerkin k (dilatation Ω K α) (material Ω α) W f r U :=
  ⟨fun l => ⟨l.member,fun V m =>
    (state_form s p hr h (adm U l.member) (adm V m)).symm.trans (l.tested V m)⟩,
   fun l => ⟨l.member,fun V m =>
    (state_form s p hr h (adm U l.member) (adm V m)).trans (l.tested V m)⟩⟩

/-- Euclidean L² error on the body, using all displacement components. -/
def errorL2 (Ω : Set E) (U V : VectorField E) :=
  Real.sqrt (∫ x in Ω, ∑ i, (U i x - V i x) ^ 2)

omit [Nontrivial E] in
theorem error_tendsto {u : ℕ → VectorField E} {U : VectorField E}
    (l : Tendsto u atTop (𝓝 U)) (Ω : Set E) :
    Tendsto (fun j => errorL2 Ω (u j) U) atTop (𝓝 0) := by
  have t (i : I) : Tendsto (fun j => ‖u j i - U i‖ ^ 2) atTop (𝓝 0) := by
    simpa only [sub_self,norm_zero,zero_pow (by norm_num : (2:ℕ) ≠ 0)] using
      ((((tendsto_pi_nhds.mp l) i).sub_const (U i)).norm.pow 2)
  have a := tendsto_finsetSum Finset.univ fun i _ => t i
  rw [Finset.sum_const_zero] at a
  have b (j : ℕ) : (∫ x in Ω, ∑ i, (u j i x - U i x) ^ 2) ≤
      ∑ i, ‖u j i - U i‖ ^ 2 := by
    have c (i : I) : Integrable (fun x => (u j i x - U i x) ^ 2) :=
      ((Lp.memLp _).sub (Lp.memLp _)).integrable_sq
    rw [integral_finsetSum _ (fun i _ => (c i).restrict)]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [lp_sq]
    refine (setIntegral_le_integral (c i) (Eventually.of_forall fun x => sq_nonneg _)).trans_eq ?_
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (u j i) (U i)] with x e
    rw [e,Pi.sub_apply]
  have z := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds a
    (fun j => integral_nonneg (fun x => Finset.sum_nonneg fun i _ => sq_nonneg _)) b
  simpa only [errorL2,Real.sqrt_zero] using z.sqrt

end Elastic

end NonLocalLib.Application.N2
