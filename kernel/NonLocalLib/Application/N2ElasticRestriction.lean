module

public import NonLocalLib.Application.N2ElasticBall
public import NonLocalLib.Application.N2ElasticLaw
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

omit [Nontrivial E] in
section

/-- Common ambient functions are zero outside Ω, component by component. -/
def Supported (Ω : Set E) (U : VectorField E) : Prop :=
  ∀ i, ∀ᵐ x ∂volume, x ∉ Ω → U i x = 0

/-- Normalized extension of a bond x,x+r z. In the moment measure
k(‖z‖) ‖z‖² dz, its squared norm is the original energy after y=x+r z. -/
def strain (U : VectorField E) (r : ℝ) (z : E) :=
  (r * ‖z‖ ^ 2)⁻¹ • mixed U r z z

variable {U : VectorField E}

theorem strain_meas (U : VectorField E) (r : ℝ) :
    StronglyMeasurable (strain U r) :=
  ((measurable_const.mul (measurable_norm.pow_const (2:ℕ))).inv.stronglyMeasurable).smul
    (diag_cont U r).stronglyMeasurable

theorem project_ae (h : Supported Ω U) (z : E) :
    ∀ᵐ x ∂volume, x ∉ Ω → project U z x = 0 := by
  filter_upwards [ae_all_iff.mpr h,
    Lp.coeFn_finsetSum Finset.univ (fun i => ⟪axis i,z⟫ • U i),
    ae_all_iff.mpr (fun i => Lp.coeFn_smul ⟪axis i,z⟫ (U i))] with x off s m
  intro hx
  rw [project, s, Finset.sum_apply]
  exact Finset.sum_eq_zero fun i _ => by rw [m i, Pi.smul_apply, off i hx, smul_zero]

theorem mixed_ae (U : VectorField E) (r : ℝ) (z : E) :
    ⇑(mixed U r z z) =ᵐ[volume] fun x => project U z (x + r • z) - project U z x :=
  (Lp.coeFn_sub _ _).trans ((move_ae _ _).sub EventuallyEq.rfl)

theorem lp_sq (f : X) : ‖f‖ ^ 2 = ∫ x, f x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp [sq]

theorem full_mixed (s : MeasurableSet Ω) (h : Supported Ω U) (r : ℝ) (z : E) :
    ‖mixed U r z z‖ ^ 2 ≤
      ‖mask s (mixed U r z z)‖ ^ 2 + ‖mask s (mixed U r (-z) (-z))‖ ^ 2 := by
  let x := mixed U r z z
  let y := mixed U r (-z) (-z)
  have rev : move (r • z) y = x := by
    simp [x,y,mixed,diff,project_neg,move_comp,move_zero]
    abel
  let g := move (r • z) (mask s y)
  have hg : ‖g‖ = ‖mask s y‖ := LinearIsometry.norm_map _ _
  change ‖x‖ ^ 2 ≤ ‖mask s x‖ ^ 2 + ‖mask s y‖ ^ 2
  rw [← hg, lp_sq, lp_sq, lp_sq, ← integral_add (BondGraph.square_lp _).finite
    (BondGraph.square_lp _).finite]
  apply integral_mono_ae (BondGraph.square_lp x).finite
    ((BondGraph.square_lp (mask s x)).finite.add (BondGraph.square_lp g).finite)
  have mp := (measurePreserving_add_right volume (r • z)).quasiMeasurePreserving
  filter_upwards [mask_ae s x, move_ae (r • z) (mask s y), mp.ae (mask_ae s y),
    move_ae (r • z) y, mixed_ae U r z, project_ae h z, mp.ae (project_ae h z)]
    with t e₁ e₂ e₃ e₄ e₅ a b
  rw [rev] at e₄
  change x t = _ at e₄
  change x t = _ at e₅
  change g t = _ at e₂
  change x t ^ 2 ≤ (mask s x t) ^ 2 + (g t) ^ 2
  by_cases ht : t ∈ Ω
  · rw [e₁,indicator_of_mem ht]
    exact le_add_of_nonneg_right (sq_nonneg _)
  by_cases ht' : t + r • z ∈ Ω
  · rw [e₂,e₃,indicator_of_mem ht', ← e₄]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [e₅, a ht, b ht', sub_zero, zero_pow (by decide : 2 ≠ 0)]
  positivity

theorem full_strain (s : MeasurableSet Ω) (h : Supported Ω U) (r : ℝ) (z : E) :
    ‖strain U r z‖ ^ 2 ≤
      ‖mask s (strain U r z)‖ ^ 2 + ‖mask s (strain U r (-z))‖ ^ 2 := by
  simp only [strain, map_smul, norm_smul, norm_neg, mul_pow, ← mul_add]
  exact mul_le_mul_of_nonneg_left (full_mixed s h r z) (sq_nonneg _)

end

omit [Nontrivial E] in
section

theorem reverse_integrable (p : Profile E k) {g : E → ℝ} (h : Integrable g (momentLaw E k)) :
    Integrable (fun z => g (-z)) (momentLaw E k) := by
  have i := (law_integrable p g).mp h
  let T := LinearIsometryEquiv.neg ℝ (E := E)
  apply (law_integrable p _).mpr
  apply ((T.measurePreserving.integrable_comp_emb T.toHomeomorph.measurableEmbedding).mpr i).congr
  filter_upwards with z
  simp [T]

theorem law_neg (p : Profile E k) (g : E → ℝ) :
    (∫ z, g (-z) ∂momentLaw E k) = ∫ z, g z ∂momentLaw E k := by
  rw [law_integral p, law_integral p]
  conv_rhs => rw [← integral_neg_eq_self]
  simp

/-- Admissibility requires the actual energy with first endpoint
restricted to Ω, and zero extension outside. -/
structure Admits (s : MeasurableSet Ω) (k : ℝ → ℝ) (r : ℝ) (U : VectorField E) : Prop where
  off : Supported Ω U
  finite : Integrable (fun z => ‖mask s (strain U r z)‖ ^ 2) (momentLaw E k)

def cost (s : MeasurableSet Ω) (k : ℝ → ℝ) (r : ℝ) (U : VectorField E) :=
  ∫ z, ‖mask s (strain U r z)‖ ^ 2 ∂momentLaw E k

variable {s : MeasurableSet Ω} {U : VectorField E}

theorem Admits.full (p : Profile E k) (h : Admits s k r U) :
    Integrable (fun z => ‖strain U r z‖ ^ 2) (momentLaw E k) ∧
      (∫ z, ‖strain U r z‖ ^ 2 ∂momentLaw E k) ≤ 2 * cost s k r U := by
  have i := h.finite
  have j := reverse_integrable p i
  have m : AEStronglyMeasurable (fun z => ‖strain U r z‖ ^ 2) (momentLaw E k) :=
    ((strain_meas U r).norm.measurable.pow_const (2 : ℕ)).aestronglyMeasurable
  have b := full_strain s h.off r
  have t := (i.add j).mono' m (Eventually.of_forall fun z => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact b z)
  refine ⟨t, ?_⟩
  rw [two_mul, cost]
  conv_rhs => rhs; rw [← law_neg p]
  rw [← integral_add i j]
  exact integral_mono t (i.add j) b

theorem Admits.mem (p : Profile E k) (h : Admits s k r U) :
    MemLp (strain U r) 2 (momentLaw E k) :=
  (memLp_two_iff_integrable_sq_norm (strain_meas U r).aestronglyMeasurable).mpr (h.full p).1

end

end Elastic

end NonLocalLib.Application.N2
