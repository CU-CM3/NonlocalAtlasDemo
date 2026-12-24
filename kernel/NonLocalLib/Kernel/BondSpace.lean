module

public import NonLocalLib.Kernel.BondGraph
public import NonLocalLib.Kernel.Variational
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Constrained graph spaces

T is the region supporting the state. S is the region in which bonds
are allowed. The optional zero-mean restriction handles Neumann data.
Exterior volume constraints instead use all bonds of the extension.
A Poincaré estimate on representatives gives coercivity in graph norm.
-/

@[expose] public section

noncomputable section

open MeasureTheory Module Set Filter Topology
open scoped Classical RealInnerProductSpace

namespace NonLocalLib.Kernel.BondGraph

open BondScale Isotropic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S T : Set E} {u v : E → ℝ} {k : ℝ → ℝ} {δ : ℝ} {mean : Prop}

local notation "ν" => Measure.prod (volume : Measure E) (volume : Measure E)
local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "Y" => Lp ℝ 2 (Measure.prod (volume : Measure E) (volume : Measure E))
local notation "Z" => WithLp 2 (X × Y)

theorem square_lp (a : X) : Square ⇑a :=
  ⟨(Lp.stronglyMeasurable a).measurable,
    (memLp_two_iff_integrable_sq (Lp.memLp a).aestronglyMeasurable).mp (Lp.memLp a)⟩

/-- Support and compatibility constraints on L² states. -/
def constraints (T : Set E) (mean : Prop) (finite : volume T ≠ ⊤) : Submodule ℝ X where
  carrier := {a | (∀ᵐ x ∂volume, x ∉ T → a x = 0) ∧ (mean → (∫ x in T, a x) = 0)}
  zero_mem' := by
    constructor
    · filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx
      exact fun _ => hx
    · intro _
      apply integral_eq_zero_of_ae
      exact (Lp.coeFn_zero _ _ _).filter_mono (ae_mono Measure.restrict_le_self)
  add_mem' := by
    intro a b ha hb
    constructor
    · filter_upwards [Lp.coeFn_add a b, ha.1, hb.1] with x hx ia ib
      intro out
      rw [hx, Pi.add_apply, ia out, ib out, zero_add]
    · intro required
      rw [integral_congr_ae ((Lp.coeFn_add a b).filter_mono (ae_mono Measure.restrict_le_self))]
      simp only [Pi.add_apply]
      rw [integral_add ((square_lp a).on_finite finite) ((square_lp b).on_finite finite),
        ha.2 required, hb.2 required, zero_add]
  smul_mem' := by
    intro c a ha
    constructor
    · filter_upwards [Lp.coeFn_smul c a, ha.1] with x hx h
      intro out
      rw [hx, Pi.smul_apply, h out, smul_zero]
    · intro required
      rw [integral_congr_ae ((Lp.coeFn_smul c a).filter_mono (ae_mono Measure.restrict_le_self))]
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [integral_const_mul, ha.2 required, mul_zero]

theorem representative (t : MeasurableSet T) {a : X}
    (out : ∀ᵐ x ∂volume, x ∉ T → a x = 0) :
    Square (T.indicator ⇑a) ∧ ⇑a =ᵐ[volume] T.indicator ⇑a := by
  have i := (Lp.memLp a).indicator t.nullMeasurableSet
  refine ⟨⟨(square_lp a).measurable.indicator t,
    (memLp_two_iff_integrable_sq i.aestronglyMeasurable).mp i⟩, ?_⟩
  filter_upwards [out] with x hx
  by_cases h : x ∈ T
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, hx h]

theorem lp_eq {a : X} (hu : Square u) (eq : ⇑a =ᵐ[volume] u) : a = hu.asLp :=
  Lp.ext (eq.trans hu.coe_asLp.symm)

theorem constraints_closed (t : MeasurableSet T) (mean : Prop) (finite : volume T ≠ ⊤) :
    IsClosed (constraints T mean finite : Set X) := by
  apply isSeqClosed_iff_isClosed.mp
  intro a b ha lim
  let w (n : ℕ) := T.indicator ⇑(a n)
  have hw (n : ℕ) : Square (w n) := (representative t (ha n).1).1
  have eq (n : ℕ) : a n = (hw n).asLp := lp_eq (hw n) (representative t (ha n).1).2
  have conv : Tendsto (fun n => (hw n).asLp) atTop (𝓝 b) := by
    simpa only [← eq] using lim
  refine ⟨limit_outside hw conv t (fun _ _ hx => indicator_of_notMem hx _), ?_⟩
  intro required
  apply limit_mean hw conv t finite
  intro n
  apply Eq.trans _ ((ha n).2 required)
  exact integral_congr_ae ((representative t (ha n).1).2.symm.filter_mono
    (ae_mono Measure.restrict_le_self))

def space (S T : Set E) (mean : Prop) (finite : volume T ≠ ⊤)
    (k : ℝ → ℝ) (δ : ℝ) : Submodule ℝ Z :=
  graph S k δ ⊓ (constraints T mean finite).comap (WithLp.fstL 2 ℝ X Y).toLinearMap

theorem space_closed (S : Set E) (t : MeasurableSet T) (mean : Prop) (finite : volume T ≠ ⊤)
    (k : ℝ → ℝ) (δ : ℝ) : IsClosed (space S T mean finite k δ : Set Z) :=
  (graph_closed S k δ).inter ((constraints_closed t mean finite).preimage
    (WithLp.fstL 2 ℝ X Y).continuous)

def observe (W : Submodule ℝ Z) : W →L[ℝ] X :=
  (WithLp.fstL 2 ℝ X Y).comp W.subtypeL

def field (W : Submodule ℝ Z) : W →L[ℝ] Y :=
  (WithLp.sndL 2 ℝ X Y).comp W.subtypeL

def operator (W : Submodule ℝ Z) : W →L[ℝ] W →L[ℝ] ℝ :=
  (Variational.pivotLoad (field W)).comp (field W)

theorem operator_apply (W : Submodule ℝ Z) (x y : W) :
    operator W x y = ⟪field W x, field W y⟫ := rfl

theorem graph_norm (W : Submodule ℝ Z) (x : W) :
    ‖x‖ ^ 2 = ‖observe W x‖ ^ 2 + operator W x x := by
  rw [operator_apply, real_inner_self_eq_norm_sq]
  exact WithLp.prod_norm_sq_eq_of_L2 x.val

theorem operator_coercive (W : Submodule ℝ Z) {C : ℝ} (pos : 0 ≤ C)
    (control : ∀ x, ‖observe W x‖ ^ 2 ≤ C * operator W x x) : IsCoercive (operator W) := by
  have large := add_pos_of_nonneg_of_pos pos zero_lt_one
  refine ⟨(C + 1)⁻¹, inv_pos.mpr large, fun x => ?_⟩
  rw [mul_assoc, ← sq, graph_norm, inv_mul_le_iff₀ large]
  linarith only [control x]

/-- Concrete admissible representatives with no constraint on point values inside T. -/
structure Admissible (S T : Set E) (mean : Prop) (k : ℝ → ℝ) (δ : ℝ) (u : E → ℝ) : Prop where
  square : Square u
  outside : ∀ x ∉ T, u x = 0
  zero : mean → (∫ x in T, u x) = 0
  finite : FiniteEnergy S u k δ

variable {finite : volume T ≠ ⊤}

theorem field_eq (a : space S T mean finite k δ)
    (eq : ⇑(observe _ a) =ᵐ[volume] u) :
    ⇑(field _ a) =ᵐ[ν] gradient S k δ u :=
  EventuallyEq.trans a.property.1 (gradient_congr S k δ eq)

theorem to_admissible (s : MeasurableSet S) (t : MeasurableSet T)
    (p : Profile E k) (h : 0 < δ) (a : space S T mean finite k δ) :
    ∃ u, Admissible S T mean k δ u ∧ ⇑(observe _ a) =ᵐ[volume] u := by
  have outside : ∀ᵐ x ∂volume, x ∉ T → observe _ a x = 0 := a.property.2.1
  obtain ⟨sq, eq⟩ := representative t outside
  refine ⟨_, ⟨sq, fun _ hx => indicator_of_notMem hx _, ?_, ?_⟩, eq⟩
  · intro required
    rw [integral_congr_ae (eq.symm.filter_mono (ae_mono Measure.restrict_le_self))]
    exact a.property.2.2 required
  · apply (finite_iff_gradient s p h sq).mpr
    exact (Lp.memLp (field _ a)).ae_eq (field_eq a eq)

theorem of_admissible (s : MeasurableSet S) (p : Profile E k) (h : 0 < δ)
    (finite : volume T ≠ ⊤) (hu : Admissible S T mean k δ u) :
    ∃ a : space S T mean finite k δ, ⇑(observe _ a) =ᵐ[volume] u := by
  have i := (finite_iff_gradient s p h hu.square).mp hu.finite
  let g : Z := WithLp.toLp 2 (hu.square.asLp, i.toLp _)
  have inside : g ∈ space S T mean finite k δ := by
    refine ⟨?_, ?_⟩
    · exact i.coeFn_toLp.trans (gradient_congr S k δ hu.square.coe_asLp.symm)
    · change (∀ᵐ x ∂volume, x ∉ T → hu.square.asLp x = 0) ∧
        (mean → (∫ x in T, hu.square.asLp x) = 0)
      constructor
      · filter_upwards [hu.square.coe_asLp] with x hx
        intro out
        exact hx.trans (hu.outside x out)
      · intro required
        rw [integral_congr_ae (hu.square.coe_asLp.filter_mono
          (ae_mono Measure.restrict_le_self))]
        exact hu.zero required
  exact ⟨⟨g, inside⟩, hu.square.coe_asLp⟩

theorem form_apply (s : MeasurableSet S) (p : Profile E k) (h : 0 < δ)
    {a b : space S T mean finite k δ}
    (hu : Admissible S T mean k δ u) (hv : Admissible S T mean k δ v)
    (au : ⇑(observe _ a) =ᵐ[volume] u) (bv : ⇑(observe _ b) =ᵐ[volume] v) :
    operator _ a b = bilinear S k δ u v := by
  rw [operator_apply, L2.inner_def,
    bilinear_integral s p h hu.square hv.square hu.finite hv.finite]
  apply integral_congr_ae
  filter_upwards [field_eq a au, field_eq b bv] with z h₁ h₂
  rw [h₁, h₂, Real.inner_apply, mul_comm]

end NonLocalLib.Kernel.BondGraph
