module

public import NonLocalLib.Kernel.Calculus
import Mathlib.Tactic.Ring

/-!
# C2 · Fubini on the interior square

Du, Gunzburger, Lehoucq and Zhou, Oxford author manuscript,
7 September 2011, §§3–4, PDF pp. 8–19. SHA-256
06588c6aa367d298c19cfc65ea7cd364c9c1dbfe010ab1ceea01dbbdbebc3812.

This proof keeps the two directed terms together. It uses
integrability of the tested flux and the adjoint pairing on the
square on which variables are exchanged. No separate integrability
of the two directed pieces or measurability of the projection
defining the interaction collar is required.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C2Complete
open MeasureTheory Function NonLocalLib.Kernel NonLocalLib.Kernel.Interaction NonLocalLib.Kernel.EdgeKernel
open scoped RealInnerProductSpace

variable {X E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {K : EdgeKernel X E F} {u v : X → F} {f : X → X → E}

/-- The difference of the two tested integrands in (3.3). -/
def defect (K : EdgeKernel X E F) (u : X → F) (f : X → X → E) (x y : X) : ℝ :=
  ⟪u x, K.edge f x y⟫ - ⟪K.dual u x y, f x y⟫

theorem defect_skew (K : EdgeKernel X E F) (u : X → F) (f : X → X → E)
    (x y : X) : defect K u f y x = -defect K u f x y := by
  simp only [defect, edge, map_add, inner_add_right, dual_inner]
  ring

variable [MeasurableSpace X] {μ : Measure X} {Ω Γ : Set X}

/-- The point operator must be defined by an integrable row
almost everywhere. The other two hypotheses are precisely the
products to which we apply Fubini in the adjoint calculation. -/
structure Pair (μ : Measure X) (K : EdgeKernel X E F) (u : X → F) (f : X → X → E) : Prop where
  rows : ∀ᵐ x ∂μ, Integrable (K.edge f x) μ
  tested : Integrable (fun z : X × X => ⟪u z.1, K.edge f z.1 z.2⟫) (μ.prod μ)
  dual : Integrable (fun z : X × X => ⟪K.dual u z.1 z.2, f z.1 z.2⟫) (μ.prod μ)

/-- The ambient row only has to exist at interior points.
Fubini for the untested flux is only used on the interior square. -/
structure Flux (μ : Measure X) (Ω : Set X) (K : EdgeKernel X E F) (f : X → X → E) : Prop where
  rows : ∀ᵐ x ∂(μ.restrict Ω), Integrable (K.edge f x) μ
  square : Integrable (uncurry (K.edge f)) ((μ.restrict Ω).prod (μ.restrict Ω))
  outer : Integrable (K.point μ f) (μ.restrict Ω)

/-- Tested analogue of Flux. Pair supplies the two products on
the interior square. The exterior pairing follows by subtraction. -/
structure Tested (μ : Measure X) (Ω : Set X) (K : EdgeKernel X E F)
    (u : X → F) (f : X → X → E) : Prop where
  rows : ∀ᵐ x ∂(μ.restrict Ω), Integrable (K.edge f x) μ
  square : Pair (μ.restrict Ω) K u f
  outer : Integrable (fun x => ⟪u x, K.point μ f x⟫) (μ.restrict Ω)

/-- Restrict a full row to the exterior part. Since the row
vanishes off the collar there, only Ω has to be measurable. -/
theorem row_split (hΩ : MeasurableSet Ω) (hs : Covers Ω Γ K.act)
    {x : X} (hx : x ∈ Ω) (hi : Integrable (K.edge f x) μ) :
    K.point μ f x - K.point (μ.restrict Ω) f x = K.point (μ.restrict Γ) f x := by
  have sub : Γ ⊆ Ωᶜ := fun _ hy h => Set.disjoint_left.mp hs.disjoint h hy
  have h : (∫ y in Ωᶜ, K.edge f x y ∂μ) = ∫ y in Γ, K.edge f x y ∂μ := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hΩ.compl sub
    exact fun y hy => (K.covers_edge hs f).outside x hx y (fun h => h.elim hy.1 hy.2)
  unfold point net
  rw [← h, ← integral_add_compl hΩ hi, add_sub_cancel_left]

variable [SFinite μ]

/-- The outer collar integral exists because it is the difference
of two integrable interior functions. -/
theorem Flux.exterior (H : Flux μ Ω K f) (hΩ : MeasurableSet Ω) (hs : Covers Ω Γ K.act) :
    Integrable (K.point (μ.restrict Γ) f) (μ.restrict Ω) := by
  have inner : Integrable (K.point (μ.restrict Ω) f) (μ.restrict Ω) :=
    H.square.integral_prod_left
  apply (H.outer.sub inner).congr
  filter_upwards [ae_restrict_mem hΩ, H.rows] with x hx hi
  exact row_split hΩ hs hx hi

theorem Flux.integral (H : Flux μ Ω K f) (hΩ : MeasurableSet Ω) (hs : Covers Ω Γ K.act) :
    (∫ x in Ω, K.point μ f x ∂μ) = ∫ x in Ω, K.point (μ.restrict Γ) f x ∂μ := by
  have inner : Integrable (K.point (μ.restrict Ω) f) (μ.restrict Ω) :=
    H.square.integral_prod_left
  have zero : (∫ x in Ω, K.point (μ.restrict Ω) f x ∂μ) = 0 :=
    net_zero (K.edge_skew f) H.square
  calc
    _ = (∫ x in Ω, K.point μ f x ∂μ) - ∫ x in Ω, K.point (μ.restrict Ω) f x ∂μ :=
      (sub_eq_self.mpr zero).symm
    _ = _ := by
      rw [← integral_sub H.outer inner]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hΩ, H.rows] with x hx hi
      exact row_split hΩ hs hx hi

variable [CompleteSpace F]

omit [SFinite μ] in
theorem Pair.outer_eq (H : Pair μ K u f) :
    (fun x => ⟪u x, K.point μ f x⟫) =ᵐ[μ]
    fun x => ∫ y, ⟪u x, K.edge f x y⟫ ∂μ := by
  filter_upwards [H.rows] with x hi
  exact ((innerSL ℝ (u x)).integral_comp_comm hi).symm

theorem Pair.outer (H : Pair μ K u f) :
    Integrable (fun x => ⟪u x, K.point μ f x⟫) μ :=
  H.tested.integral_prod_left.congr H.outer_eq.symm

/-- Exchange the endpoints on the integrable difference, without
splitting it into separately integrable directed multipliers. -/
theorem Pair.pairing (H : Pair μ K u f) :
    (∫ x, ⟪u x, K.point μ f x⟫ ∂μ) =
      ∫ z : X × X, ⟪K.dual u z.1 z.2, f z.1 z.2⟫ ∂μ.prod μ := by
  have hd : Integrable (uncurry (defect K u f)) (μ.prod μ) := H.tested.sub H.dual
  have h := net_zero (defect_skew K u f) hd
  rw [integral_congr_ae H.outer_eq, ← integral_prod _ H.tested]
  apply sub_eq_zero.mp
  rw [← integral_sub H.tested H.dual]
  exact (integral_prod _ hd).trans h

theorem Tested.exterior (H : Tested μ Ω K u f) (hΩ : MeasurableSet Ω)
    (hs : Covers Ω Γ K.act) :
    Integrable (fun x => ⟪u x, K.point (μ.restrict Γ) f x⟫) (μ.restrict Ω) := by
  apply (H.outer.sub H.square.outer).congr
  filter_upwards [ae_restrict_mem hΩ, H.rows] with x hx hi
  rw [← row_split hΩ hs hx hi, inner_sub_right]
  rfl

/-- The adjoint is paired over Ω × Ω only. The outer integral
in every term is over Ω. -/
theorem Tested.parts (H : Tested μ Ω K u f) (hΩ : MeasurableSet Ω)
    (hs : Covers Ω Γ K.act) :
    (∫ x in Ω, ⟪u x, K.point μ f x⟫ ∂μ) -
      (∫ x in Ω, ∫ y in Ω, ⟪K.dual u x y, f x y⟫ ∂μ ∂μ) =
      ∫ x in Ω, ⟪u x, K.point (μ.restrict Γ) f x⟫ ∂μ := by
  have pair := H.square.pairing
  rw [integral_prod _ H.square.dual] at pair
  rw [← pair, ← integral_sub H.outer H.square.outer]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hΩ, H.rows] with x hx hi
  rw [← row_split hΩ hs hx hi, inner_sub_right]

/-- Symmetry here is pointwise in the two vector slots. No
interchange of the spatial endpoints of the tensor is needed. -/
theorem reciprocity {A : X → X → E →ₗ[ℝ] E}
    (hΩ : MeasurableSet Ω) (hs : Covers Ω Γ K.act)
    (hA : ∀ x y, (A x y).IsSymmetric)
    (hu : Tested μ Ω K u (K.coflux A v)) (hv : Tested μ Ω K v (K.coflux A u)) :
    (∫ x in Ω, ⟪u x, K.point μ (K.coflux A v) x⟫ -
        ⟪v x, K.point μ (K.coflux A u) x⟫ ∂μ) =
      ∫ x in Ω, ⟪u x, K.point (μ.restrict Γ) (K.coflux A v) x⟫ -
        ⟪v x, K.point (μ.restrict Γ) (K.coflux A u) x⟫ ∂μ := by
  have e : ∀ x y, ⟪K.dual u x y, K.coflux A v x y⟫ =
      ⟪K.dual v x y, K.coflux A u x y⟫ := by
    intro x y
    rw [coflux, coflux, real_inner_comm, hA x y]
  have hv' := hv.parts hΩ hs
  have hu' := hu.parts hΩ hs
  simp_rw [e] at hu'
  rw [integral_sub hu.outer hv.outer,
    integral_sub (hu.exterior hΩ hs) (hv.exterior hΩ hs), ← hu', ← hv']
  ring

#print axioms Pair.pairing
#print axioms Flux.integral
#print axioms Tested.parts
#print axioms reciprocity

end NonLocalLib.Application.C2Complete
