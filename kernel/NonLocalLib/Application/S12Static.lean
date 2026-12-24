module

public import NonLocalLib.Application.S12Energy
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S12 · The state-based Dirichlet inner product

Leng, Tian, Trask and Foster, 2020, equations (1)–(9) and Theorem 2.1.
Use the energy-space interpretation of the operator. With m = d,
Cα = 2d(d+2) and Cβ = d, symmetrization of the bond integral gives
(d+2)μ. The divergence term has coefficient λ−μ. The form uses zero
extension, including for the translated difference at an exterior point.
-/

@[expose] public section
noncomputable section

open NonLocalLib.Kernel MeasureTheory Filter Set Topology Module Metric
open scoped RealInnerProductSpace Classical
open NonLocalLib.Kernel.Isotropic NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.SourceForm
open NonLocalLib.Application.N2.Elastic

namespace NonLocalLib.Application.S12.Static

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {k : ℝ → ℝ} {δ μ lam : ℝ}

local notation "X" => Lp ℝ 2 (volume : Measure E)
local notation "I" => Fin (finrank ℝ E)
local notation "d" => (finrank ℝ E : ℝ)
local notation "ν" => momentLaw E k


def dilation (k : ℝ → ℝ) (δ : ℝ) (U : VectorField E) : X :=
  ∫ z, strain U δ z ∂momentLaw E k

def form (k : ℝ → ℝ) (δ μ lam : ℝ) (U V : VectorField E) : ℝ :=
  (d+2)*μ * bond k δ U V + (lam-μ) * ⟪dilation k δ U,dilation k δ V⟫

theorem pairing_integrable {U V : VectorField E} (h : U ∈ domain Ω k δ)
    (g : V ∈ domain Ω k δ) :
    Integrable (fun z => ⟪strain U δ z,strain V δ z⟫) ν := by
  have hU : MemLp (strain U δ) 2 ν := h.2
  have hV : MemLp (strain V δ) 2 ν := g.2
  apply (L2.integrable_inner (𝕜 := ℝ) (hU.toLp _) (hV.toLp _)).congr
  filter_upwards [hU.coeFn_toLp,hV.coeFn_toLp] with z hz gz
  rw [hz,gz]

theorem form_add (p : Profile E k) (μ lam : ℝ) {U V W : VectorField E}
    (h : U ∈ domain Ω k δ) (g : V ∈ domain Ω k δ) (l : W ∈ domain Ω k δ) :
    form k δ μ lam (U+V) W = form k δ μ lam U W + form k δ μ lam V W := by
  let := moment_finite p
  have i : Integrable (strain U δ) ν := h.2.integrable (by norm_num)
  have j : Integrable (strain V δ) ν := g.2.integrable (by norm_num)
  simp only [form, bond, dilation, strain_add, Pi.add_apply, inner_add_left]
  rw [integral_add (pairing_integrable h l) (pairing_integrable g l), integral_add i j,
    inner_add_left]
  ring

theorem form_smul (k : ℝ → ℝ) (μ lam δ t : ℝ) (U V : VectorField E) :
    form k δ μ lam (t • U) V = t * form k δ μ lam U V := by
  simp only [form, bond, dilation, strain_smul, Pi.smul_apply, real_inner_smul_left]
  rw [integral_const_mul, integral_smul, real_inner_smul_left]
  ring

theorem form_symm (k : ℝ → ℝ) (μ lam δ : ℝ) (U V : VectorField E) :
    form k δ μ lam U V = form k δ μ lam V U := by
  have e (z : E) := real_inner_comm (strain V δ z) (strain U δ z)
  simp only [form, bond, e, real_inner_comm (dilation k δ V) (dilation k δ U)]

theorem form_nonneg (k : ℝ → ℝ) (δ : ℝ) (hm : 0 < μ) (hl : μ ≤ lam)
    (U : VectorField E) : 0 ≤ form k δ μ lam U U := by
  have h : 0 ≤ bond k δ U U := by
    simp only [bond,real_inner_self_eq_norm_sq]
    exact integral_nonneg fun _ => sq_nonneg _
  rw [form,real_inner_self_eq_norm_sq]
  exact add_nonneg (mul_nonneg (by positivity) h) (mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg _))

theorem lower [Nontrivial E] (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1)) (D : ℝ) (hd : 0 < D)
    (hm : 0 < μ) (hl : μ ≤ lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ ∈ Ioc (0:ℝ) D, ∀ U ∈ domain Ω k δ,
      c * massSq U ≤ form k δ μ lam U U := by
  obtain ⟨C,hC,h⟩ := uniformKorn o bounded p mono D hd
  refine ⟨(d+2)*μ/C,by positivity,fun r hr U hU => ?_⟩
  rw [form,real_inner_self_eq_norm_sq]
  refine le_add_of_le_of_nonneg ?_ (mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg _))
  rw [div_mul_eq_mul_div, div_le_iff₀ hC]
  apply (mul_le_mul_of_nonneg_left (h r hr U hU) (by positivity : 0 ≤ (d+2)*μ)).trans_eq
  ring

@[instance_reducible]
def innerData (p : Profile E k) (hm : 0 < μ) (hl : μ ≤ lam)
    (c : ℝ) (hc : 0 < c) (h : ∀ U ∈ domain Ω k δ, c * massSq U ≤ form k δ μ lam U U) :
    InnerProductSpace.Core ℝ (domain Ω k δ) where
  inner U V := form k δ μ lam U.val V.val
  conj_inner_symm U V := by
    change form k δ μ lam V.val U.val = form k δ μ lam U.val V.val
    exact form_symm ..
  re_inner_nonneg U := form_nonneg k δ hm hl U.val
  add_left U V W := form_add p μ lam U.property V.property W.property
  smul_left U V t := form_smul k μ lam δ t U.val V.val
  definite U hu := by
    change form k δ μ lam U.val U.val = 0 at hu
    have hU : massSq U.val ≤ 0 :=
      nonpos_of_mul_nonpos_right ((h U.val U.property).trans_eq hu) hc
    apply Subtype.ext
    ext1 i
    have a : ‖U.val i‖ ^ 2 ≤ 0 := (Finset.single_le_sum
      (f := fun j => ‖U.val j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans hU
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm a (sq_nonneg _)))

-- claim: S12-T2.1@1
/-- Theorem 2.1, energy formulation. Take both bond orientations
and the real dilatation pairing. For every finite upper horizon
there is a single strictly positive lower bound, and for each
horizon Lean constructs an inner product with exactly this form.
The space consists of zero extensions with finite projected bond
energy. No finite mass condition is added to the radial profile. -/
theorem uniformCoercivity [Nontrivial E] (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1)) (D : ℝ) (hd : 0 < D)
    (hm : 0 < μ) (hl : μ ≤ lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ ∈ Ioc (0:ℝ) D,
      (∃ a : InnerProductSpace.Core ℝ (domain Ω k δ), ∀ U V : domain Ω k δ,
        a.inner U V = form k δ μ lam U.val V.val) ∧
      ∀ U ∈ domain Ω k δ, c * massSq U ≤ |form k δ μ lam U U| := by
  obtain ⟨c,hc,h⟩ := lower o bounded p mono D hd hm hl
  refine ⟨c,hc,fun r hr => ⟨⟨innerData p hm hl c hc (h r hr),fun _ _ => rfl⟩,?_⟩⟩
  intro U hU
  exact (h r hr U hU).trans (le_abs_self _)

#print axioms innerData
#print axioms uniformCoercivity

end NonLocalLib.Application.S12.Static
