module

public import NonLocalLib.Application.S12Collar
public import NonLocalLib.Application.N2ElasticPhysical

/-!
# S12 · Theorem 2.1 in the physical variables

Leng, Tian, Trask and Foster, arXiv:2001.00649v2, pp. 4–6.
Use the trace of the projected difference as in the displayed
energy on p. 6. Both endpoint variables are integrated on the
original volume-constrained domain. The arguments work in every
positive finite dimension with the indicated coefficients.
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


def weakNavier (k : ℝ → ℝ) (δ μ lam : ℝ) (U V : VectorField E) : ℝ :=
  -(2*d*(d+2)*μ/d * bondOperator k δ U V +
      d*d*(lam-μ)/d^2 * gradientOperator k δ (dilation k δ U) V)

def finiteOnRegion (Ω : Set E) (k : ℝ → ℝ) (δ : ℝ) (U : VectorField E) :=
  IntegrableOn (physicalBond k δ U) (region Ω δ ×ˢ region Ω δ) (volume.prod volume)

theorem region_iff (p : Profile E k) (hr : 0 < δ) (U : VectorField E) :
    U ∈ domain Ω k δ ↔ Supported Ω U ∧ finiteOnRegion Ω k δ U := by
  constructor
  · intro h
    exact ⟨h.1,(collar_integral p hr h.1).1.mpr ((full_iff p hr U).mp h.2)⟩
  rintro ⟨off,fin⟩
  exact ⟨off,(full_iff p hr U).mpr ((collar_integral p hr off).1.mp fin)⟩

theorem region_energy (p : Profile E k) (hr : 0 < δ)
    {U : VectorField E} (h : U ∈ domain Ω k δ) :
    (∫ t in (region Ω δ ×ˢ region Ω δ), physicalBond k δ U t ∂volume.prod volume) =
      bond k δ U U := by
  rw [(collar_integral p hr h.1).2]
  simp only [bond,real_inner_self_eq_norm_sq]
  exact full_integral p hr U h.2

-- claim: S12-T2.1@1
/-- Theorem 2.1, p. 6. The carrier is precisely the zero-extended
L² fields with finite two-endpoint energy on the 2δ collar and body.
The negative Navier operator in the weak sense gives a real inner
product. Its diagonal controls the physical L² mass with one positive
constant chosen before the horizon. No smoothness or finite zeroth
moment is required of the radial density. -/
theorem staticNavier [Nontrivial E] (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (mono : AntitoneOn k (Ioc 0 1)) (D : ℝ) (hd : 0 < D)
    (hm : 0 < μ) (hl : μ ≤ lam) :
    ∃ c : ℝ, 0 < c ∧ ∀ δ ∈ Ioc (0:ℝ) D,
      (∀ U, U ∈ domain Ω k δ ↔ Supported Ω U ∧ finiteOnRegion Ω k δ U) ∧
      (∃ a : InnerProductSpace.Core ℝ (domain Ω k δ), ∀ U V : domain Ω k δ,
        a.inner U V = weakNavier k δ μ lam U.val V.val) ∧
      ∀ U ∈ domain Ω k δ, c * (∫ x in region Ω δ, ∑ i, U i x ^ 2) ≤
        |weakNavier k δ μ lam U U| := by
  obtain ⟨c,pos,h⟩ := uniformCoercivity o bounded p mono D hd hm hl
  refine ⟨c,pos,fun r hr => ?_⟩
  obtain ⟨⟨a,eq⟩,bound⟩ := h r hr
  refine ⟨region_iff p hr.1,⟨a,fun U V => ?_⟩,?_⟩
  · exact (eq U V).trans (operator_identity p μ lam U V).symm
  intro U hU
  have e : weakNavier k r μ lam U U = form k r μ lam U U :=
    operator_identity p μ lam ⟨U,hU⟩ ⟨U,hU⟩
  rw [e,collar_mass hr.1 hU.1]
  exact bound U hU

#print axioms region_energy
#print axioms staticNavier

end NonLocalLib.Application.S12.Static
