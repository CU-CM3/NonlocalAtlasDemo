module

public import NonLocalLib.Application.P5SmoothCore

/-!
# P5 · Zero signed mass on a smooth-core interior

Mengesha and Du, author manuscript (CiteSeerX edce2c174a15d778f81e675248b3a87d5987726d).
Theorem 3.4, p. 14. In the integrable case the energy and L² norms are
equivalent at a fixed interior (Lemma 2.7). Use the L² closure of the
smooth core. Input the bounded maps representing the leading operator
and the solution of the defining weak equation; their construction from
the forms is separate.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P5

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal
open NonLocalLib.Kernel NonLocalLib.Kernel.JumpSpace NonLocalLib.Kernel.BondHistory

variable {d : ℕ} {ρ : ℝ → ℝ} {Ω : Set (V d)}

open BoundedAverage
variable {a : ℝ → ℝ} {M N : ℝ}

variable {U : Set (V d)} {D : ℝ}

def inside (Ω U : Set (V d)) : Submodule ℝ (H Ω) :=
  (Submodule.span ℝ (smoothCore Ω U)).topologicalClosure

theorem span_stays {v : H Ω} (hv : v ∈ Submodule.span ℝ (smoothCore Ω U)) : Confined U v := by
  induction hv using Submodule.span_induction with
  | mem x hx => exact core_stays (subset_closure hx)
  | zero =>
    filter_upwards [Lp.coeFn_zero (V d) 2 (fieldMeasure Ω)] with x hx _
    exact hx
  | add x y _ _ hx hy =>
    filter_upwards [hx,hy,Lp.coeFn_add x y] with z h₁ h₂ he ho
    rw [he,Pi.add_apply,h₁ ho,h₂ ho,add_zero]
  | smul c x _ hx =>
    filter_upwards [hx,Lp.coeFn_smul c x] with z hz he ho
    rw [he,Pi.smul_apply,hz ho,smul_zero]

theorem inside_confined (v : inside Ω U) : Confined U v.val := by
  have h : v.val ∈ closure ((Submodule.span ℝ (smoothCore Ω U)) : Set (H Ω)) := v.property
  obtain ⟨u,hu,ht⟩ := mem_closure_iff_seq_limit.mp h
  obtain ⟨φ,_,hφ⟩ := (tendstoInMeasure_of_tendsto_Lp ht).exists_seq_tendsto_ae
  have hh : ∀ᵐ x ∂fieldMeasure Ω, ∀ n, x ∉ U → u n x = 0 :=
    ae_all_iff.mpr fun n => span_stays (hu n)
  filter_upwards [hφ,hh] with x hx he ho
  exact tendsto_nhds_unique hx (tendsto_const_nhds.congr fun n => (he (φ n) ho).symm)

-- claim: P5-result-6@1
/-- Theorem 3.4 for the given bounded leading and solution maps in their
L² realization. No compactness, invertibility or dimension hypothesis on
these maps or the interior space is assumed. The inner region has nonempty
interior and a full horizon of clearance. These encode the small-horizon
geometry separately from the operator argument. -/
theorem signed_mass_iff [NeZero d] (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hU : MeasurableSet U) (hc : IsCompact (closure U))
    (hi : closure U ⊆ Ω) (hu : (interior U).Nonempty)
    (hme : Measurable ρ) (hp : ∀ r, 0 ≤ r → 0 ≤ ρ r)
    (hL : LocallyIntegrable (profile (d:=d) ρ) volume)
    (hK : HasCompactSupport (profile (d:=d) ρ)) (hs : PositiveMass d ρ)
    (ham : Measurable a) (hai : Integrable (profile (d:=d) a) volume)
    (ha : ∀ r, D ≤ r → a r = 0)
    (hd : ∀ x ∈ U, ∀ y, ‖y-x‖ < D → y ∈ Ω)
    (L : inside Ω U →L[ℝ] inside Ω U)
    (hE : ∀ v : inside Ω U, ⟪L v,v⟫ = -energy ρ (v : H Ω))
    (K : H Ω →L[ℝ] inside Ω U)
    (hF : ∀ u (v : inside Ω U), ⟪v,L (K u)⟫ =
      2 * ∫ p, perturbation a (v : H Ω) u p ∂both Ω) :
    IsCompactOperator K ↔ (∫ z in Metric.ball (0:V d) D, a ‖z‖) = 0 := by
  have hc' : IsClosed (inside Ω U : Set (H Ω)) :=
    (Submodule.span ℝ (smoothCore Ω U)).isClosed_topologicalClosure
  have : CompleteSpace (inside Ω U) := hc'.completeSpace_coe
  have hs' : smoothCore Ω U ⊆ (inside Ω U : Set (H Ω)) := by
    intro x hx
    exact subset_closure (Submodule.subset_span hx : x ∈ Submodule.span ℝ (smoothCore Ω U))
  exact mass_criterion hΩ hb hU hc hi inside_confined
    (core_infinite hΩ (subset_closure.trans hi) hu hs') hme hp hL hK hs ham hai ha hd L hE K hF

#print axioms signed_mass_iff

end NonLocalLib.Application.P5
