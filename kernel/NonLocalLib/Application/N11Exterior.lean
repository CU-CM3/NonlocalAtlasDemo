module

public import NonLocalLib.Application.N11Stiffness
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# N11 · Exterior interaction for zero extensions

Partition the double integral. The two cross terms agree and the
exterior square contributes zero. The last result isolates exactly
the boundary flux identity still needed for equation (3).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N11.Critical

open MeasureTheory Real Set
variable {d : ℕ} {S : Set (Space d)} {s t c : ℝ} {u v : Space d → ℝ}

private theorem split_right (f : Space d × Space d → ℝ)
    (hf : Integrable f (volume.prod volume)) (T : Set (Space d)) (hS : MeasurableSet S) :
    (∫ z in T ×ˢ Set.univ, f z ∂(volume.prod volume)) =
      (∫ z in T ×ˢ S, f z ∂(volume.prod volume)) +
      (∫ z in T ×ˢ Sᶜ, f z ∂(volume.prod volume)) := by
  have hm := hf.integrableOn (s:=T ×ˢ Set.univ)
  unfold IntegrableOn at hm
  rw [← Measure.prod_restrict,Measure.restrict_univ] at hm ⊢
  rw [← Measure.prod_restrict,← Measure.prod_restrict]
  have hst : MeasurableSet ((Set.univ : Set (Space d)) ×ˢ S) := MeasurableSet.univ.prod hS
  have he : ((Set.univ : Set (Space d)) ×ˢ S)ᶜ = (Set.univ : Set (Space d)) ×ˢ Sᶜ := by
    ext z
    simp
  have h := integral_add_compl hst hm
  rw [he,← Measure.prod_restrict,← Measure.prod_restrict,Measure.restrict_univ] at h
  exact h.symm

theorem mixed_split (hS : MeasurableSet S) (hu : ∀ x ∉ S, u x = 0)
    (hv : ∀ x ∉ S, v x = 0)
    (hi : Integrable (mixed t u v) (volume.prod volume)) :
    (∫ z, mixed t u v z ∂(volume.prod volume)) =
      (∫ x in S, ∫ y in S, mixed t u v (x,y)) +
      2 * ∫ x in S, u x * v x * ∫ y in Sᶜ, (dist x y ^ ((d:ℝ)+t))⁻¹ := by
  have he : ((S ×ˢ (Set.univ : Set (Space d)))ᶜ) = Sᶜ ×ˢ Set.univ := by ext z; simp
  have h := integral_add_compl (hS.prod MeasurableSet.univ) hi
  have swap : (fun z : Space d × Space d => mixed t u v z.swap) = mixed t u v := by
    ext z
    simp only [mixed,Prod.fst_swap,Prod.snd_swap,dist_comm z.2 z.1]
    ring
  have hc := setIntegral_prod_swap (μ:=volume) (ν:=volume) S Sᶜ (mixed t u v)
  rw [swap] at hc
  have hz : (∫ z in Sᶜ ×ˢ Sᶜ, mixed t u v z ∂(volume.prod volume)) = 0 := by
    rw [← integral_zero (μ:=(volume.prod volume).restrict (Sᶜ ×ˢ Sᶜ)) (G:=ℝ)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (hS.compl.prod hS.compl)] with z hz
    simp only [mixed,hu _ hz.1,hu _ hz.2,zero_sub,neg_zero,zero_mul,zero_div]
  rw [he,split_right _ hi S hS,split_right _ hi Sᶜ hS,hc,hz,add_zero,
    setIntegral_prod _ hi.integrableOn,setIntegral_prod _ hi.integrableOn] at h
  rw [← h,add_assoc,← two_mul]
  congr 2
  apply setIntegral_congr_fun hS
  intro x _
  dsimp only
  rw [← integral_const_mul]
  apply setIntegral_congr_fun hS.compl
  intro y hy
  simp [mixed,hu y hy,hv y hy,div_eq_mul_inv]

-- claim: N11-t5@1
/-- Reduce equality of the two stiffness formulas to the a.e. exterior
flux calculation for the domain. With c = C(d,s)/2 the boundary
coefficient is C(d,s)/(2s). The flux assumption itself is not proved. -/
theorem boundary_reduction (hS : MeasurableSet S) (hs : 0 < s)
    (hu : ∀ x ∉ S, u x = 0) (hv : ∀ x ∉ S, v x = 0)
    (hi : Integrable (mixed (2*s) u v) (volume.prod volume))
    (B : Space d → ℝ)
    (flux : ∀ᵐ x ∂volume.restrict S,
      B x = (2*s)*(∫ y in Sᶜ, (dist x y ^ ((d:ℝ)+2*s))⁻¹)) :
    c * (∫ z, mixed (2*s) u v z ∂(volume.prod volume)) =
      c * (∫ x in S, ∫ y in S, mixed (2*s) u v (x,y)) +
      c/s * (∫ x in S, u x * v x * B x) := by
  have he : (∫ x in S, u x * v x * B x) = (2*s) *
      (∫ x in S, u x * v x * ∫ y in Sᶜ, (dist x y ^ ((d:ℝ)+2*s))⁻¹) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [flux] with x hx
    rw [hx]
    ring
  rw [mixed_split hS hu hv hi,he]
  field_simp

#print axioms mixed_split
#print axioms boundary_reduction
end NonLocalLib.Application.N11.Critical
