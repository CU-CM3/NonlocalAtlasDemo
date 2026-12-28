module

public import NonLocalLib.Application.E5FifthInitial
public import NonLocalLib.Application.E6FifthEvolution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E5 · The homogeneous energy construction

de Pablo, Quirós, Rodríguez and Vázquez, arXiv:1001.2383v1 (2010).
The pressure is extended harmonically into the actual Dirichlet-energy
completion. The equations now hold for the original time tests on [0,b].
No bulk L² estimate for the extension is inferred.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5Fifth
open MeasureTheory Filter Topology Real Set Module
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open E5Harmonic E5Physical E5Raw E6Continue E6Continue.Spectral E6TimePairing
open E6Continue.Distribution
open scoped NNReal ENNReal RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m a b : ℝ} {f g : State E} {U V : ℝ≥0 → State E}
    {G : ℝ → Sobolev E oneOrder}

theorem half_space (hu : E6Continue.Initial.BoundedEnergy oneOrder m f U) :
    EnergyTrace m f U := by
  obtain ⟨hw,_,G,hG,_,htr,hi⟩ := hu
  have hU : Continuous (fun t : ℝ => U t.toNNReal) := hw.time.comp continuous_real_toNNReal
  let W := fun t => restore E (G t,0)
  have he (t : ℝ) : trace E (W t) = G t ∧ residual E (W t) = 0 :=
    Prod.mk.inj (restored (lift_mem (G t)))
  refine ⟨hw.initial,hU.continuousAt,fun b _ => hU.integrableOn_Icc.mono_set Ioc_subset_Icc_self,
    W,?_,?_⟩
  · filter_upwards [htr] with t ht hp
    rw [hasTrace_iff,(he t).1]
    exact ht hp
  intro b hb
  have hW : MemLp W 2 (volume.restrict (Ioc 0 b)) := by
    have hg : MemLp G 2 (volume.restrict (Ioc 0 b)) := hG.mono_measure (Measure.restrict_mono Ioc_subset_Ioi_self le_rfl)
    have h₁ := hg.continuousLinearMap_comp (ContinuousLinearMap.inl ℝ (Sobolev E oneOrder)
      (Modes E))
    exact h₁.continuousLinearMap_comp (restore E)
  refine ⟨hW,?_⟩
  intro η hη p u
  have htest : Test (bond E 1) u.val (inverse E oneOrder (face u)) :=
    ⟨face_lift u,u.property.2.exists_bound_of_continuous u.property.1.continuous⟩
  have hc : Continuous (fun t : ℝ => lin volume u.val (U t.toNNReal)) :=
    (lin_cts htest).comp hU
  have hwi := hW.integrable (by norm_num)
  have hi' : IntegrableOn (fun t => ⟪E5Physical.field p u,W t⟫) (Ioc 0 b) :=
    Integrable.const_inner (𝕜:=ℝ) _ hwi
  rw [← integral_const_mul]
  simp only [← mul_assoc]
  apply initial_test hb (continuous_const.mul hc) hi' _ η hη
  intro a ha hab ξ hξ
  have ht : CompactIdentity volume (bond E 1) a b U (fun t => inverse E oneOrder (G t)) := by
    intro φ hd hk hz
    obtain ⟨P,hP,_,_,h⟩ := hi a b ha hab φ hd hk hz
    refine ⟨fun t => inverse E oneOrder (P t),fun t => (hP t).lift,?_⟩
    simpa only [inner_inverse] using h
  have h₁ := separated ht u.property.1 u.property.2 (face_lift u) hξ
  change (∫ t in Ioc a b, p.val 0 * lin volume u.val (U t.toNNReal) * deriv ξ t) =
    ∫ t in Ioc a b, ⟪E5Physical.field p u,W t⟫ * ξ t
  simp only [mul_assoc]
  rw [integral_const_mul,h₁,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with t
  rw [field_pair,(he t).1,(he t).2,inner_zero_right,add_zero,inner_inverse]
  rw [show ⟪p.val 0 • face u,G t⟫ = p.val 0 * ⟪face u,G t⟫ from
    real_inner_smul_left (face u) (G t) (p.val 0),mul_assoc]

#print axioms half_space

end NonLocalLib.Application.E5Fifth
