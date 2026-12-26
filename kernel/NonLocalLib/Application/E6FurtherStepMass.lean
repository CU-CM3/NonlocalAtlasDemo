module

public import NonLocalLib.Application.E6FurtherSmoothing
public import NonLocalLib.Application.E6EulerWeakStep
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Mass balance at a single resolvent step

Use the compact-test endpoint identity on one atom. The cutoff
argument for the endpoint form includes m = m*, so the discrete
mass equality survives without a strict scaling margin.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Spectral
open E6Conservation E12Energy Module FourierTransform
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {σ c r : ℝ} {φ ψ : E → ℝ} {ξ z : E}

variable [Nontrivial E]

open E6TimePairing
variable {hσ : σ ∈ Ioo (0:ℝ) 2} {m a b : ℝ} {W : Sobolev E hσ}
    {P Q : Energy (bond E σ)} {w : E → ℝ}
    {f : Lp ℝ 1 (volume : Measure E)} {U : ℝ≥0 → Lp ℝ 1 (volume : Measure E)}

variable {J : Resolver (volume : Measure E)} {T : Flow (bounded (volume : Measure E))}
    {g : State E} {V : ℝ≥0 → State E}

variable {h : ℝ}

theorem step_flux (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hJ : Stationary volume (bond E σ) m J) (hh : 0 < h)
    (v : bounded (volume : Measure E)) :
    Distributional volume (Measure.dirac (0:ℝ)) σ (h * coefficient E σ) m
      v.val (J h v).val (fun z => (J h v).val z.1) := by
  intro ψ hd hk
  let c := coefficient E σ
  have hc : 0 < c := coefficient_pos hσ
  let u := (J h v).val
  have hi : Integrable (E6Conservation.image volume (exponent E σ) (h*c) ψ) volume := by
    have hg : Integrable (gain 2 (exponent E σ)) (volume : Measure E) :=
      gain_int volume (lt_add_of_pos_right _ hσ.1) (add_lt_add_right hσ.2 _)
    exact (E6EulerWeakStep.finite (hd.of_le (by norm_num)) hk hg).integral_prod_right.const_mul _
  obtain ⟨M,_,hM⟩ := E6StepMoment.bound (J h v)
  have hb : ∀ᵐ x, ‖pressure m (u x)‖ ≤ M^m := by
    filter_upwards [hM] with x hx
    rw [Real.norm_eq_abs,E6Dissipation.size hm]
    exact Real.rpow_le_rpow (abs_nonneg _) hx hm.le
  have hp : Integrable (fun x => pressure m (u x) *
      E6Conservation.image volume (exponent E σ) (h*c) ψ x) volume :=
    hi.bdd_mul ((pcontinuous hm).measurable.comp
      (Lp.stronglyMeasurable u).measurable).aestronglyMeasurable hb
  have hz := hp.comp_fst (Measure.dirac (0:ℝ))
  simp only [E6BoundedTest.signed_pressure hm]
  refine ⟨hz,?_⟩
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuous hd.continuous
  have ht : E6TimePairing.Bounded ψ B :=
    ⟨hd.continuous.measurable,fun x => by rw [← Real.norm_eq_abs]; exact hB x⟩
  rw [integral_prod _ hz]
  simp only [integral_const,probReal_univ,one_smul,sub_mul]
  rw [integral_sub (ht.finite _) (ht.finite _)]
  change lin volume ψ (J h v).val - lin volume ψ v.val = _
  rw [E6EulerWeakStep.identity_step hσ hc hm hJ hh hd hk v,neg_mul,E6Mild.dual,
    ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  simp only [E6Conservation.image,c]
  ring

theorem mass_step (hσ : σ ∈ Ioo (0:ℝ) 2) (hm : 0 < m)
    (hm' : max ((finrank ℝ E : ℝ)-σ) 0 / (finrank ℝ E : ℝ) ≤ m)
    (hJ : Stationary volume (bond E σ) m J) (hh : 0 < h)
    (v : bounded (volume : Measure E)) :
    (∫ x, (J h v).val x) = ∫ x, v.val x := by
  have hd : 0 < (finrank ℝ E:ℝ) := by exact_mod_cast (finrank_pos (R := ℝ) (M := E))
  have hdim : (finrank ℝ E:ℝ)*(1-m) ≤ σ := by
    have hx := (le_max_left _ _).trans ((div_le_iff₀ hd).mp hm')
    linarith only [hx]
  have hu := L1.integrable_coeFn (J h v).val
  apply slab_mass hσ hm hdim (L1.integrable_coeFn v.val) hu
    (hu.comp_fst (Measure.dirac (0:ℝ))) _ (step_flux hσ hm hJ hh v)
  intro _
  obtain ⟨M,_,hM⟩ := E6StepMoment.bound (J h v)
  exact ⟨M,Measure.quasiMeasurePreserving_fst.ae hM⟩

#print axioms mass_step

end Spectral

end NonLocalLib.Application.E6Continue
