module

public import NonLocalLib.Application.E6ChamberGlobal
public import NonLocalLib.Application.E6ChamberFluxSign
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Removing the shift in the comparison principle
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open E5Harmonic E6Continue E6Continue.Spectral E5Physical Module
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension E6StepMoment
open scoped RealInnerProductSpace ContDiff Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h c r B δ : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {u v : Space E → ℝ} {f g w : E → ℝ}
    {P Q : Bulk (volume : Measure E)} {A D : Layer.Dir E hσ}
    {W : Sobolev E hσ} {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω


local notation "everywhere" => (univ : Set E)
variable {b : ℝ} {a : tests Ω} {p : tests (univ : Set E)}
local notation "𝕌" => (volume : Measure E)
open SignTest

variable {U : chamber (volume : Measure E) Ω hσ}

open OrderGap

theorem sign_limit (hh : 0 < h) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hr : Represents w W) (hw : ∀ᵐ x, 0 ≤ w x)
    (hf : Integrable f ν₀)
    (hq : ∀ Q, Paired Q W → Flux Ω hσ h (U.val-Q) f) (n : ℕ) :
    (∫ x, f x * smooth n (tr volume hb hσ U x - w x) ∂ν₀) ≤ 0 := by
  let δ := fun k : ℕ => 1/((k:ℝ)+1)
  have ht : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hw' := hr.1
  have h₁ : Tendsto (fun k => ∫ x, f x * smooth n
      (tr volume hb hσ U x - (w x + δ k)) ∂ν₀) atTop
      (𝓝 (∫ x, f x * smooth n (tr volume hb hσ U x - w x) ∂ν₀)) := by
    have hc := SignTest.continuous n
    refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖) (fun k => ?_)
      hf.norm (fun k => Eventually.of_forall fun x => ?_) ?_
    · exact hf.aestronglyMeasurable.mul (hc.comp_aestronglyMeasurable
        ((Lp.stronglyMeasurable _).aestronglyMeasurable.sub
          (hw'.aestronglyMeasurable.add aestronglyMeasurable_const)))
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (SignTest.unit n _)
    exact Eventually.of_forall fun x => by
      simpa only [add_zero,Function.comp_apply] using (tendsto_const_nhds (x := f x)).mul
        ((hc.tendsto _).comp ((tendsto_const_nhds (x := tr volume hb hσ U x)).sub
          (ht.const_add (w x))))
  apply le_of_tendsto h₁
  filter_upwards with k
  obtain ⟨Q,p,b,hP,hb',hp,hw''⟩ := recover_positive (show 0 < δ k by unfold δ; positivity) hr hw
  exact (hq _ hP).sign_at hh ho hb hb' hp hw'' n

theorem compare_flux (hh : 0 < h) (ho : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hr : Represents w W) (hw : ∀ᵐ x, 0 ≤ w x)
    (hf : Integrable f ν₀) (hg : Integrable g ν₀)
    (hq : ∀ Q, Paired Q W → Flux Ω hσ h (U.val-Q) (f-g))
    (horder : ∀ᵐ x ∂ν₀, 0 < tr volume hb hσ U x - w x ↔ 0 < f x) :
    plus ν₀ f ≤ plus ν₀ g := by
  have ht : AEStronglyMeasurable (fun x => tr volume hb hσ U x - w x) ν₀ :=
    (Lp.stronglyMeasurable _).aestronglyMeasurable.sub hr.1.aestronglyMeasurable
  apply le_of_tendsto (SignTest.convergence hf ht horder)
  filter_upwards with n
  have hi (z : E → ℝ) (hz : Integrable z ν₀) :
      Integrable (fun x => z x * smooth n (tr volume hb hσ U x - w x)) ν₀ :=
    hz.mul_bdd ((SignTest.continuous n).comp_aestronglyMeasurable ht)
      (Eventually.of_forall fun _ => SignTest.unit n _)
  have he := sign_limit hh ho hb hr hw (hf.sub hg) hq n
  simp only [Pi.sub_apply,sub_mul,integral_sub (hi f hf) (hi g hg)] at he
  exact (sub_nonpos.mp he).trans (forcing hg ht n)

end NonLocalLib.Application.E6Cylinder.Trajectories
