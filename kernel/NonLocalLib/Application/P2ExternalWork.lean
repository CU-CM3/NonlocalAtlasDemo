module

public import NonLocalLib.Application.P2EnergyCoercive
public import NonLocalLib.Application.P2ShearRegular
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 · Work, elastic energy, and the initial layer

The printed proof differentiates the integrated energy and integrates
back from zero. Positive-time regularity justifies the first operation.
The second requires the correct initial energy trace.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Energy

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.EdgeKernel NonLocalLib.Kernel.Interaction Function

open NonLocalLib.Application.P2.Body NonLocalLib.Kernel.PairEnergy

variable {μ : Measure Vec3} [IsFiniteMeasure μ]

open NonLocalLib.Application.P2.Slab
open NonLocalLib.Kernel.ConcentratingShear

theorem shear_integrable (δ t : ℝ) : IntervalIntegrable (path δ).external volume 0 t := by
  have hc : Continuous rate := by
    unfold rate
    exact Continuous.div (by fun_prop) (by fun_prop) (by intro s; positivity)
  change IntervalIntegrable output volume 0 t
  rw [show output = rate from funext total_output]
  exact hc.intervalIntegrable _ _

theorem shear_strain (δ s : ℝ) : (path δ).Φ s = 0 := by
  change (∫ _ : Vec3, (0:ℝ) ∂Slab.μ) = 0
  simp

def Concentration (δ t : ℝ) : Prop :=
  let p := path δ
  PointwiseMotion ∧ p.Regular ∧ IntervalIntegrable p.external volume 0 t ∧
  p.K 0 = 0 ∧ (∀ s, p.Φ s = 0) ∧ (∀ s > 0, HasDerivAt p.total (p.external s) s) ∧
  Tendsto p.total (𝓝[>] (0:ℝ)) (𝓝 (4/15)) ∧ ¬ Tendsto p.V (𝓝[>] (0:ℝ)) (𝓝 0) ∧
  ¬ Integrable (fun z : ℝ × Vec3 => ⟪p.v z.1 z.2,p.b z.1 z.2⟫)
    ((volume.restrict (Ioc 0 t)).prod Slab.μ) ∧
  p.K t + p.Φ t - (∫ s in (0:ℝ)..t, p.external s) = 4/15 ∧ ¬ p.Balance t

-- claim: P2-result-4@2
/-- The same path class contains a bounded unit shear with a nonzero
initial trace. The slice-integrated power is continuous, including at
zero, while the power density is not integrable on the cylinder. -/
theorem positive_gap (δ : ℝ) {t : ℝ} (ht : 0 < t) : Concentration δ t := by
  have hr := regular δ
  have hi := shear_integrable δ t
  have hk : (path δ).K 0 = 0 := initial_kinetic
  have he : (path δ).total = ke := by
    funext s
    change (∫ x, kinetic (fun _ => 1) velocity s x + 0 ∂Slab.μ) = ke s
    simp [ke]
  have hh : (path δ).K t + (path δ).Φ t - (∫ s in (0:ℝ)..t, (path δ).external s)
      = 4/15 := by
    rw [shear_strain,add_zero]
    exact work_gap ht
  have hn : ¬ (path δ).Balance t := by
    intro hw
    unfold Path.Balance at hw
    linarith only [hw,hh]
  refine ⟨model,hr,hi,hk,shear_strain δ,fun _ hs => Path.total_deriv hr hs,?_,?_,
    no_fubini ht,hh,hn⟩
  · rw [he]
    exact Slab.trace
  · intro hv
    apply hn
    refine (Path.work_iff (m := 1) (M := 1) hr ht hi hk (shear_strain δ 0)
      zero_lt_one (ae_of_all _ fun _ => ⟨le_rfl,le_rfl⟩)
      (fun s _ => (shear_strain δ s).ge)).mpr ⟨hv,?_⟩
    rw [show (path δ).Φ = fun _ => 0 from funext (shear_strain δ)]
    exact tendsto_const_nhds

def WorkCriterion (p : Path μ) (t : ℝ) : Prop :=
  (∀ s ≥ 0, ∀ x, ⇑(bond (p.U s) (p.u s x)) =ᵐ[μ] fun y => p.u s y - p.u s x) ∧
  (∀ s > 0, HasDerivAt p.U (p.V s) s ∧ HasDerivAt p.total (p.external s) s) ∧
  Tendsto p.total (𝓝[>] (0:ℝ)) (𝓝 (p.total t - ∫ s in (0:ℝ)..t, p.external s)) ∧
  (p.Balance t ↔ Tendsto p.total (𝓝[>] (0:ℝ)) (𝓝 0)) ∧
  (∀ m M : ℝ, 0 < m → (∀ᵐ x ∂μ, p.ρ x ∈ Icc m M) → (∀ s > 0, 0 ≤ p.Φ s) →
    (p.Balance t ↔ Tendsto p.V (𝓝[>] (0:ℝ)) (𝓝 0) ∧
      Tendsto p.Φ (𝓝[>] (0:ℝ)) (𝓝 0)))

-- claim: P2-result-4@2
/-- Published (61)–(68). A trace criterion for (63), an equivalent
velocity and strain condition under positive density and nonnegative
strain energy, and the same-class obstruction without that trace. -/
theorem external_work {t : ℝ} (ht : 0 < t) :
    (∀ p : Path μ, p.Regular → IntervalIntegrable p.external volume 0 t →
      p.K 0 = 0 → p.Φ 0 = 0 → WorkCriterion p t) ∧
    (∀ δ, Concentration δ t) := by
  refine ⟨?_,fun δ => positive_gap δ ht⟩
  intro p h hi hk hw
  exact ⟨fun _ hs => Path.state_values h hs,
    fun _ hs => ⟨Path.strong_position h hs,Path.total_deriv h hs⟩,
    (Path.initial_trace h ht hi).1,Path.zero_data h ht hi hk hw,
    fun _ _ hm hr hn => Path.work_iff h ht hi hk hw hm hr hn⟩

#print axioms positive_gap
#print axioms external_work

end NonLocalLib.Application.P2.Energy
