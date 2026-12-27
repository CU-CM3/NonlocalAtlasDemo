module

public import NonLocalLib.Application.E6ChamberMajorant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Testing the harmonic extension as a vector field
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

open E6Mild E6MildTests E5Tests
variable {L : Approximation W w}

def Paired (Q : Bulk (volume : Measure E)) (W : Sobolev E hσ) :=
  ∀ (B : Bulk (volume : Measure E)) (D : Layer.Dir E hσ), Match B D →
    ⟪Q,B⟫ = ⟪Layer.extension E hσ W,D⟫

theorem recover_positive (hδ : 0 < δ) (hr : Represents w W) (hw : ∀ᵐ x, 0 ≤ w x) :
    ∃ (Q : Bulk (volume : Measure E)) (a : ℕ → E6Cylinder.tests (univ : Set E)) (b : ℕ → ℝ),
      Paired Q W ∧ (∀ n z, 0 ≤ (a n).val z + b n) ∧
      Tendsto (fun n => interior volume univ hσ (a n)) atTop (𝓝 Q) ∧
      ∀ᵐ x : E, Tendsto (fun n => foot (a n).val x + b n) atTop (𝓝 (w x + δ)) := by
  obtain ⟨a,b,V,hp,hg,ht,ha⟩ := majorants hδ hr hw
  let Y := fun n => interior volume univ hσ (a n)
  have hc : CauchySeq Y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp ht.cauchySeq ε hε
    refine ⟨N,fun n hn m hm => ?_⟩
    rw [dist_eq_norm,show ‖Y n - Y m‖ = ‖V n - V m‖ from (hg n).dist (hg m),
      ← dist_eq_norm]
    exact hN n hn m hm
  obtain ⟨Q,hQ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨Q,a,b,?_,hp,hQ,ha⟩
  intro B D hm
  apply tendsto_nhds_unique (hQ.inner (𝕜 := ℝ) (tendsto_const_nhds (x := B)))
  exact (ht.inner (𝕜 := ℝ) tendsto_const_nhds).congr'
    (Eventually.of_forall fun n => ((hg n).inner hm).symm)

theorem Paired.energy (hQ : Paired Q W) (a : E6Cylinder.tests Ω) :
    ∃ V : Sobolev E hσ, Represents (foot a.val) V ∧
      ⟪Q,interior volume Ω hσ a⟫ = Column.cost hσ * ⟪W,V⟫ := by
  obtain ⟨Z,hz,V,hb,hr⟩ := core_global (show Core Ω a.val from a.property) hσ
  exact ⟨V,hr,(hQ _ Z hz).trans (Layer.half_space W hb)⟩

end NonLocalLib.Application.E6Cylinder.Trajectories
