module

public import NonLocalLib.Application.E6ChamberWall
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The difference of the two fluxes tested away from the lateral wall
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

structure Flux (Ω : Set E) (hσ : σ ∈ Ioo (0:ℝ) 2) (h : ℝ)
    (P : Bulk (volume : Measure E)) (f : E → ℝ) : Prop where
  finite : Integrable f (volume.restrict Ω)
  eqn : ∀ a : tests Ω, (∫ x, f x * foot a.val x ∂volume.restrict Ω) =
    -⟪h • P,interior volume Ω hσ a⟫

omit [Nontrivial E] in
theorem wall_pair (hσ : σ ∈ Ioo (0:ℝ) 2) (a : tests Ω) (hp : ∀ z, 0 ≤ p.val z + b)
    (n : ℕ) {C : ℝ} (hC : 0 ≤ C) (hd : ∀ x, deriv (cutoff b n) x ∈ Icc 0 C) :
    let A := interior volume Ω hσ a - interior volume univ hσ p
    let D := interior volume Ω hσ (wallTest a hp n)
    0 ≤ ⟪A,D⟫ ∧ ‖D‖ ≤ C * ‖A‖ := by
  intro A D
  have he : ∀ᵐ z ∂cylinder E, D z =
      deriv (cutoff b n) ((a.val-p.val) (WithLp.toLp 2 z)) • A z :=
    wall_gradient a hp n
  constructor
  · rw [L2.inner_def]
    apply integral_nonneg_of_ae
    filter_upwards [he] with z hz
    rw [hz,real_inner_smul_right,real_inner_self_eq_norm_sq]
    exact mul_nonneg (hd _).1 (sq_nonneg _)
  · rw [← Real.norm_of_nonneg hC,← norm_smul]
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [he,Lp.coeFn_smul C A] with z hz hs
    rw [hz,hs,Pi.smul_apply,norm_smul,norm_smul,Real.norm_of_nonneg hC,
      Real.norm_of_nonneg (hd _).1]
    exact mul_le_mul_of_nonneg_right (hd _).2 (norm_nonneg _)

omit [Nontrivial E] in
theorem Flux.approx (hP : Flux Ω hσ h P f) (hh : 0 < h)
    (a : tests Ω) (hp : ∀ z, 0 ≤ p.val z + b) (n : ℕ) {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ x, deriv (cutoff b n) x ∈ Icc 0 C) :
    let A := interior volume Ω hσ a - interior volume univ hσ p
    (∫ x, f x * smooth n (foot a.val x - (foot p.val x + b)) ∂ν₀) ≤
      h * (‖P-A‖ * (C * ‖A‖)) := by
  intro A
  obtain ⟨hg,hn⟩ := wall_pair hσ a hp n hC hd
  simp only [← sub_sub]
  exact (hP.eqn (wallTest a hp n)).le.trans (defect_control P A _ hh hg hn)

end NonLocalLib.Application.E6Cylinder.Trajectories
