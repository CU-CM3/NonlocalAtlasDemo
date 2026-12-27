module

public import NonLocalLib.Application.E6ChamberPolar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Dirichlet spectrum in the trace realization of (4.1)

The spectral pair and its trace realization specify the operator, independently
of the data and of the solutions. This is the spectral convention of Section 4,
not the restricted whole-space fractional Laplacian. The construction of the
Dirichlet eigenbasis and the extension isometry are not proved in this file.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Cylinder.Trajectories
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  {e : HilbertBasis ℕ ℝ H} {a b : ℕ → ℝ} {x y u v : H}

open E6Continue
open E6Continue.Clock (mu mu_pos)
open E6Mild (Resolver width)
open NonLocalLib.Kernel ContractiveExtension E6StepMoment
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
    {Ω : Set E} {σ m h : ℝ} {hσ : σ ∈ Ioo (0:ℝ) 2}
    {hb : Bornology.IsBounded Ω}
local notation "ν₀" => volume.restrict Ω

/-- The fixed orthonormal Dirichlet eigenbasis and positive eigenvalues in
Section 4. No eigenvalue spacing or growth condition is needed. -/
structure Modes (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  basis : HilbertBasis ℕ ℝ H
  val : ℕ → ℝ
  positive : ∀ k, 0 < val k

def Modes.weight (D : Modes H) (σ : ℝ) (k : ℕ) := D.val k ^ (σ / 2)

theorem Modes.pos (D : Modes H) (σ : ℝ) (k : ℕ) : 0 < D.weight σ k :=
  Real.rpow_pos_of_pos (D.positive k) _

/-- The spectral Dirichlet realization of the energy in Section 4,
pp. 11–12. The squared spectral trace norm is the minimum extension
energy. Only the minimum for single eigenvectors will be needed. -/
structure Realization (hb : Bornology.IsBounded Ω) (D : Modes (Base (volume.restrict Ω)))
    (hσ : σ ∈ Ioo (0:ℝ) 2) : Prop where
  trace : ∀ U : chamber volume Ω hσ, ∃ r ≤ mu σ * ‖U‖^2,
    HasSum (fun k => D.weight σ k * ⟪D.basis k,tr volume hb hσ U⟫^2) r
  lift : ∀ k, ∃ P : chamber volume Ω hσ, tr volume hb hσ P = D.basis k ∧
    mu σ * ‖P‖^2 = D.weight σ k

variable {D : Modes (Base (volume.restrict Ω))}

omit [Nontrivial E] in
theorem Realization.mode (hd : Realization hb D hσ) (k : ℕ) :
    ∃ P : chamber volume Ω hσ, tr volume hb hσ P = D.basis k ∧
      ∀ U, mu σ * ⟪U,P⟫ = D.weight σ k * ⟪D.basis k,tr volume hb hσ U⟫ := by
  obtain ⟨P,hP,he⟩ := hd.lift k
  refine ⟨P,hP,polar_mode _ _ (D.basis.orthonormal.norm_eq_one k) ?_ hP he⟩
  intro U
  obtain ⟨r,hr,hs⟩ := hd.trace U
  rw [← hs.tsum_eq] at hr
  exact (hs.summable.le_tsum k (fun i _ => mul_nonneg (D.pos σ i).le (sq_nonneg _))).trans hr

end NonLocalLib.Application.E6Cylinder.Trajectories
