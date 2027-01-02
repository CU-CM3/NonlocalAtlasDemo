module

public import NonLocalLib.Kernel.LongitudinalOperator
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The local matrix of the longitudinal term

The first fourth-moment pairing gives the diagonal Laplacian.
The other two pairings give equal mixed derivatives.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Longitudinal

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Module Real FourierTransform NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel.RadialDerivative NonLocalLib.Kernel.L2Multiplier

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {k : ℝ → ℝ} {e g : E}

variable {ι : Type*} [Fintype ι]

def lap (b : OrthonormalBasis ι ℝ E) (u : Data E) :=
  ∑ i, localComponent (b i) (localComponent (b i) u)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem tangent_symbol (e ξ : E) :
    multiplier 1 (localCycles e) ξ = Complex.I * (⟪e,freq ξ⟫ : ℂ) := by
  rw [multiplier,Real.rpow_one,localCycles,freq,real_inner_smul_right,real_inner_smul_right]
  push_cast
  ring

theorem mixed (he : ‖e‖ = 1) (hg : ‖g‖ = 1) (u : Data E) :
    ⇑(localComponent e (localComponent g u)) =ᵐ[volume] fun ξ =>
      -((⟪e,freq ξ⟫ * ⟪g,freq ξ⟫ : ℝ) : ℂ) * u ξ := by
  filter_upwards [(local_bound he).apply_ae (localComponent g u),
    (local_bound hg).apply_ae u] with ξ h₁ h₂
  rw [localComponent,h₁,localComponent,h₂,tangent_symbol,tangent_symbol,Complex.ofReal_mul]
  linear_combination ((⟪e,freq ξ⟫ : ℂ) * (⟪g,freq ξ⟫ : ℂ) * u ξ) * Complex.I_sq

theorem lap_ae (b : OrthonormalBasis ι ℝ E) (u : Data E) :
    ⇑(lap b u) =ᵐ[volume] fun ξ => -((‖freq ξ‖^2 : ℝ) : ℂ) * u ξ := by
  unfold lap
  filter_upwards [Lp.coeFn_finsetSum Finset.univ
    (fun i => localComponent (b i) (localComponent (b i) u)),
    ae_all_iff.mpr fun i => mixed (b.orthonormal.1 i) (b.orthonormal.1 i) u] with ξ hs hm
  rw [hs,Finset.sum_apply,← b.sum_sq_inner_right,Complex.ofReal_sum,
    ← Finset.sum_neg_distrib,Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by simpa [sq] using hm i

theorem matrix_entry (hk : Profile E k) (he : ‖e‖ = 1) (hg : ‖g‖ = 1)
    (b : OrthonormalBasis ι ℝ E) (u : Data E) :
    (-((finrank ℝ E : ℂ) + 2)) • localEntry e g u =
      (⟪e,g⟫ : ℂ) • lap b u + (2:ℂ) • localComponent e (localComponent g u) := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_smul (-((finrank ℝ E : ℂ) + 2)) (localEntry e g u),
    Lp.coeFn_add ((⟪e,g⟫ : ℂ) • lap b u) ((2:ℂ) • localComponent e (localComponent g u)),
    Lp.coeFn_smul (⟪e,g⟫ : ℂ) (lap b u),
    Lp.coeFn_smul (2:ℂ) (localComponent e (localComponent g u)),
    (principal_bound hk he hg).apply_ae u,lap_ae b u,mixed he hg u] with ξ h₁ h₂ h₃ h₄ hs hl hm
  rw [h₁,h₂,Pi.add_apply,h₃,h₄,Pi.smul_apply,Pi.smul_apply,Pi.smul_apply,
    localEntry,hs,hl,hm,principal]
  simp only [smul_eq_mul]
  have hn : (finrank ℝ E : ℂ) + 2 ≠ 0 := by
    exact_mod_cast (show (finrank ℝ E : ℝ) + 2 ≠ 0 by positivity)
  push_cast
  field_simp
  ring

end NonLocalLib.Kernel.Longitudinal
