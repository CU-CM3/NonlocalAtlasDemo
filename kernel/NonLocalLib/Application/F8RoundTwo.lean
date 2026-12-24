module

public import NonLocalLib.Application.F8
public import NonLocalLib.Kernel.CFBallCut
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set Metric Module NonLocalLib.Kernel NonLocalLib.Kernel.LocalFatou NonLocalLib.Kernel.PhaseLimit NonLocalLib.Kernel.BallCut
open scoped RealInnerProductSpace Pointwise NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.F8

variable {ε s r : ℝ}

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem inScaledBall (hε : 0 < ε) (x : E) (r : ℝ) :
    ε • x ∈ ball (0:E) r ↔ x ∈ ball (0:E) (r/ε) := by
  rw [mem_ball,mem_ball,dist_zero_right,dist_zero_right,norm_smul,Real.norm_of_nonneg hε.le,
    lt_div_iff₀ hε,mul_comm]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem scaleKernel (hε : 0 < ε) (s : ℝ) (z : E × E) :
    coefficient (ball (0:E) 1) s (ε • z) =
      ε^(-(finrank ℝ E:ℝ)-2*s) * coefficient (ball (0:E) (1/ε)) s z := by
  classical
  simp only [coefficient,Prod.smul_fst,Prod.smul_snd,inScaledBall hε,
    Fractional.weight,← smul_sub,norm_smul,Real.norm_of_nonneg hε.le,
    Real.mul_rpow hε.le (norm_nonneg _)]
  split_ifs <;> ring

def unscaled (s R : ℝ) (W : ℝ → ℝ) (u : E → ℝ) :=
  pairs volume (coefficient (ball 0 R) s) u + potential (volume.restrict (ball 0 R)) W u

def original (s ε : ℝ) (W : ℝ → ℝ) (u : E → ℝ) :=
  ENNReal.ofReal (ε^(2*s)) * pairs volume (coefficient (ball 0 1) s) u +
    potential (volume.restrict (ball 0 1)) W u

theorem energyScaling (hε : 0 < ε) (s : ℝ) (W : ℝ → ℝ) (u : E → ℝ) :
    original s ε W u =
      ENNReal.ofReal (ε^finrank ℝ E) * unscaled s (1/ε) W (fun x => u (ε • x)) := by
  rw [unscaled,original,mul_add]
  congr 1
  · unfold pairs
    rw [massDilation (volume.prod volume) _ hε,finrank_prod]
    have hd (z : E × E) : density (coefficient (ball (0:E) 1) s) u (ε • z) =
        ENNReal.ofReal (ε^(-(finrank ℝ E:ℝ)-2*s)) *
          density (coefficient (ball (0:E) (1/ε)) s) (fun x => u (ε • x)) z := by
      rw [density,density,scaleKernel hε,mul_assoc,ENNReal.ofReal_mul (by positivity)]
      rfl
    simp_rw [hd]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← mul_assoc,← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul (by positivity),
      pow_add, ← Real.rpow_natCast ε (finrank ℝ E),← Real.rpow_add hε,
      ← Real.rpow_add hε,← Real.rpow_add hε]
    congr 3
    ring
  · rw [potential,potential,← lintegral_indicator measurableSet_ball,
      ← lintegral_indicator measurableSet_ball,massDilation volume _ hε]
    congr 1
    apply lintegral_congr
    intro x
    simp [indicator,inScaledBall hε]

def growth (n : ℕ) (s R : ℝ) :=
  if s < 1/2 then R^((n:ℝ)-2*s) else
    if s = 1/2 then R^((n:ℝ)-1) * Real.log R else R^((n:ℝ)-1)

def renormalizer (s ε : ℝ) :=
  if s < 1/2 then ε^(2*s) else if s = 1/2 then |ε*Real.log ε| else ε

theorem scaleGrowth (hε : ε ∈ Ioo (0:ℝ) 1) (n : ℕ) (s : ℝ) :
    ε^n * growth n s (1/ε) = renormalizer s ε := by
  have hp := hε.1
  have h (a : ℝ) : ε^n * (1/ε)^((n:ℝ)-a) = ε^a := by
    rw [one_div,Real.inv_rpow hp.le,← Real.rpow_neg hp.le,← Real.rpow_natCast,
      ← Real.rpow_add hp,show (n:ℝ) + -((n:ℝ)-a) = a by ring]
  unfold growth renormalizer
  split_ifs
  · exact h _
  · rw [← mul_assoc,h,Real.rpow_one,one_div,Real.log_inv,
      abs_of_neg (mul_neg_of_pos_of_neg hp (Real.log_neg hp hε.2))]
    ring
  · rw [h,Real.rpow_one]

-- claim: F8-t1-6@2
/-- Theorem 1.6, pp. 3-4. Scale the actual interior and exterior pair
integrals and the well potential. The three large-ball bounds transfer
to one constant on the unit ball, including the logarithmic normalization.
The unscaled minimizer growth estimate cited in [23] is an input. -/
theorem unitEnergy (hε : ε ∈ Ioo (0:ℝ) 1) (s : ℝ) (W : ℝ → ℝ) (u : E → ℝ)
    {C : ℝ} (hC : 0 ≤ C)
    (hg : unscaled s (1/ε) W (fun x => u (ε • x)) ≤
      ENNReal.ofReal (C * growth (finrank ℝ E) s (1/ε))) :
    original s ε W u / ENNReal.ofReal (renormalizer s ε) ≤ ENNReal.ofReal C := by
  have hp := hε.1
  have hd : 0 < renormalizer s ε := by
    have h := mul_neg_of_pos_of_neg hp (Real.log_neg hp hε.2)
    unfold renormalizer
    split_ifs <;> first | positivity | exact abs_pos.mpr h.ne
  rw [ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top,energyScaling hp]
  apply (mul_le_mul_right hg _).trans_eq
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_mul hC,← scaleGrowth hε
    (finrank ℝ E),mul_left_comm]

#print axioms unitEnergy

-- claim: F8-t1-7@1
/-- Theorem 1.7, p. 4. Exact rescaling of the threshold set. The small
ε/r condition places the dilated ball in the large-radius regime and
the Jacobian preserves the same density constant. Establishing density
for unscaled minimizers as in [23] is a separate problem. -/
theorem phaseDensity (hε : 0 < ε) (u : E → ℝ) (θ : ℝ)
    {c R : ℝ} (hsize : R*ε ≤ r)
    (h : R ≤ r/ε → c*(r/ε)^finrank ℝ E ≤
      volume.real {x ∈ ball (0:E) (r/ε) | θ < u (ε • x)}) :
    c*r^finrank ℝ E ≤ volume.real {x ∈ ball (0:E) r | θ < u x} := by
  have hd := h ((le_div_iff₀ hε).mpr hsize)
  have he : {x ∈ ball (0:E) r | θ < u x} =
      ε • {x ∈ ball (0:E) (r/ε) | θ < u (ε • x)} := by
    ext x
    rw [mem_smul_set_iff_inv_smul_mem₀ hε.ne']
    simp only [mem_ofPred_eq,smul_inv_smul₀ hε.ne',← inScaledBall hε]
  rw [he,measureReal_def,Measure.addHaar_smul_of_nonneg volume hε.le,
    ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_left hd (by positivity))
  rw [div_pow]
  exact le_of_eq (by field_simp)

#print axioms phaseDensity

end NonLocalLib.Application.F8
