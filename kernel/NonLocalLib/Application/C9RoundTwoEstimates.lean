module

public import NonLocalLib.Application.C9
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace NNReal ENNReal

noncomputable section

namespace NonLocalLib.Application.C9

variable {n : ℕ} {p : ℝ≥0∞} {D : Space n → Space n}

/-- Apply the componentwise Riesz transforms supplied by R. -/
def combined (R : Fin n → (Space n → ℝ) → Space n → ℝ) (D : Space n → Space n) :=
  ∑ j, R j (fun x => D x j)

def scaledPotential (s C : ℝ) (g : Space n → ℝ) (x : Space n) : ℝ :=
  ∫ y, C * ‖x - y‖ ^ (s - n) * g y

variable {R : Fin n → (Space n → ℝ) → Space n → ℝ}

theorem combinedEstimate (hp : 1 ≤ p) (hD : MemLp D p) {B : ℝ≥0∞}
    (hR : ∀ j g, MemLp g p → eLpNorm (R j g) p ≤ B * eLpNorm g p) :
    eLpNorm (combined R D) p ≤ (n : ℝ≥0∞) * B * eLpNorm D p := by
  have bound (j : Fin n) :
      eLpNorm (R j (fun x => D x j)) p ≤ B * eLpNorm D p := by
    have hm : AEStronglyMeasurable (fun x => D x j) volume :=
      (show Continuous (fun y : Space n => y j) by fun_prop).comp_aestronglyMeasurable hD.aestronglyMeasurable
    have hle : eLpNorm (fun x => D x j) p ≤ eLpNorm D p :=
      eLpNorm_mono hm (fun x => PiLp.norm_apply_le (D x) j)
    exact (hR j _ (hD.of_le hm (ae_of_all _ fun x => PiLp.norm_apply_le (D x) j))).trans (mul_le_mul_right hle B)
  unfold combined
  refine (eLpNorm_sum_le hp).trans ((Finset.sum_le_sum fun j _ => bound j).trans_eq ?_)
  simp [nsmul_eq_mul, mul_assoc]

-- claim: C9-t1-8@1
/-- Theorem 1.8, subcritical transfer from Riesz reconstruction.
Derive the vector-gradient estimate from the coordinate transform bounds
and the scalar potential estimate at the critical Sobolev exponent.
The two analytic operator estimates and the potential representation
are inputs. The exponent q is supplied by that potential estimate. -/
theorem sobolevTransfer (hp : 1 ≤ p) (hD : MemLp D p) {B A q : ℝ≥0∞} {s C : ℝ}
    (hR : ∀ j g, MemLp g p → eLpNorm (R j g) p ≤ B * eLpNorm g p)
    (hg : MemLp (combined R D) p)
    (hP : ∀ g, MemLp g p → eLpNorm (scaledPotential s C g : Space n → ℝ) q ≤ A * eLpNorm g p)
    {u : Space n → ℝ} (hu : u =ᵐ[volume] scaledPotential s C (combined R D)) :
    eLpNorm u q ≤ A * (n : ℝ≥0∞) * B * eLpNorm D p := by
  rw [eLpNorm_congr_ae hu, mul_assoc A, mul_assoc A]
  exact (hP _ hg).trans (mul_le_mul_right (combinedEstimate hp hD hR) A)
#print axioms sobolevTransfer

-- claim: C9-t1-9@1
/-- Theorem 1.9 in weighted Lᵖ norm form. Transfer a scalar weighted
Riesz-potential bound through the fractional reconstruction formula and
the component transform bounds. The scalar estimate and the extension
of the representation by density are not proved here. -/
theorem hardyTransfer (hp : 1 ≤ p) (hD : MemLp D p) {B A : ℝ≥0∞} {s C : ℝ}
    (hR : ∀ j g, MemLp g p → eLpNorm (R j g) p ≤ B * eLpNorm g p)
    (hg : MemLp (combined R D) p)
    (hP : ∀ g : Space n → ℝ, MemLp g p →
      eLpNorm (fun x => ‖x‖ ^ (-s) * scaledPotential s C g x) p ≤ A * eLpNorm g p)
    {u : Space n → ℝ} (hu : u =ᵐ[volume] scaledPotential s C (combined R D)) :
    eLpNorm (fun x => ‖x‖ ^ (-s) * u x) p ≤ A * (n : ℝ≥0∞) * B * eLpNorm D p := by
  have hw : (fun x => ‖x‖ ^ (-s) * u x) =ᵐ[volume]
      fun x => ‖x‖ ^ (-s) * scaledPotential s C (combined R D) x := by
    filter_upwards [hu] with x hx
    rw [hx]
  rw [eLpNorm_congr_ae hw, mul_assoc A, mul_assoc A]
  exact (hP _ hg).trans (mul_le_mul_right (combinedEstimate hp hD hR) A)
#print axioms hardyTransfer

-- claim: C9-t3-3@2
/-- Theorem 3.3, subcritical case with a global Lʳ Sobolev bound.
Restrict to a region and derive the local
Lᑫ estimate for 1 ≤ q ≤ r by Hölder, including its volume factor.
The global estimate and the choice of r remain inputs. -/
theorem localTransfer {u : Space n → ℝ} {q r A : ℝ≥0∞} (hqr : q ≤ r)
    {Ω : Set (Space n)} (hm : AEStronglyMeasurable u volume)
    (h : eLpNorm u r ≤ A * eLpNorm D p) :
    eLpNorm u q (volume.restrict Ω) ≤
      A * eLpNorm D p * volume Ω ^ (1 / q.toReal - 1 / r.toReal) := by
  have he := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hqr (hm.restrict (s := Ω))
  rw [Measure.restrict_apply_univ] at he
  exact he.trans (mul_le_mul_left ((eLpNorm_mono_measure u Measure.restrict_le_self).trans h) _)
#print axioms localTransfer

-- claim: C9-t1-11@1
/-- Theorem 1.11, control of a potential difference from the translated
kernel Lᵖ' bound. Hölder gives the Morrey exponent without requiring either
untranslated kernel to belong to Lᵖ'. Reconstruction of u, the estimate
of the translated kernel and the gradient bound on g are still required. -/
theorem potentialOscillation {s C M r r' : ℝ} (hr : r.HolderConjugate r')
    {g : Space n → ℝ} (hg : MemLp g (ENNReal.ofReal r))
    {x y : Space n}
    (hx : Integrable (fun z => C * ‖x - z‖ ^ (s - n) * g z))
    (hy : Integrable (fun z => C * ‖y - z‖ ^ (s - n) * g z))
    (hk : MemLp (fun z => C * ‖x - z‖ ^ (s - n) - C * ‖y - z‖ ^ (s - n))
      (ENNReal.ofReal r'))
    (hM : (∫ z, ‖C * ‖x - z‖ ^ (s - n) - C * ‖y - z‖ ^ (s - n)‖ ^ r') ^ (1/r') ≤
      M * ‖x - y‖ ^ (s - n/r)) :
    ‖scaledPotential s C g x - scaledPotential s C g y‖ ≤
      (∫ z, ‖g z‖ ^ r) ^ (1/r) * (M * ‖x - y‖ ^ (s - n/r)) := by
  rw [scaledPotential, scaledPotential, ← integral_sub hx hy]
  refine (norm_integral_le_integral_norm _).trans ?_
  simp only [← sub_mul, norm_mul]
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg hr
    (ae_of_all _ fun z => norm_nonneg _) (ae_of_all _ fun z => norm_nonneg _) hg.norm hk.norm
  refine le_trans (le_of_eq ?_) (h.trans (mul_le_mul_of_nonneg_left hM (by positivity)))
  exact integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)
#print axioms potentialOscillation

/-- Integrand of the critical estimate at scale M. -/
def critical (r M : ℝ) (u : Space n → ℝ) (x : Space n) : ℝ :=
  Real.exp ((|u x| / M) ^ r)

-- claim: C9-t1-10@2
/-- Theorem 1.10, exponential transfer for a nonzero reconstructed source.
Using the component transform estimates, enlarge the denominator from the
source norm to the gradient norm and transfer the mean bound. The critical
potential estimate, the representation and the zero-source case remain
separate. -/
theorem criticalTransfer (hp : 1 ≤ p) (hD : MemLp D p)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) {s C A T r : ℝ} (hA : 0 < A) (hr : 0 < r)
    (hR : ∀ j g, MemLp g p → eLpNorm (R j g) p ≤ B * eLpNorm g p)
    (hg : 0 < (eLpNorm (combined R D) p).toReal)
    {Ω : Set (Space n)} {u : Space n → ℝ}
    (hu : u =ᵐ[volume] scaledPotential s C (combined R D)) (hm : AEStronglyMeasurable u volume)
    (hi : IntegrableOn (critical r (A * (eLpNorm (combined R D) p).toReal)
      (scaledPotential s C (combined R D))) Ω)
    (ht : (∫ x in Ω, critical r (A * (eLpNorm (combined R D) p).toReal)
        (scaledPotential s C (combined R D)) x) ≤ T * volume.real Ω) :
    (∫ x in Ω, critical r (A * (n * B.toReal * (eLpNorm D p).toReal)) u x) ≤
      T * volume.real Ω := by
  have h : (eLpNorm (combined R D) p).toReal ≤ n * B.toReal * (eLpNorm D p).toReal := by
    simpa [ENNReal.toReal_mul] using ENNReal.toReal_mono
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) hB) hD.eLpNorm_ne_top)
      (combinedEstimate hp hD hR)
  let F := critical r (A * (n * B.toReal * (eLpNorm D p).toReal)) u
  let G := critical r (A * (eLpNorm (combined R D) p).toReal) (scaledPotential s C (combined R D))
  have hle : ∀ᵐ x ∂volume.restrict Ω, F x ≤ G x := by
    filter_upwards [ae_restrict_of_ae hu] with x hx
    unfold F G critical
    rw [hx]
    exact Real.exp_le_exp.mpr (Real.rpow_le_rpow (by positivity)
      (div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hA hg)
        (mul_le_mul_of_nonneg_left h hA.le)) hr.le)
  have hmF : AEStronglyMeasurable F (volume.restrict Ω) := by
    apply AEStronglyMeasurable.restrict
    unfold F critical
    have := hm.aemeasurable
    apply AEMeasurable.aestronglyMeasurable
    fun_prop
  have hiF : Integrable F (volume.restrict Ω) := by
    apply Integrable.mono' hi hmF
    filter_upwards [hle] with x hx
    rw [Real.norm_of_nonneg (show 0 ≤ F x by exact (Real.exp_pos _).le)]
    exact hx
  exact (integral_mono_ae hiF hi hle).trans ht

#print axioms criticalTransfer

end NonLocalLib.Application.C9
