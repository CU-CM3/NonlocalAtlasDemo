module

public import NonLocalLib.Application.C9RotationNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Even inequalities without any frequency regularity assumption
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C9.Rotation
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped FourierTransform RealInnerProductSpace ComplexConjugate SchwartzMap
open NonLocalLib.Kernel

variable {n : ℕ} {s a b c C t r : ℝ}
local notation "X" => Space n

open Dirichlet
open C10.Inversion hiding riesz
open scoped ContDiff

variable {u f v : Space n → ℝ} {z w : Space n → ℂ} {p q : ℝ≥0∞}

open C10.Average


theorem test_integrable {V : Field n} (he : (V : X → ℝ) =ᵐ[volume] f)
    (hd : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) :
    Integrable (trans n V : X → ℂ) := by
  have h : (trans n V : X → ℂ) =ᵐ[volume] 𝓕 (toC f) := integral_trans (hd.continuous.integrable_of_hasCompactSupport hc) V he
  have hm : HasCompactSupport (toC f) := hc.comp_left (g:=Complex.ofRealCLM) (map_zero _)
  have ht : ContDiff ℝ ∞ (toC f) := Complex.ofRealCLM.contDiff.comp hd
  exact (𝓕 (hm.toSchwartzMap ht)).integrable.congr h.symm

theorem moment_mono (hr : 0 < r) (hf : InP r f) (hu : InP r u)
    (he : eLpNorm f (ENNReal.ofReal r) volume ≤ eLpNorm u (ENNReal.ofReal r) volume) :
    moment r f ≤ moment r u := by
  rw [moment_size hr hf,moment_size hr hu]
  exact Real.rpow_le_rpow (size_nn r _) (ENNReal.toReal_mono hu.eLpNorm_ne_top he) hr.le

theorem even_strong (n : ℕ) {m : ℕ} (hm : 2 ≤ m) (he : Even m) :
    ∃ C : ℝ, 0 < C ∧ ∀ (d : Space n), d ≠ 0 → Strong (hilbert d) m C := by
  obtain ⟨C,hC,h⟩ := even_est (n:=n) hm he
  refine ⟨C,hC,?_⟩
  intro d hd U hu
  obtain ⟨χ⟩ := C10.Cutoffs.existsCutoffs n
  let V := fun k => (dense_mem (q:=2) χ (by norm_num) (Lp.memLp U) k).toLp _
  have hm' : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hm1 : 1 ≤ ENNReal.ofReal (m:ℝ) := by
    simp only [ENNReal.ofReal_natCast]
    exact_mod_cast (by omega : 1 ≤ m)
  have hv (k : ℕ) : InP m (V k) ∧ moment m (V k) ≤ moment m U := by
    have hz : (V k : Space n → ℝ) =ᵐ[volume] denseSeq χ U k := MemLp.coeFn_toLp _
    have ha : InP m (V k) := (dense_mem χ hm1 hu k).ae_eq hz.symm
    exact ⟨ha,moment_mono hm' ha hu ((eLpNorm_congr_ae hz).le.trans
      (dense_le χ hm1 ENNReal.ofReal_ne_top hu k))⟩
  have hg (k : ℕ) : InP m (hilbert d (V k)) ∧
      moment m (hilbert d (V k)) ≤ C * moment m U := by
    have hz : (V k : Space n → ℝ) =ᵐ[volume] denseSeq χ U k := MemLp.coeFn_toLp _
    have h1 := test_integrable hz (dense_smooth χ hm1 hu k) (dense_compact χ U k)
    have h2 := (hv k).1
    rw [InP,ENNReal.ofReal_natCast] at h2
    obtain ⟨hl,hq⟩ := h d hd (V k) h1 h2
    refine ⟨(mem_iff hm' (Lp.memLp _).aestronglyMeasurable).mpr ?_,?_⟩
    · simpa only [Real.rpow_natCast] using hl
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hv k).2 hC.le)
    simpa only [moment,Real.rpow_natCast] using hq
  exact moment_limit hm' ((hilbert d).continuous.continuousAt.tendsto.comp
    (dense_Lp χ (by norm_num) U)) (fun k => (hg k).1) (fun k => (hg k).2)

#print axioms even_strong

end NonLocalLib.Application.C9.Rotation
