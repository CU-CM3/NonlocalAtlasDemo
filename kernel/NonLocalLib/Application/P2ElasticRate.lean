module

public import NonLocalLib.Application.P2ElasticPath
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# P2 · Power from the equation of motion, with local L¹ control

Kinetic and stored energy rates both come from the path. The pairing
in (66) uses the same velocity and force representatives as the two
terms in the equation of motion.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.P2.Energy

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.EdgeKernel NonLocalLib.Kernel.Interaction Function

open NonLocalLib.Application.P2.Body NonLocalLib.Kernel.PairEnergy

variable {μ : Measure Vec3} [IsFiniteMeasure μ]

namespace Path

variable {p : Path μ} {t : ℝ}

def majorant (μ : Measure Vec3) [IsFiniteMeasure μ] (G : Vec3 → ℝ) (M : ℝ) (x : Vec3) :=
  G x ^ 2 + G x * (M + ‖constantField μ‖ * G x)

theorem majorant_int {G : Vec3 → ℝ} (hG : MemLp G 2 μ) (M : ℝ) :
    Integrable (majorant μ G M) μ :=
  hG.integrable_sq.add (hG.integrable_mul
    ((memLp_const M).add (hG.const_mul ‖constantField μ‖)))

theorem pointwise_estimate {x : Vec3} {G : Vec3 → ℝ} {M : ℝ}
    (hv : ‖p.v t x‖ ≤ G x) (ha : ‖p.ρ x • p.a t x‖ ≤ G x)
    (hf : ‖p.T t x‖ ≤ G x) (hM : ‖p.V t‖ ≤ M) :
    ‖p.workRate t x‖ ≤ majorant μ G M x := by
  have h₀ := (norm_nonneg _).trans hv
  have hb : ‖bond (p.V t) (p.v t x)‖ ≤ M + ‖constantField μ‖ * G x :=
    (norm_sub_le _ _).trans (add_le_add hM (((constantField μ).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hv (norm_nonneg _))))
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [sq]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul hv ha (norm_nonneg _) h₀)
  · exact (norm_inner_le_norm _ _).trans (mul_le_mul hf hb (norm_nonneg _) h₀)

variable (h : p.Regular)
include h

theorem work_bound {I : Set ℝ} (hI : I ⊆ Ioi 0) {G : Vec3 → ℝ} (hG : MemLp G 2 μ)
    (he : p.Envelope I G) :
    ∀ᵐ x ∂μ, ∀ s ∈ I, ‖p.workRate s x‖ ≤ majorant μ G ‖hG.toLp G‖ x := by
  have hM (s) (hs : s ∈ I) : ‖p.V s‖ ≤ ‖hG.toLp G‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [h.velocity s (le_of_lt (hI hs)),he,hG.coeFn_toLp] with x hv hx hg
    rw [hv,hg,Real.norm_eq_abs]
    exact (hx s hs).1.trans (le_abs_self _)
  filter_upwards [he] with x hx
  intro s hs
  obtain ⟨hv,ha,hf⟩ := hx s hs
  exact pointwise_estimate hv ha hf (hM s hs)

theorem work_eq (ht : 0 < t) :
    Integrable (p.workRate t) μ ∧ (∫ x, p.workRate t x ∂μ) = p.external t := by
  have hv := square h ht.le
  have hf := h.forces t ht
  have hl := integrable_inner (hv.comp_fst μ) hf
  have hr := integrable_inner (hv.comp_snd μ) hf
  have hk := integrable_inner hv (h.inertia t ht)
  have hb := integrable_inner hv (h.loads t ht)
  have hp := P2Work.internalPower (h.equation t ht) (symmetry _) (supported _ _)
    (diff_integrable (hf.integrable (by norm_num))) hl hr hk hb
  obtain ⟨hi,he⟩ := potential_pair _ _ (h.velocity t ht.le) (h.realize t ht) hl hr
  refine ⟨hk.add hi,?_⟩
  unfold workRate power external
  rw [integral_add hk hi,he]
  linarith only [hp]

theorem total_deriv (ht : 0 < t) : HasDerivAt p.total (p.external t) t := by
  obtain ⟨I,hn,hp,_,G,hG,he⟩ := h.local_bound t ht
  obtain ⟨hi,hv⟩ := work_eq h ht
  rw [← hv]
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := p.density)
    (F' := p.workRate) hn ?_ (energy_int h ht.le) hi.aestronglyMeasurable
    (work_bound h hp hG he) (majorant_int hG _) ?_).2
  · filter_upwards [hn] with s hs
    exact (energy_int h (le_of_lt (hp hs))).aestronglyMeasurable
  · filter_upwards [h.paths] with x hx
    intro s hs
    obtain ⟨hu,hv',hw⟩ := hx s (hp hs)
    exact power_density (strong_position h (hp hs)) hu hv' hw

end Path

end NonLocalLib.Application.P2.Energy
