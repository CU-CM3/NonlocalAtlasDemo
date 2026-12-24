module

public import NonLocalLib.Application.S15JumpProbe
public import NonLocalLib.Application.S15JumpUnique
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp

/-!
# S15 · Two-sided Gibbs bounds

Du, Tao, Tian and Yang, IMA J. Numer. Anal. 39 (2019), §4.4, Figure 2, p. 622.
https://doi.org/10.1093/imanum/dry011

For the cutoff at frequency 2N−1 the positive and negative probes lie
at distance π/(2N) from the jump. Their direct spectral values eventually
surpass the corresponding one-sided limits by a fixed amount, in opposite
directions. In the split scheme the maximum error tends to zero.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S15.FourierJump
open MeasureTheory Set Real Filter Topology

variable {N : ℕ} {δ C r t : ℝ}

lemma correction_zero (δ C : ℝ) : correction δ C 0 = 0 := by
  simp [correction,regularMode,wave]

lemma solution_right (hδ : 0 < δ) (hC : 0 < C) :
    Tendsto (solution δ C) (𝓝[>] 0) (𝓝 (1/C)) := by
  have hc := (continuous_correction hδ hC).continuousWithinAt
    (x := 0) (s := Ioi 0)
  have ht := hc.tendsto.const_add (1/C)
  rw [correction_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsGT pi_pos] with t ht'
  simp only [solution,forcing_right ht']

lemma solution_left (hδ : 0 < δ) (hC : 0 < C) :
    Tendsto (solution δ C) (𝓝[<] 0) (𝓝 (-(1/C))) := by
  have hc := (continuous_correction hδ hC).continuousWithinAt
    (x := 0) (s := Iio 0)
  have ht := hc.tendsto.const_add (-(1/C))
  rw [correction_zero, add_zero] at ht
  apply ht.congr'
  filter_upwards [Ioo_mem_nhdsLT (neg_neg_of_pos pi_pos)] with t ht'
  simp only [solution,forcing_left ht',neg_div]

lemma probe_remainder (hδ : 0 < δ) (hC : 0 < C) :
    Tendsto (fun N => regularSum δ C N (probe N)) atTop (𝓝 0) := by
  have hc := ((continuous_correction hδ hC).tendsto 0).comp probe_limit
  rw [correction_zero] at hc
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hr := half_pos hε
  filter_upwards [Metric.tendsto_nhds.mp hc _ hr,
    Metric.tendstoUniformly_iff.mp (regular_uniform hδ hC) _ hr] with N hh hs
  have hu := hs (probe N)
  rw [dist_comm] at hu
  exact (dist_triangle _ (correction δ C (probe N)) _).trans_lt (by
    simpa [Function.comp_def] using add_lt_add hu hh)

/-- Both signs exhibit an overshoot, relative both to the limit at
the jump and to the exact solution at the probe point. -/
theorem gibbs (hδ : 0 < δ) (hC : 0 < C) :
    ∀ᶠ N in atTop,
      1/C + 1/(90*C) < direct δ C N (probe N) ∧
      direct δ C N (-probe N) < -(1/C) - 1/(90*C) ∧
      solution δ C (probe N) + 1/(90*C) < direct δ C N (probe N) ∧
      direct δ C N (-probe N) < solution δ C (-probe N) - 1/(90*C) := by
  have he : 0 < 1/(90*C) := by positivity
  filter_upwards [eventually_gt_atTop 0,
    (probe_remainder hδ hC).eventually (lt_mem_nhds (neg_neg_of_pos he)),
    Metric.tendstoUniformly_iff.mp (regular_uniform hδ hC) _ he] with N hN hr hs
  have hb := div_le_div_of_nonneg_right (source_overshoot hN) hC.le
  have h₁ : 1/C + 1/(90*C) < direct δ C N (probe N) := by
    rw [direct_split hδ hC]
    change -(1/(90*C)) < regularSum δ C N (probe N) at hr
    have h₀ : (46/45)/C = 1/C + 2*(1/(90*C)) := by ring
    linarith
  have h₂ : solution δ C (probe N) + 1/(90*C) < direct δ C N (probe N) := by
    rw [direct_split hδ hC,solution,forcing_right (probe_mem hN)]
    have h := hs (probe N)
    rw [Real.dist_eq,abs_lt] at h
    have h₀ : (46/45)/C = 1/C + 2*(1/(90*C)) := by ring
    linarith [h.2]
  rw [direct_odd,solution_odd hδ hC]
  exact ⟨h₁,by linarith,h₂,by linarith⟩

theorem direct_not_uniform (hδ : 0 < δ) (hC : 0 < C) :
    ¬ TendstoUniformly (direct δ C) (solution δ C) atTop := by
  intro h
  have hh := Metric.tendstoUniformly_iff.mp h (1/(90*C)) (by positivity)
  obtain ⟨N,hN,hg⟩ := (hh.and (gibbs hδ hC)).exists
  have hn := hN (probe N)
  rw [Real.dist_eq,abs_lt] at hn
  linarith [hg.2.2.1,hn.1]

#print axioms solution_right
#print axioms solution_left
#print axioms gibbs
#print axioms direct_not_uniform

end NonLocalLib.Application.S15.FourierJump
