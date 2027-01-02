module

public import NonLocalLib.Application.N11RatioMass
public import NonLocalLib.Application.N11TrialEnergy
public import NonLocalLib.Application.N11OrderAlgebra
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# N11 — the reverse estimate on globally quasi-uniform meshes

The lower constant is positive before choosing a mesh or the center of
an interior ball. Coarse meshes are covered by packing alone. Fine
meshes use the interpolated test with a plateau.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.N11.Critical.Triangulation

open MeasureTheory Real Filter Topology Metric Set Finset
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {d : ℕ} {s t C R Q V : ℝ}

def testGain (d : ℕ) (t C R Q : ℝ) :=
  volumeFactor d C ^ (1-t/d) * (R^(d:ℝ)*ballSize d) /
    (supportFactor d C * Q^d * meshCost d t * testCost d t C R)

def lowerGain (d : ℕ) (t C R Q V : ℝ) :=
  min (testGain d t C R Q) ((R/Q)^t) /
    ((((d+1:ℕ):ℝ)*V/volumeFactor d C)^(t/d))

theorem factors_pos (d : ℕ) (hc : 0 < C) :
    0 < volumeFactor d C ∧ 0 < supportFactor d C :=
  ⟨mul_pos (by positivity) (ball_pos d),mul_pos (by positivity) (ball_pos d)⟩

theorem testGain_pos (d : ℕ) (t : ℝ) (hc : 0 < C) (hr : 0 < R) (hq : 0 < Q) :
    0 < testGain d t C R Q := by
  obtain ⟨hb,ha⟩ := factors_pos d hc
  have h₁ := ball_pos d
  have h₂ := meshCost_pos d t
  have h₃ := testCost_pos d t C R
  unfold testGain
  positivity

theorem lowerGain_pos (d : ℕ) (t : ℝ) (hc : 0 < C) (hr : 0 < R) (hq : 0 < Q)
    (hv : 0 < V) : 0 < lowerGain d t C R Q V := by
  have hb := (factors_pos d hc).1
  have h₁ := testGain_pos d t hc hr hq
  unfold lowerGain
  positivity

variable [NeZero d] {ι : Type*} [Fintype ι] [Nonempty ι] {hmin h c : ℝ} {φ : ι → Space d → ℝ}
    (m : Triangulation φ (2*s) C hmin h)

theorem lower_ratios (hp : 0 < s) (hs : 2*s < d) (hl : s < 1) (hc : 0 < c)
    (hr : 0 < R) (hq : 0 < Q) (hv : 0 < V)
    (hQ : h ≤ Q*hmin) (hV : volume.real m.body ≤ V)
    (hu : h ≤ R → ∃ z, Reproduces φ z R) :
    let F := lowerGain d (2*s) C R Q V * (Fintype.card ι:ℝ)^(2*s/d)
    F ≤ spectralRatio (stiffness (2*s) c φ) ∧
    F ≤ spectralRatio (symmetricStiffness (2*s) c φ) := by
  have ht : 0 < 2*s := by positivity
  have h2 : 2*s < 2 := by linarith
  have hm := m.first
  have hh := hm.trans_le ((m.bounds (m.select (Classical.arbitrary ι))).1.trans
    (m.bounds _).2)
  obtain ⟨hb,ha⟩ := factors_pos d m.C_pos
  have hn : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have he := count_power ht hs hn hm hb
    (m.mesh_count.trans (mul_le_mul_of_nonneg_left hV (by positivity)))
  have hg := testGain_pos d (2*s) m.C_pos hr hq
  obtain ⟨ha₁,ha₂⟩ := m.p1_endpoints hp hs hl hc
  let P := min (testGain d (2*s) C R Q) ((R/Q)^(2*s))
  have hP : 0 < P := by unfold P; positivity
  have aux (K : ℝ) (hk : P ≤ K * hmin^(2*s)) :=
    count_test hm (by positivity) hP he hk
  constructor <;> apply aux
  · by_cases hx : h ≤ R
    · obtain ⟨z,hz⟩ := hu hx
      exact (min_le_left ..).trans (diameter_test hm hh hQ ha
        (by positivity) (meshCost_pos ..) (testCost_pos ..) (zero_le_one.trans ha₁.one_le)
        (sq_nonneg _) (m.sample_mass hr hx hz)
        (m.tested_ratios hp hs hl hc (m.sample z R)).1 (m.trial_energy ht h2 hr hx hz))
    have hf := (div_le_iff₀ hq).mpr ((le_of_not_ge hx).trans (hQ.trans_eq (mul_comm ..)))
    exact (min_le_right ..).trans ((rpow_le_rpow (by positivity) hf ht.le).trans
      (le_mul_of_one_le_left (by positivity) ha₁.one_le))
  by_cases hx : h ≤ R
  · obtain ⟨z,hz⟩ := hu hx
    exact (min_le_left ..).trans (diameter_test hm hh hQ ha
      (by positivity) (meshCost_pos ..) (testCost_pos ..) (zero_le_one.trans ha₂.one_le)
      (sq_nonneg _) (m.sample_mass hr hx hz)
      (m.tested_ratios hp hs hl hc (m.sample z R)).2 (m.trial_energy ht h2 hr hx hz))
  have hf := (div_le_iff₀ hq).mpr ((le_of_not_ge hx).trans (hQ.trans_eq (mul_comm ..)))
  exact (min_le_right ..).trans ((rpow_le_rpow (by positivity) hf ht.le).trans
    (le_mul_of_one_le_left (by positivity) ha₂.one_le))

#print axioms lowerGain_pos
#print axioms lower_ratios

end NonLocalLib.Application.N11.Critical.Triangulation
