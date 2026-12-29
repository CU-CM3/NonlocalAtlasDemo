module
public import NonLocalLib.Application.P19PhaseGriffith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Uniform finite energy and actual SBV structure at every time
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.Phase
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open Module NonLocalLib.Kernel.Slicing NonLocalLib.Kernel.SliceLimit
open NonLocalLib.Kernel.PhaseField NonLocalLib.Kernel.FractureScale
variable {U : Set (Body 2)} {u : SliceField U ℝ} {ε η μ γ T B C M : ℝ}
open NonLocalLib.Kernel.Trajectory
variable {X V : ℕ → ℝ → SliceField U ℝ} {Y L dL : ℝ → SliceField U ℝ}
    {δ l : ℕ → ℝ} {s : ∀ n t, State U (X n t)} {σ : ℕ → ℕ}

open NonLocalLib.Application.P18.ScalarSections

theorem phase_structure (hU : IsOpen U) (hμ : 0 < μ) (hγ : 0 < γ)
    (hp : ∀ n, 0 < δ n) (ht : Tendsto δ atTop (𝓝 0)) (hb : Bornology.IsBounded U) (hT : 0 ≤ T)
    (hr : ∀ n, 0 ≤ l n)
    (hL : ContinuousOn L (Icc 0 T)) (hd : ContinuousOn dL (Icc 0 T))
    (he : ∀ n, Balance (X n) (V n) (s n) L dL T (δ n) (l n) μ γ)
    (hi : ∀ n, (s n 0).energy (δ n) (l n) μ γ ≤ B)
    (hk : ∀ n, ‖V n 0‖^2/2 ≤ C) (hM : 0 ≤ M)
    (hx : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ y ∂volume.restrict U, ‖X n t y‖ ≤ M)
    (hσ : StrictMono σ) (hy : TendstoUniformlyOn (X ∘ σ) Y atTop (Icc 0 T)) :
    ∃ D : ℝ, ∀ t ∈ Icc 0 T, griffithSlice U (Y t) μ γ D := by
  obtain ⟨R,hR,h⟩ := uniform_control hb hT hr hL hd he hi hk hM hx
  let A := coefficient μ γ * R * omega 2
  have hA : 0 ≤ A := by
    have ho := omega_pos 2
    unfold A coefficient
    positivity
  have ha (n : ℕ) (t : ℝ) (ht' : t ∈ Icc 0 T) :
      total 1 (stored U unitWeight capped (δ n)) (X n) (V n) t ≤ A + R := by
    have hh := h n t ht'
    have h₁ := (le_add_of_nonneg_right (by positivity)).trans hh
    have h₂ := (le_add_of_nonneg_left ((s n t).energy_nonneg (hp n) (hr n) hμ hγ)).trans hh
    have h₃ := (s n t).probe hU hb (hp n) (hr n) hμ hγ h₁
    rw [NonLocalLib.Kernel.Trajectory.total,show 1/2 * ‖V n t‖^2 = ‖V n t‖^2/2 by ring]
    exact add_le_add (ENNReal.toReal_le_of_le_ofReal hA h₃) h₂
  have hq := (NonLocalLib.Application.P19.BoundedDeformation.axes 2).norm_eq_one 0
  have hbound : ∀ t ∈ Icc 0 T, ∃ M, 0 ≤ M ∧
      ∀ n, ∀ᵐ y ∂volume.restrict U, ‖X n t y‖ ≤ M :=
    fun t ht' => ⟨M,hM,fun n => hx n t ht'⟩
  have hc := limiting_costs hq zero_le_one (J := unitWeight) measurable_const
    (fun _ _ => le_rfl) capped_concave capped_continuous.continuousOn
    one_pos capped_law.linear capped_law.tail hU hb hp ht one_pos ha
    (fun n t _ => stored_exact hb capped_law unit_bracket (hp n) (X n t))
    hbound hσ hy
  refine ⟨transfer μ γ * (Real.pi / 2 * (A+R)) + 1,?_⟩
  intro t ht'
  obtain ⟨N,hN,hn⟩ := fixed_time_bounds hbound hy t ht'
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hu : IntegrableOn (⇑(Y t)) U := (Lp.memLp _).integrable (by norm_num)
  obtain ⟨r,hf,hg⟩ := planar_budget hq measurable_const unit_bracket positive_moment
    one_pos one_pos hU hb hu hN hn ENNReal.ofReal_lt_top (hc t ht').1 (hc t ht').2
  exact transfer_slice hμ (physical_bound r hf hb one_pos one_pos positive_moment
    (add_nonneg hA hR.le) hg)

#print axioms phase_structure

end NonLocalLib.Application.P19.Phase
