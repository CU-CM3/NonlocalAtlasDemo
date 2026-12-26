module

public import NonLocalLib.Application.F5SlabRemnant
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# F5, a level with an arbitrarily sharp deletion estimate
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.F5.ClassicalArea
open MeasureTheory Set Filter Topology Metric Module
open scoped RealInnerProductSpace ContDiff Classical

variable {n : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))


variable {E F Ω : Set (Space n)} {x y z e v h p : Space n}
  {U V W : Space n → Space n} {f g q : Space n → ℝ}
  {A B C D L P M R r s t a c d ε δ η : ℝ}
  {b : OrthonormalBasis (Fin n) ℝ (Space n)}

theorem moving_cut (hf : Continuous f) (hh : ∀ z, f z ∈ Icc (0:ℝ) 1)
    (hg : Integrable g) (hq : Integrable q) (hn : ∀ z, 0 ≤ q z)
    (h : (∫ z in E, q z) < ∫ z in E, f z * g z) :
    ∃ a > (0:ℝ), ∃ η > (0:ℝ), ∃ t ∈ Ico (0:ℝ) 1, ∀ s ∈ Ioc t 1,
    (1+2*a)*(belowMass f q E s - belowMass f q E t) ≤
      remnant f g E t - remnant f g E s - η*(s-t) := by
  let F (a : ℝ) := (1+2*a)*(∫ z in E, q z) + a
  have hc : Continuous F := by unfold F; fun_prop
  have hh' : F 0 < ∫ z in E, f z * g z := by simpa [F] using h
  obtain ⟨a,ha,hb⟩ := ((show ∀ᶠ a in 𝓝[>] (0:ℝ), 0 < a from self_mem_nhdsWithin).and
    ((hc.tendsto 0).eventually (gt_mem_nhds hh') |>.filter_mono nhdsWithin_le_nhds)).exists
  change (1+2*a)*(∫ z in E, q z) + a < (∫ z in E, f z * g z) at hb
  have h₁ : remnant f g E 0 = ∫ z in E, f z * g z := by
    apply integral_congr_ae
    exact ae_of_all _ (fun z => by simp [max_eq_left (hh z).1])
  have h₂ : remnant f g E 1 = 0 := by
    unfold remnant
    simp [fun z => max_eq_right (sub_nonpos.mpr (hh z).2)]
  have h₃ : 0 ≤ belowMass f q E 0 :=
    integral_nonneg (fun _ => indicator_nonneg (fun z _ => hn z) _)
  have h₄ : belowMass f q E 1 = ∫ z in E, q z :=
    integral_congr_ae (ae_of_all _ fun z => indicator_of_mem (show z ∈ {y | f y ≤ 1} from (hh z).2) _)
  have hm : Monotone (fun t => (1+2*a)*belowMass f q E t) :=
    fun _ _ h' => mul_le_mul_of_nonneg_left (below_mono hf hq hn E h') (by positivity)
  obtain ⟨t,ht,hu⟩ := right_drop (show Continuous (fun s => remnant f g E s + a*s) from
    (remnant_cont hf hh hg E).add (continuous_const.mul continuous_id)) hm (by
      rw [h₁,h₂,h₄]
      linarith [mul_nonneg (show 0 ≤ 1+2*a by positivity) h₃])
  exact ⟨a,ha,a,ha,t,ht,fun s hs => by
    have h' := hu s hs
    linarith⟩

#print axioms moving_cut

end NonLocalLib.Application.F5.ClassicalArea
