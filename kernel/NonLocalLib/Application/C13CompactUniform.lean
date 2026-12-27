module

public import NonLocalLib.Application.C13CompactHeight
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform decay for a common Hölder modulus
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.C13.Compact
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open NonLocalLib.Kernel
open C9 C9.Scale C9.Dirichlet C9.Rotation C9.Embedding
open scoped ContDiff RealInnerProductSpace

variable {n : ℕ} {s t r p q a b c C ε δ B R : ℝ}
local notation "X" => Space n
variable {u v f k : Space n → ℝ} {Ω S : Set (Space n)} {F : ℕ → Space n → ℝ}

theorem uniform (hp : 0 < p) (ha : 0 < a) (hC : 0 ≤ C)
    (hi : ∀ i, InP p (F i)) (ht : Tendsto (fun i => size p (F i)) atTop (𝓝 0))
    (hb : ∀ i, ∃ v : X → ℝ, v =ᵐ[volume] F i ∧
      ∀ x y, ‖v x - v y‖ ≤ C * ‖x-y‖^a) : Vanishes ⊤ F := by
  let K := fun R i => C*R^a + (moment p (F i) / massBall n R)^p⁻¹
  have e (R : ℝ) (hR : 0 < R) (i : ℕ) : ∀ᵐ x ∂volume, ‖F i x‖ ≤ K R i := by
    obtain ⟨v,hv,b⟩ := hb i
    filter_upwards [hv] with x hx
    rw [← hx]
    exact height hp hR ha hC (hi i) hv b x
  have h (i) := memLp_top_of_bound (hi i).aestronglyMeasurable _ (e 1 one_pos i)
  have limit (R : ℝ) : Tendsto (K R) atTop (𝓝 (C*R^a)) := by
    have u := (Real.continuous_rpow_const hp.le).continuousAt.tendsto.comp ht
    simp only [Function.comp_def,Real.zero_rpow hp.ne'] at u
    have hu : Tendsto (fun i => moment p (F i)) atTop (𝓝 0) :=
      u.congr' (Eventually.of_forall fun i => (moment_size hp (hi i)).symm)
    have t := (Real.continuous_rpow_const (inv_nonneg.mpr hp.le)).continuousAt.tendsto.comp
      (hu.div_const (massBall n R))
    simpa only [Function.comp_def,zero_div,Real.zero_rpow (inv_ne_zero hp.ne'),add_zero,K] using
      t.const_add (C*R^a)
  have sup : Tendsto (fun i => (eLpNorm (F i) ⊤ volume).toReal) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun b bl => Eventually.of_forall fun i =>
      bl.trans_le ENNReal.toReal_nonneg,?_⟩
    intro ε hε
    have t : Tendsto (fun R : ℝ => C * R^a) (𝓝[>] 0) (𝓝 0) := by
      have t := ((Real.continuous_rpow_const ha.le).continuousAt (x:=0)).tendsto.const_mul C
      simpa only [Real.zero_rpow ha.ne',mul_zero] using t.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
    have pos : ∀ᶠ R : ℝ in 𝓝[>] 0, 0 < R := self_mem_nhdsWithin
    obtain ⟨R,hR,hε'⟩ := (pos.and (t.eventually (gt_mem_nhds hε))).exists
    filter_upwards [(limit R).eventually (gt_mem_nhds hε')] with i hx
    have hk : 0 ≤ K R i := by
      have := moment_nn p (F i)
      have hm := mass_pos n (show 0 < R from hR)
      unfold K
      positivity
    rw [eLpNorm_exponent_top (hi i).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound (e R hR i))).trans_lt
      (by rw [ENNReal.toReal_ofReal hk];exact hx)
  refine ⟨h,?_⟩
  have t := ENNReal.tendsto_ofReal sup
  rw [ENNReal.ofReal_zero] at t
  exact t.congr' (Eventually.of_forall fun i => ENNReal.ofReal_toReal (h i).eLpNorm_ne_top)

end NonLocalLib.Application.C13.Compact
