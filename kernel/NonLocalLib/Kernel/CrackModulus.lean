module

public import NonLocalLib.Kernel.CrackMass
public import NonLocalLib.Kernel.CrackAverage
public import NonLocalLib.Kernel.CrackChain
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # The squared L² modulus at scales above the horizon -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FractureScale
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U A : Set (Body d)} {w : Body d → ℝ}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


theorem shift_modulus [NeZero d] (U : Set (Body d)) (M : ℝ)
    (hp : 0 < radialMass d J) (hj : Measurable J)
    (hn : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ J t) (H : Potential f a b)
    (hR : 0 ≤ R) :
    ∃ r P : ℝ, 0 < r ∧ ∀ w : Body d → ℝ, Field U w M →
    ∀ ε : ℝ, 0 < ε → (transverse d).potential U 1 J f ε w ≤ ENNReal.ofReal R →
    ∀ s : ℝ, 0 < s → r*ε ≤ s →
      ∀ z : Body d, ‖z‖ ≤ s → shift univ w z ≤ P*s := by
  obtain ⟨c,hc,A,hs,hA,hpos⟩ := active_core hp hj hn
  obtain ⟨r,hr,ho⟩ := overlap_positive hA hpos
  obtain ⟨L,hg⟩ := gauge_exists (M := M) H
  let T := size U J c L R
  let B := 4*T/volume.real A
  have ht : 0 ≤ T := size_nonneg hR hc hg.1
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨r,2*M*(3*B/r),hr,?_⟩
  intro w hw ε he hu s h₀ h₁ z hz
  have hm : (∫ ξ in A, variation w (ε • ξ)) ≤ T * ε := by
    refine le_trans ?_ (average hw H hg hj hc he hR hu)
    have hε : Measurable (fun ξ : Body d => ε • ξ) := by fun_prop
    exact setIntegral_mono_set (hw.var_int active_finite hε)
      (.of_forall fun _ => variation_nonneg _ _) (.of_forall hs)
  have hl := long hw he hb hr (fun v hv => on_ball hw hA hpos hm (ho v hv)) h₀ h₁ hz
  rw [mul_assoc (2*M)]
  exact (hw.square_cost z).trans (mul_le_mul_of_nonneg_left hl (by have := hw.nonneg; positivity))

theorem scale_shift [NeZero d] {δ : ℕ → ℝ} {u : ℕ → Body d → ℝ}
    (hw : ∀ n, Field U (u n) M) (hp : 0 < radialMass d J) (hj : Measurable J)
    (hn : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ J t) (H : Potential f a b)
    (hR : 0 ≤ R) (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hu : ∀ n, (transverse d).potential U 1 J f (δ n) (u n) ≤ ENNReal.ofReal R) :
    ∃ P : ℝ, ∀ s > (0:ℝ), ∀ᶠ n in atTop, ∀ z : Body d, ‖z‖ ≤ s →
      shift univ (u n) z ≤ P*s := by
  obtain ⟨r,P,_,h⟩ := shift_modulus U M hp hj hn H hR
  refine ⟨P,fun s hs => ?_⟩
  have ht : Tendsto (fun n => r*δ n) atTop (𝓝 0) := by simpa using hdl.const_mul r
  filter_upwards [ht.eventually (gt_mem_nhds hs)] with n he
  exact h _ (hw n) _ (hd n) (hu n) _ hs (le_of_lt he)

#print axioms shift_modulus
#print axioms scale_shift
end NonLocalLib.Kernel.FractureScale
