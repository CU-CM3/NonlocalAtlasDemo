module

public import NonLocalLib.Kernel.ProfileProjection
public import NonLocalLib.Kernel.SquareLoad
public import NonLocalLib.Kernel.ProfileJump
public import NonLocalLib.Kernel.SequenceSpan
public import NonLocalLib.Kernel.ProfileCompact
public import NonLocalLib.Kernel.ProfileRayleigh
public import NonLocalLib.Kernel.ProfileSimple
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The ground level for a killed symmetric jump operator
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.ProfileFlow

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Kernel.Semigroup Jump.Square Real

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {k : Jump.Rate X} {d : X → ℝ} {A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

variable {v w : Lp ℝ 2 μ} {b : ℝ}
open RayleighFlow

variable {r : ℝ}

def Ground (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (r : ℝ) :=
  0 ≤ r ∧ (r = 0 → ∀ x, A x = 0) ∧
    ∃ w, w ≠ 0 ∧ 0 ≤ w ∧ A w = r • w ∧
      (Improves A → 0 < r ∧ Positive w ∧
        ∀ x, A x = r • x → x = (⟪x,w⟫/‖w‖^2) • w)

omit [IsFiniteMeasure μ] in
theorem top_bound (A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    Upper (shift A 1) (1-bottom A (fun _ => True)) := by
  intro y
  change ⟪y,A y + (1:ℝ) • y⟫ ≤ _
  rw [one_smul,inner_add_right,real_inner_self_eq_norm_sq]
  linarith [test A (fun _ => True) (x:=y) trivial]

theorem Acts.principal (h : Acts k (fun _ => 1) A) (hs : ∀ x y, k.k x y = k.k y x)
    (hk : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0 ≤ k.k x y) (hv : 0 ≤ v) (hv' : v ≠ 0) :
    Ground (shift A 1) (1-bottom A (fun _ => True)) := by
  let K := shift A 1
  let r := 1-bottom A (fun _ => True)
  have ht : Upper K r := top_bound A
  have hm : Monotone K := h.gain.monotone hk
  have ha : Symmetric K := shifted_symm (h.symm hs) 1
  have hr := ht.nonneg hm hv hv'
  have hz (he : r = 0) (x) : K x = 0 := Upper.vanish (he ▸ ht) ha hm x
  have hw : ∃ w, w ≠ 0 ∧ 0 ≤ w ∧ K w = r • w := by
    rcases hr.eq_or_lt with hn|hp
    · exact ⟨v,hv',hv,by rw [hz hn.symm,← hn,zero_smul]⟩
    obtain ⟨u,hu,hlim⟩ := near_bottom A ⟨v,hv'⟩
    obtain ⟨y,hy,he⟩ := h.gain.attain ha ht hp hu hlim
    refine ⟨|y|,?_,abs_nonneg _,ht.modulus ha hm he⟩
    intro heq
    exact (norm_ne_zero_iff.mpr hy) ((norm_modulus y).symm.trans (by rw [heq,norm_zero]))
  obtain ⟨w,hw,hn,he⟩ := hw
  refine ⟨hr,hz,w,hw,hn,he,fun hi => ?_⟩
  obtain ⟨hp,h₁⟩ := hi.eigen_pos hn hw he
  exact ⟨hp,h₁,fun _ => ht.simple ha hm hi he h₁ hw⟩

omit [IsFiniteMeasure μ] in
theorem Ground.below_one (h : Ground A r) (hs : Symmetric A)
    (hv : Positive v) (hA : Positive (v - A v)) : r < 1 := by
  obtain ⟨_,_,w,hw,hn,he,_⟩ := h
  have h₁ := hA.pair hn hw
  rw [inner_sub_left,hs,he,real_inner_smul_right] at h₁
  exact lt_of_mul_lt_mul_right (by linarith : r * ⟪v,w⟫ < 1 * ⟪v,w⟫) (hv.pair hn hw).le

end NonLocalLib.Kernel.ProfileFlow
