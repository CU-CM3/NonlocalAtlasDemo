module

public import NonLocalLib.Application.N3EnergyTranslated
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# N3 · A positive gap on the support of an excess test

Uniform continuity is used only for the known coefficients
in the equation for short bonds. The compared field is
still merely bounded and measurable.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N3.Mixed
open MeasureTheory Set Filter Topology Function NonLocalLib.Kernel.HalfRow
open scoped Classical NNReal

local notation "J" => Ioo (0 : ℝ) 1

open NonLocalLib.Kernel.BondScale NonLocalLib.Kernel.Isotropic
open NonLocalLib.Kernel
open Module

local notation "μ" => volume.restrict J
local notation "L" => Ico (0 : ℝ) 1

variable {x R h ε M B δ r : ℝ} {k v η G P : ℝ → ℝ}

theorem Window.uniform (w : Window x R) (cont : ContinuousOn G J)
    {t : ℝ} (ht : 0 < t) :
    ∃ d : ℝ, 0 < d ∧ ∀ h, |h| < d → |h| ≤ R →
      ∀ y, |y-x| ≤ R → |G (y+h)-G y| ≤ t := by
  let K := Icc (x-2*R) (x+2*R)
  have sub : K ⊆ J := by
    intro y hy
    apply w.interior
    rw [abs_le]
    constructor <;> linarith [hy.1,hy.2,w.radius]
  have c := isCompact_Icc.uniformContinuousOn_of_continuous (cont.mono sub)
  obtain ⟨d,hd,b⟩ := Metric.uniformContinuousOn_iff.mp c t ht
  refine ⟨d,hd,fun h hh hm y hy => ?_⟩
  obtain ⟨a₁,a₂⟩ := abs_le.mp hm
  obtain ⟨b₁,b₂⟩ := abs_le.mp hy
  have m : y ∈ K := ⟨by linarith [w.radius],by linarith [w.radius]⟩
  have n : y+h ∈ K := ⟨by linarith,by linarith⟩
  rw [← Real.dist_eq]
  exact (b _ n _ m (by simpa only [Real.dist_eq,add_sub_cancel_left] using hh)).le

theorem Setup.gap (a : Setup v x R ε B M) (law : NearLaw δ k v G P r) :
    ∃ d : ℝ, 0 < d ∧ d ≤ R ∧ ∀ h, |h| < d → ∀ y,
      probe v x ε B h y * reduced v G P (y+h) ≤
        probe v x ε B h y * reduced v G P y - ε/4 * probe v x ε B h y := by
  have he := a.tolerance
  have hm : 0 ≤ M := (abs_nonneg _).trans (a.bounded 0)
  obtain ⟨d₁,h₁,l₁⟩ := a.toWindow.uniform law.source (by positivity : 0 < ε/8)
  obtain ⟨d₂,h₂,l₂⟩ := a.toWindow.uniform law.multiplier (by positivity : 0 < ε/8/(M+1))
  refine ⟨min R (min d₁ d₂),lt_min a.radius (lt_min h₁ h₂),min_le_left _ _,
    fun h hh y => ?_⟩
  obtain ⟨hs,ht⟩ := lt_min_iff.mp hh
  obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht
  by_cases z : probe v x ε B h y = 0
  · simp [z]
  have near : |y-x| < R := lt_of_not_ge (mt (a.support h y) z)
  have inside : y+h ∈ J := a.interior _ (by
    obtain ⟨n₁,n₂⟩ := abs_lt.mp near
    obtain ⟨m₁,m₂⟩ := abs_lt.mp hs
    rw [abs_le]
    constructor <;> linarith [a.radius])
  have dG := (abs_le.mp (l₁ _ ht₁ hs.le _ near.le)).2
  have dP : |P (y+h)-P y| * (M+1) ≤ ε/8 :=
    (le_div_iff₀ (by positivity : 0 < M+1)).mp (l₂ _ ht₂ hs.le _ near.le)
  have dPv : -(ε/8) ≤ (P (y+h)-P y) * v y := by
    suffices b : |(P (y+h)-P y) * v y| ≤ ε/8 from (abs_le.mp b).1
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left ((a.bounded y).trans
      (le_add_of_nonneg_right zero_le_one)) (abs_nonneg _)).trans dP
  have p₁ : 0 < excess v x ε B h y := lt_of_not_ge (mt clip_zero.mpr z)
  unfold excess penalty at p₁
  have dV : ε ≤ v (y+h)-v y := by
    linarith only [p₁,mul_nonneg a.curvature.le (sq_nonneg (y-x))]
  have m := mul_le_mul (law.lower _ inside) dV he.le
    ((by norm_num : (0:ℝ) ≤ 1/2).trans (law.lower _ inside))
  have b : reduced v G P (y+h) ≤ reduced v G P y - ε/4 := by
    unfold reduced
    linarith only [dG,dPv,m]
  exact (mul_le_mul_of_nonneg_left b
    (show 0 ≤ probe v x ε B h y from clip_nonneg _)).trans_eq (by ring)

#print axioms Setup.gap

end NonLocalLib.Application.N3.Mixed
