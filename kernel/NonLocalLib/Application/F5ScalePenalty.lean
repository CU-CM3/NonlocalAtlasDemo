module

public import NonLocalLib.Application.F5ScaleGain
public import NonLocalLib.Application.F5ScaleAnnuli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Combining the near and far contributions at the same radius
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.FlatScale
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q : Space n} {i j k m : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
local notation "π₂" => Measure.prod vol vol

variable {L B : ℝ}


def boundC (n : ℕ) (s α L δ : ℝ) :=
  error n s * 2 * (1/4:ℝ)^(1-s) + tailC n s α * coeff L δ α * (1/4:ℝ)^(α-s)

theorem two_costs (hr : 0 < r) (n : ℕ) (s α L δ d : ℝ) :
    error n s * (2*bend r d) * (r/4)^(1-s) +
      tailC n s α * allowance L δ α r d * (r/4)^(α-s) =
      boundC n s α L δ * d * r^(-1-s) := by
  have h₁ : r^(1-s) = r^2 * r^(-1-s) := by
    rw [← Real.rpow_two,← Real.rpow_add hr,show (2:ℝ)+(-1-s)=1-s by ring]
  have h₂ : r^(α-s) = r^(1+α) * r^(-1-s) := by
    rw [← Real.rpow_add hr,show 1+α+(-1-s)=α-s by ring]
  rw [show r/4=(1/4:ℝ)*r by ring, Real.mul_rpow (by norm_num) hr.le,
    Real.mul_rpow (by norm_num) hr.le,h₁,h₂]
  unfold bend allowance boundC
  field_simp

theorem upper_limit (h : UpperAt s E q) (hr : 0 < r) (hd : 0 < d)
    (h₁ : ∀ t, 0 < t → t ≤ d/2 → t ≤ r/4 → a ≤ truncated s t E q) : a ≤ 0 := by
  by_contra! hp
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t ∧ t < d/2 ∧ t < r/4 := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity : 0 < d/2)),
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by positivity : 0 < r/4))]
      with t ht h₂ h₃
    exact ⟨ht,h₂,h₃⟩
  obtain ⟨t,ht,h₂,h₃,h₄⟩ := ((h a hp).and hh).exists
  exact ht.not_ge (h₁ t h₂ h₃.le h₄.le)

theorem one_phase [NeZero n] {u : Space n}
    (hs : 0 < s) (hs' : s < 1) (ha : α < s) (sep : Separation n s δ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (hL : 2 ≤ L) (ho : MeasurableSet Ω)
    (he : MeasurableSet E) (hm : Minimal s Ω E) (hc : Clean E)
    (hΩ : ball x r ⊆ Ω) (h : Below E x e r c d) (hu : ‖e‖=1)
    (hr : 0 < r) (hd : 0 < d) (hp : 0 < ρ) (hp' : ρ ≤ 1/32) (hd' : d ≤ ρ*r)
    (past : History Ω E x α L r d) (touch : Touch E q u r d)
    (hx : dist q x ≤ 2*ρ*r) (hl : ⟪e,q⟫ < c-d+2*ρ^2*d) :
    (vol).real (centerBand x e r c d ρ ∩ E) * (4*ρ*r)^power n s ≤
      boundC n s α L δ * d * r^(-1-s) := by
  have hx' : dist q x ≤ r/8 := by linarith [mul_le_mul_of_nonneg_right hp' hr.le]
  have hin : Ω ∈ 𝓝 q :=
    mem_of_superset (isOpen_ball.mem_nhds (mem_ball.mpr (by linarith : dist q x < r))) hΩ
  have up := touch.upper hs hs' ho he hm hin hr
  have ann := from_history sep hδ hδ' ho he hm hc touch.edgePoint hr hd hL hx' past
  have htail := tail_lower hs ha (by positivity : 0 < r/4)
    (by have := coeff_pos hL hδ α; unfold allowance; positivity) he ann
  rw [← two_costs hr]
  apply sub_nonpos.mp
  apply upper_limit up hr hd
  intro t ht h₁ h₂
  have gain := mass_gain hs hs' he (center_meas _ _ _ _ _ _) (center_finite _ _ _ _ _ _)
    hr hd hp' (bend_bound hr hd' hp') ht h₁ h₂ touch
    (fun _ hy => reflected hc h hu hr hd hp hp' hx hl hy)
  linarith only [gain,htail]

#print axioms one_phase

end NonLocalLib.Application.F5.FlatScale
