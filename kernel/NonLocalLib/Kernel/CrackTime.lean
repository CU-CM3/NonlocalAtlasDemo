module

public import NonLocalLib.Kernel.CrackCompact
public import NonLocalLib.Kernel.TrajectoryCompact
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Time-uniform convergence with timewise spatial amplitude control -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FractureScale
open MeasureTheory Filter Topology Set Metric NonLocalLib.Kernel.SliceLimit NonLocalLib.Kernel.BondScale

open scoped ENNReal RealInnerProductSpace

variable {d : ℕ} {U A : Set (Body d)} {w : Body d → ℝ}
variable {f J : ℝ → ℝ} {a b ε M c K R C : ℝ}


open NonLocalLib.Kernel.Trajectory

variable {ρ T B : ℝ} {load : ℝ → SliceField U ℝ}
    {W : ℕ → SliceField U ℝ → ℝ} {u v A₀ g : ℕ → ℝ → SliceField U ℝ} {δ : ℕ → ℝ}

theorem time_compact [NeZero d]
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hp : 0 < radialMass d J) (hj : Measurable J)
    (hn : ∀ t ∈ Ico (0:ℝ) 1, 0 ≤ J t) (H : Potential f a b)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hρ : 0 < ρ) (hm : ∀ n, Motion ρ T load (W n) (u n) (v n) (A₀ n) (g n))
    (he : ∀ n, ∀ t ∈ Icc 0 T, total ρ (W n) (u n) (v n) t ≤ R)
    (hW : ∀ n, ∀ t ∈ Icc 0 T, ENNReal.ofReal (W n (u n t)) =
      (transverse d).potential U 1 J f (δ n) (zeroOutside (u n t)))
    (hR : 0 ≤ R)
    (hbound : ∀ t ∈ Icc 0 T, ∃ M : ℝ, 0 ≤ M ∧
      ∀ n, ∀ᵐ y ∂volume.restrict U, ‖u n t y‖ ≤ M) :
    ∃ (x : ℝ → SliceField U ℝ) (φ : ℕ → ℕ), StrictMono φ ∧ ContinuousOn x (Icc 0 T) ∧
      TendstoUniformlyOn (u ∘ φ) x atTop (Icc 0 T) := by
  apply compact_motion hρ hm he
  intro t ht
  obtain ⟨M,hM,hb'⟩ := hbound t ht
  apply spatial hU hb hM hb' hp hj hn H hR hd hdl
  intro n
  rw [← hW n t ht]
  exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right
    (mul_nonneg (half_pos hρ).le (sq_nonneg _))).trans (he n t ht))

theorem limiting_costs {x : ℝ → SliceField U ℝ} {φ : ℕ → ℕ} {q : Body d}
    (hq : ‖q‖ = 1) (hK : 0 ≤ K) (hj : Measurable J)
    (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0)) (hρ : 0 < ρ)
    (he : ∀ n, ∀ t ∈ Icc 0 T, total ρ (W n) (u n) (v n) t ≤ R)
    (hW : ∀ n, ∀ t ∈ Icc 0 T, ENNReal.ofReal (W n (u n t)) =
      (transverse d).potential U 1 J f (δ n) (zeroOutside (u n t)))
    (hbound : ∀ t ∈ Icc 0 T, ∃ M : ℝ, 0 ≤ M ∧
      ∀ n, ∀ᵐ y ∂volume.restrict U, ‖u n t y‖ ≤ M)
    (hφ : StrictMono φ) (hx : TendstoUniformlyOn (u ∘ φ) x atTop (Icc 0 T)) :
    ∀ t ∈ Icc 0 T,
    let e := direction q
    let ν := lineMeasure (bondMeasure d 1 J) e
    (∀ᵐ p ∂ν, FiniteSBV (windowSet U e p) ((transverse d).sectionAt e (x t) p) ∧
      MemLp ((transverse d).sectionAt e (x t) p) ∞ (volume.restrict (windowSet U e p))) ∧
    UpperBound ν (fun p => griffith (windowSet U e p) a b ((transverse d).sectionAt e (x t) p))
      (ENNReal.ofReal R) := by
  intro t ht'
  obtain ⟨M,hM,hb'⟩ := hbound t ht'
  have hu (n : ℕ) : (transverse d).potential U 1 J f (δ (φ n)) (zeroOutside (u (φ n) t)) ≤
      ENNReal.ofReal R := by
    rw [← hW _ t ht']
    exact ENNReal.ofReal_le_ofReal
      ((le_add_of_nonneg_right (mul_nonneg (half_pos hρ).le (sq_nonneg _))).trans (he _ t ht'))
  have hl : liminf (fun n => (transverse d).potential U 1 J f (δ (φ n))
      (zeroOutside (u (φ n) t))) atTop ≤ ENNReal.ofReal R := by
    simpa only [liminf_const] using! liminf_le_liminf (Eventually.of_forall (f := atTop) hu)
  have hz (n : ℕ) : ∀ᵐ y ∂volume.restrict U, ‖zeroOutside (u (φ n) t) y‖ ≤ M := by
    filter_upwards [zero_inside hU (u (φ n) t),hb' (φ n)] with y hy hd'
    rwa [hy]
  obtain ⟨hs,G,hg,h₁,h₂⟩ := (transverse d).ambient (w := ⇑(x t))
    (z := fun n => zeroOutside (u (φ n) t)) hq zero_le_one hK hj hJ hc hf ha hr ht hU hb
    (fun n => hd (φ n)) (hdl.comp hφ.tendsto_atTop) (Lp.stronglyMeasurable (x t)).measurable
    (fun n => zero_meas hU _) (Lp.memLp _) (zero_limit hU (hx.tendsto_at ht')) hM hz
    (hl.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hs,G,hg,h₁,h₂.trans hl⟩

#print axioms time_compact
#print axioms limiting_costs
end NonLocalLib.Kernel.FractureScale
