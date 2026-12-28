module

public import NonLocalLib.Kernel.SliceField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # A common upper bound on the limiting cost at every time of a motion -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
variable {d : ℕ}
variable {J : ℝ → ℝ} {K C : ℝ} {U : Set (Body d)}

open NonLocalLib.Kernel.Trajectory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [MeasurableSpace V] [BorelSpace V] [SecondCountableTopology V]
  {q : Body d} {δ : ℕ → ℝ}

theorem Projection.dynamic (P : Projection (Body d) V)
    {ρ T B : ℝ} {load : ℝ → SliceField U V}
    {W : ℕ → SliceField U V → ℝ} {u v A g : ℕ → ℝ → SliceField U V}
    {x : ℝ → SliceField U V}
    (hq : ‖q‖ = 1)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hj : Measurable J) (hJ : ∀ t ∈ Ico (0:ℝ) 1, J t ≤ K)
    (hc : ConcaveOn ℝ (Set.Ici 0) f)
    (hf : ContinuousOn f (Set.Ici 0)) (ha : 0 < a)
    (hr : Tendsto (fun t => f t/t) (𝓝[>] (0:ℝ)) (𝓝 a)) (ht : Tendsto f atTop (𝓝 b))
    (hU : IsOpen U) (hb : Bornology.IsBounded U)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hρ : 0 < ρ) (hload : ContinuousOn load (Icc 0 T))
    (hm : ∀ n, Motion ρ T load (W n) (u n) (v n) (A n) (g n))
    (h0 : ∀ n, total ρ (W n) (u n) (v n) 0 ≤ B)
    (hW : ∀ n, ∀ t ∈ Icc 0 T, ENNReal.ofReal (W n (u n t)) =
      P.potential U C J f (δ n) (zeroOutside (u n t)))
    (hM : 0 ≤ M) (hbound : ∀ n, ∀ t ∈ Icc 0 T, ∀ᵐ y ∂volume.restrict U, ‖u n t y‖ ≤ M)
    (hx : ∀ t ∈ Icc 0 T, Tendsto (fun n => u n t) atTop (𝓝 (x t))) :
    ∃ R : ℝ, 0 < R ∧ ∀ t ∈ Icc 0 T,
    let e := direction q
    let ν := lineMeasure (bondMeasure d C J) e
    (∀ᵐ p ∂ν, FiniteSBV (windowSet U e p) (P.sectionAt e (x t) p) ∧
      MemLp (P.sectionAt e (x t) p) ∞ (volume.restrict (windowSet U e p))) ∧
    UpperBound ν (fun p => griffith (windowSet U e p) a b (P.sectionAt e (x t) p))
      (ENNReal.ofReal R) := by
  obtain ⟨R,hR,hE⟩ := uniform_energy hρ hload hm h0
  refine ⟨R,hR,?_⟩
  intro t ht'
  have hu (n : ℕ) : P.potential U C J f (δ n) (zeroOutside (u n t)) ≤ ENNReal.ofReal R := by
    rw [← hW n t ht']
    exact ENNReal.ofReal_le_ofReal
      ((le_add_of_nonneg_right (mul_nonneg (half_pos hρ).le (sq_nonneg _))).trans (hE n t ht'))
  have hl : liminf (fun n => P.potential U C J f (δ n) (zeroOutside (u n t))) atTop ≤
      ENNReal.ofReal R := by
    simpa only [liminf_const] using! liminf_le_liminf (Eventually.of_forall (f := atTop) hu)
  have hb' (n : ℕ) : ∀ᵐ y ∂volume.restrict U, ‖zeroOutside (u n t) y‖ ≤ M := by
    filter_upwards [zero_inside hU (u n t),hbound n t ht'] with y hy hz
    rwa [hy]
  obtain ⟨hs,G,hg,h₁,h₂⟩ := P.ambient (w := ⇑(x t)) (z := fun n => zeroOutside (u n t))
    hq hC hK hj hJ hc hf ha hr ht hU hb hd hdl (Lp.stronglyMeasurable (x t)).measurable
    (fun n => zero_meas hU _) (Lp.memLp _) (zero_limit hU (hx t ht')) hM hb'
    (hl.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨hs,G,hg,h₁,h₂.trans hl⟩

#print axioms Projection.dynamic
end NonLocalLib.Kernel.SliceLimit
