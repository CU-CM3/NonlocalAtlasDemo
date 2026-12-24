module

public import NonLocalLib.Kernel.Boundary
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A common steady and backward Euler comparison estimate

A separate positive measure at every point allows a bulk integral and
a tangential integral to act at the same point. The sign convention is
positive diffusion, so a convex comparison function φ has negative image.
The mass q may vanish, including identically in the steady problem.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology

namespace NonLocalLib.Kernel.Boundary

/-- A uniform bound for the residual-to-barrier ratio. The profile w can be
zero off the boundary strip or (δ − s)^(3/2) on the strip. -/
theorem profile_bound {δ A B c d w : ℝ} (hδ : 0 < δ) (hc : 0 < c) (hd : 0 < d)
    (hw : 0 ≤ w) :
    A * δ ^ 2 + B * w * δ ^ (-1 / 2 : ℝ) ≤
      (max (A / c) (B / d) * δ ^ 2) * (c + d * w * δ ^ (-5 / 2 : ℝ)) := by
  let K := max (A / c) (B / d)
  have ha : A ≤ K * c := (div_le_iff₀ hc).mp (le_max_left _ _)
  have hb : B ≤ K * d := (div_le_iff₀ hd).mp (le_max_right _ _)
  have scale : δ ^ (-1 / 2 : ℝ) = δ ^ 2 * δ ^ (-5 / 2 : ℝ) := by
    rw [show (-1 / 2 : ℝ) = (2 : ℕ) + (-5 / 2 : ℝ) by norm_num,
      Real.rpow_add hδ, Real.rpow_natCast]
  rw [scale]
  refine le_trans (add_le_add (mul_le_mul_of_nonneg_right ha (sq_nonneg δ))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb hw)
      (mul_nonneg (sq_nonneg δ) (Real.rpow_nonneg hδ.le _)))) ?_
  unfold K
  exact le_of_eq (by ring)

variable {X : Type*} [MeasurableSpace X]

/-- Positive diffusion against a row-dependent measure. -/
def jump (κ : X → Measure X) (u : X → ℝ) (x : X) : ℝ :=
  diffusion (κ x) (fun _ _ => 1) u x

/-- Integrability required for linearity at the free points only. -/
def Admissible (κ : X → Measure X) (Ω : Set X) (u : X → ℝ) : Prop :=
  ∀ x ∈ Ω, Row (κ x) (fun _ _ => 1) u x

variable [TopologicalSpace X] [CompactSpace X] {κ : X → Measure X} {Ω : Set X}
    {φ e old q : X → ℝ} {a D τ : ℝ}

/-- One sign of the comparison at a single time step. The extra ε makes the
maximum argument strict even where the time derivative has zero mass. -/
theorem subsolution_step (hτ : 0 < τ) (hq : ∀ x ∈ Ω, 0 ≤ q x)
    (hφ : Continuous φ) (he : Continuous e) (rowφ : Admissible κ Ω φ)
    (rowE : Admissible κ Ω e) (bounded : ∀ x, φ x ≤ D)
    (strict : ∀ x ∈ Ω, jump κ φ x < 0)
    (initial : ∀ x ∈ Ω, old x ≤ a * (D - φ x))
    (collar : ∀ x ∉ Ω, e x ≤ a * (D - φ x))
    (forcing : ∀ x ∈ Ω, q x * (e x - old x) + τ * jump κ e x ≤ τ * (a * -jump κ φ x))
    (x : X) : e x ≤ a * (D - φ x) := by
  have perturbed (ε : ℝ) (hε : 0 < ε) : e x ≤ (a + ε) * (D - φ x) := by
    let w := fun y => e y + (a + ε) * φ y
    have cw : Continuous w := he.add (continuous_const.mul hφ)
    obtain ⟨z, _, hm⟩ := isCompact_univ.exists_isMaxOn ⟨x, Set.mem_univ x⟩ cw.continuousOn
    have mono : a * (D - φ z) ≤ (a + ε) * (D - φ z) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hε.le) (sub_nonneg.mpr (bounded z))
    have hz : e z ≤ (a + ε) * (D - φ z) := by
      by_cases inside : z ∈ Ω
      · by_contra! large
        have inc := mul_nonneg (hq z inside)
          (sub_nonneg.mpr (((initial z inside).trans mono).trans large.le))
        have pos : 0 ≤ jump κ w z :=
          diffusion_nonneg_at_max (Eventually.of_forall fun _ => zero_le_one)
            fun y => hm (Set.mem_univ y)
        have sign : 0 ≤ τ * (jump κ e z + (a + ε) * jump κ φ z) := by
          unfold jump w at pos
          rw [diffusion_add_mul (rowE z inside) (rowφ z inside)] at pos
          exact mul_nonneg hτ.le pos
        have neg := mul_neg_of_pos_of_neg (mul_pos hτ hε) (strict z inside)
        linarith only [inc, sign, neg, forcing z inside]
      · exact (collar z inside).trans mono
    have hx : w x ≤ w z := hm (Set.mem_univ x)
    unfold w at hx
    linarith only [hx, hz]
  have lim : Tendsto (fun ε : ℝ => (a + ε) * (D - φ x)) (𝓝[>] 0) (𝓝 (a * (D - φ x))) := by
    have h : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [add_zero] using (h.const_add a).mul_const (D - φ x)
  exact ge_of_tendsto lim (eventually_mem_nhdsWithin.mono fun ε hε => perturbed ε hε)

/-- An invariant envelope for the error under an implicit time step. -/
theorem barrier_step (hτ : 0 < τ) (hq : ∀ x ∈ Ω, 0 ≤ q x)
    (hφ : Continuous φ) (he : Continuous e) (rowφ : Admissible κ Ω φ)
    (rowE : Admissible κ Ω e) (bounded : ∀ x, φ x ≤ D)
    (strict : ∀ x ∈ Ω, jump κ φ x < 0)
    (initial : ∀ x ∈ Ω, |old x| ≤ a * (D - φ x))
    (collar : ∀ x ∉ Ω, |e x| ≤ a * (D - φ x))
    (forcing : ∀ x ∈ Ω, |q x * (e x - old x) + τ * jump κ e x| ≤ τ * (a * -jump κ φ x))
    (x : X) : |e x| ≤ a * (D - φ x) := by
  apply abs_le.mpr
  constructor
  · apply neg_le.mp
    apply subsolution_step (old := fun y => -old y) (e := fun y => -e y)
      hτ hq hφ he.neg rowφ (fun y hy => (rowE y hy).neg) bounded strict
      (fun y hy => (neg_le_abs _).trans (initial y hy))
      (fun y hy => (neg_le_abs _).trans (collar y hy)) _ x
    intro y hy
    have h : jump κ (fun z => -e z) y = -jump κ e y := diffusion_neg
    rw [h]
    linarith only [(abs_le.mp (forcing y hy)).1]
  · exact subsolution_step hτ hq hφ he rowφ rowE bounded strict
      (fun y hy => (le_abs_self _).trans (initial y hy))
      (fun y hy => (le_abs_self _).trans (collar y hy))
      (fun y hy => (le_abs_self _).trans (forcing y hy)) x

/-- Boundary layer taper. The positive part makes the same profile vanish
automatically outside the strip. -/
def strip (δ s : ℝ) : ℝ := (max (δ - s) 0) ^ (3 / 2 : ℝ)

/-- Preserve a second-order spatial envelope from two independent estimates
on the local truncation error and barrier image. This treats steady rows by
q = 0 and parabolic rows by the corresponding mass coefficient. -/
theorem profile_step {δ A B c d : ℝ} {s : X → ℝ}
    (hδ : 0 < δ) (hA : 0 ≤ A) (hc : 0 < c) (hd : 0 < d)
    (hτ : 0 < τ) (hq : ∀ x ∈ Ω, 0 ≤ q x)
    (hφ : Continuous φ) (he : Continuous e) (rowφ : Admissible κ Ω φ)
    (rowE : Admissible κ Ω e) (bounded : ∀ x, φ x ≤ D)
    (barrier : ∀ x ∈ Ω, c + d * strip δ (s x) * δ ^ (-5 / 2 : ℝ) ≤ -jump κ φ x)
    (initial : ∀ x ∈ Ω, |old x| ≤ (max (A / c) (B / d) * δ ^ 2) * (D - φ x))
    (collar : ∀ x ∉ Ω, e x = 0)
    (forcing : ∀ x ∈ Ω, |q x * (e x - old x) + τ * jump κ e x| ≤
      τ * (A * δ ^ 2 + B * strip δ (s x) * δ ^ (-1 / 2 : ℝ)))
    (x : X) : |e x| ≤ (max (A / c) (B / d) * δ ^ 2) * (D - φ x) := by
  have ha : 0 ≤ max (A / c) (B / d) * δ ^ 2 :=
    mul_nonneg ((div_nonneg hA hc.le).trans (le_max_left _ _)) (sq_nonneg _)
  have taper (y : X) : 0 ≤ strip δ (s y) := Real.rpow_nonneg (le_max_right _ _) _
  apply barrier_step hτ hq hφ he rowφ rowE bounded _ initial _ _ x
  · intro y hy
    have pos := add_pos_of_pos_of_nonneg hc
      (mul_nonneg (mul_nonneg hd.le (taper y)) (Real.rpow_nonneg hδ.le (-5 / 2)))
    exact neg_pos.mp (pos.trans_le (barrier y hy))
  · intro y hy
    rw [collar y hy, abs_zero]
    exact mul_nonneg ha (sub_nonneg.mpr (bounded y))
  · intro y hy
    exact (forcing y hy).trans (mul_le_mul_of_nonneg_left
      ((profile_bound hδ hc hd (taper y)).trans (mul_le_mul_of_nonneg_left (barrier y hy) ha)) hτ.le)

end NonLocalLib.Kernel.Boundary
