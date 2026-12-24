module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nonlocal comparison and boundary corrections

The sign convention is L u(x) = ∫ k(x,y) (u(x) − u(y)) dμ(y). The ambient
space contains both the free region Ω and its constrained complement. Strict
barriers give a comparison argument for continuous functions when maxima
are attained. Integrability is imposed on weighted differences, allowing
a singular kernel whose unweighted rows may fail to be integrable.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology

namespace NonLocalLib.Kernel.Boundary

variable {X : Type*}

/-- A two-sided comparison works with a spatially varying barrier image and
a nonzero exterior error bounded by the same scaled barrier. -/
theorem barrier_bound (L : (X → ℝ) → (X → ℝ)) (e b : X → ℝ)
    {a C : ℝ} (ha : 0 ≤ a) (Ω : Set X)
    (comparison : ∀ u v, (∀ x ∈ Ω, L u x ≤ L v x) → (∀ x ∉ Ω, u x ≤ v x) → u ≤ v)
    (collar : ∀ x ∉ Ω, |e x| ≤ a * b x)
    (scale : ∀ (t : ℝ) x, L (fun y => t * b y) x = t * L b x)
    (residual : ∀ x ∈ Ω, |L e x| ≤ a * L b x) (bounded : ∀ x ∈ Ω, b x ≤ C) :
    ∀ x ∈ Ω, |e x| ≤ C * a := by
  have upper : e ≤ fun y => a * b y := by
    apply comparison
    · intro x hx
      rw [scale]
      exact (abs_le.mp (residual x hx)).2
    · exact fun x hx => (abs_le.mp (collar x hx)).2
  have lower : (fun y => -a * b y) ≤ e := by
    apply comparison
    · intro x hx
      rw [scale, neg_mul]
      exact (abs_le.mp (residual x hx)).1
    · intro x hx
      rw [neg_mul]
      exact (abs_le.mp (collar x hx)).1
  intro x hx
  rw [mul_comm]
  apply le_trans _ (mul_le_mul_of_nonneg_left (bounded x hx) ha)
  exact abs_le.mpr ⟨by rw [← neg_mul]; exact lower x, upper x⟩

variable [MeasurableSpace X] (μ : Measure X) (k : X → X → ℝ)

/-- Integrability of a single weighted difference row. -/
def Row (u : X → ℝ) (x : X) : Prop :=
  Integrable (fun y => k x y * (u x - u y)) μ

/-- Scalar nonlocal diffusion in the positive sign convention. -/
def diffusion (u : X → ℝ) (x : X) : ℝ :=
  ∫ y, k x y * (u x - u y) ∂μ

variable {μ k} {u b : X → ℝ} {x : X}

theorem Row.add_mul (hu : Row μ k u x) (hb : Row μ k b x) (a : ℝ) :
    Row μ k (fun y => u y + a * b y) x := by
  unfold Row at *
  convert hu.add (hb.const_mul a) using 1
  ext y
  simp only [Pi.add_apply]
  ring

theorem Row.neg (hu : Row μ k u x) : Row μ k (fun y => -u y) x := by
  unfold Row at *
  convert hu.neg using 1
  ext y
  simp only [Pi.neg_apply]
  ring

theorem diffusion_add_mul (hu : Row μ k u x) (hb : Row μ k b x) (a : ℝ) :
    diffusion μ k (fun y => u y + a * b y) x =
      diffusion μ k u x + a * diffusion μ k b x := by
  unfold Row at hu hb
  unfold diffusion
  rw [← integral_const_mul, ← integral_add hu (hb.const_mul a)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by ring

theorem diffusion_neg : diffusion μ k (fun y => -u y) x = -diffusion μ k u x := by
  unfold diffusion
  rw [← integral_neg]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by ring

/-- At a global maximum every weighted difference is nonnegative. -/
theorem diffusion_nonneg_at_max (hk : ∀ᵐ y ∂μ, 0 ≤ k x y)
    (maximum : ∀ y, u y ≤ u x) : 0 ≤ diffusion μ k u x :=
  integral_nonneg_of_ae (hk.mono fun y hy => mul_nonneg hy (sub_nonneg.mpr (maximum y)))

section Comparison

variable [TopologicalSpace X] [CompactSpace X] {Ω : Set X}

/-- A strict subsolution b supplies the perturbation u + ε b. The compact
ambient space ensures attainment of each perturbed maximum. No positive
uniform lower bound on -L b is needed. -/
theorem maximum_of_strict_barrier {B D : ℝ} (hu : Continuous u) (hb : Continuous b)
    (kernel : ∀ x ∈ Ω, ∀ᵐ y ∂μ, 0 ≤ k x y)
    (rowU : ∀ x ∈ Ω, Row μ k u x) (rowB : ∀ x ∈ Ω, Row μ k b x)
    (subsolution : ∀ x ∈ Ω, diffusion μ k u x ≤ 0)
    (strict : ∀ x ∈ Ω, diffusion μ k b x < 0)
    (collarU : ∀ x ∉ Ω, u x ≤ B) (collarB : ∀ x ∉ Ω, b x ≤ D) (x : X) : u x ≤ B := by
  have perturbed (ε : ℝ) (hε : 0 < ε) : u x + ε * b x ≤ B + ε * D := by
    let w := fun y => u y + ε * b y
    have cw : Continuous w := hu.add (continuous_const.mul hb)
    obtain ⟨z, _, maximum⟩ := isCompact_univ.exists_isMaxOn ⟨x, Set.mem_univ x⟩ cw.continuousOn
    have outside : z ∉ Ω := by
      intro hz
      have nonneg : 0 ≤ diffusion μ k w z :=
        diffusion_nonneg_at_max (kernel z hz) fun y => maximum (Set.mem_univ y)
      unfold w at nonneg
      rw [diffusion_add_mul (rowU z hz) (rowB z hz)] at nonneg
      exact (not_lt_of_ge nonneg) (add_neg_of_nonpos_of_neg (subsolution z hz)
        (mul_neg_of_pos_of_neg hε (strict z hz)))
    exact (maximum (Set.mem_univ x)).trans
      (add_le_add (collarU z outside) (mul_le_mul_of_nonneg_left (collarB z outside) hε.le))
  have lim (s t : ℝ) : Tendsto (fun ε : ℝ => s + ε * t) (𝓝[>] 0) (𝓝 s) := by
    have h : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_mul, add_zero] using (h.mul_const t).const_add s
  exact le_of_tendsto_of_tendsto (lim _ _) (lim _ _)
    (eventually_mem_nhdsWithin.mono fun ε hε => perturbed ε hε)

/-- Use a positive barrier Φ for -L, with K controlling the residual divided
by -L Φ. The upper bound D on the collar suffices. The perturbed maximum
principle is applied to e + K Φ and -e + K Φ separately. -/
theorem residual_bound {e Φ : X → ℝ} {K D : ℝ}
    (he : Continuous e) (hΦ : Continuous Φ) (hK : 0 ≤ K)
    (kernel : ∀ x ∈ Ω, ∀ᵐ y ∂μ, 0 ≤ k x y)
    (rowE : ∀ x ∈ Ω, Row μ k e x) (rowΦ : ∀ x ∈ Ω, Row μ k Φ x)
    (strict : ∀ x ∈ Ω, diffusion μ k Φ x < 0)
    (nonneg : ∀ x ∈ Ω, 0 ≤ Φ x)
    (residual : ∀ x ∈ Ω, |diffusion μ k e x| ≤ K * -diffusion μ k Φ x)
    (collarE : ∀ x ∉ Ω, e x = 0) (collarΦ : ∀ x ∉ Ω, Φ x ≤ D) :
    ∀ x ∈ Ω, |e x| ≤ K * D := by
  have upper {v : X → ℝ} (hv : Continuous v) (row : ∀ x ∈ Ω, Row μ k v x)
      (sub : ∀ x ∈ Ω, diffusion μ k v x ≤ K * -diffusion μ k Φ x)
      (collar : ∀ x ∉ Ω, v x = 0) (x : X) (hx : x ∈ Ω) : v x ≤ K * D := by
    apply le_trans (le_add_of_nonneg_right (mul_nonneg hK (nonneg x hx)))
    apply maximum_of_strict_barrier (u := fun y => v y + K * Φ y)
      (hv.add (continuous_const.mul hΦ)) hΦ kernel
      (fun z hz => (row z hz).add_mul (rowΦ z hz) K) rowΦ _ strict _ collarΦ x
    · intro z hz
      rw [diffusion_add_mul (row z hz) (rowΦ z hz)]
      linarith only [sub z hz]
    · intro z hz
      rw [collar z hz, zero_add]
      exact mul_le_mul_of_nonneg_left (collarΦ z hz) hK
  intro x hx
  apply abs_le.mpr
  constructor
  · apply neg_le.mp
    apply upper (v := fun y => -e y) he.neg (fun z hz => (rowE z hz).neg) _ _ x hx
    · intro z hz
      rw [diffusion_neg]
      exact (neg_le.mp (abs_le.mp (residual z hz)).1)
    · intro z hz
      rw [collarE z hz, neg_zero]
  · exact upper he rowE (fun z hz => (abs_le.mp (residual z hz)).2) collarE x hx

end Comparison

/-- Cancellation of an affine load correction on any finite or infinite
measure, provided both the moment and the remainder are integrable. -/
theorem flux_cancellation {q r : X → ℝ} (a : ℝ)
    (hq : Integrable q μ) (hr : Integrable r μ) :
    (∫ y, a * q y + r y ∂μ) - a * (∫ y, q y ∂μ) = ∫ y, r y ∂μ := by
  rw [integral_add (hq.const_mul a) hr, integral_const_mul, add_sub_cancel_left]

end NonLocalLib.Kernel.Boundary
