module

public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Topology.Order.Compact
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diffusion on a finite set

A nonnegative row of weights suffices for a maximum principle. Symmetry and
mass conservation are independent properties and are not assumed here.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.FiniteDiffusion
open Set Filter Topology

variable {ι : Type*} [Fintype ι]

/-- Negative-semidefinite convention when w is symmetric and nonnegative. -/
def diffusion (w : ι → ι → ℝ) (u : ι → ℝ) (i : ι) := ∑ j, w i j * (u j - u i)

theorem at_max {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) {u : ι → ℝ} {i : ι}
    (h : ∀ j, u j ≤ u i) : diffusion w u i ≤ 0 :=
  Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos (hw i j) (sub_nonpos.mpr (h j))

theorem neg (w : ι → ι → ℝ) (u : ι → ℝ) (i : ι) :
    diffusion w (fun j => -u j) i = -diffusion w u i := by
  unfold diffusion
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The derivative at a maximum cannot be negative if earlier times are
available. This also treats a maximum at the final time. -/
theorem left_max {f : ℝ → ℝ} {T t a : ℝ} (ht : t ∈ Ioc 0 T)
    (hm : ∀ x ∈ Icc 0 T, f x ≤ f t) (hd : HasDerivAt f a t) : 0 ≤ a := by
  apply ge_of_tendsto (hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t))
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht.1)] with x hxt hx
  have hxt' : x ≤ t := (show x < t from hxt).le
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm x ⟨(show 0 < x from hx).le, hxt'.trans ht.2⟩))
    (sub_nonpos.mpr hxt')

/-- Space-time maximum principle for a family of curves. Only the sign of
the derivative at a strict excess above the barrier is prescribed. -/
theorem no_excess {T B : ℝ} (hT : 0 ≤ T) (u : ι → ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (u i) (Icc 0 T)) (h0 : ∀ i, u i 0 ≤ B)
    (inward : ∀ i t, t ∈ Ioc 0 T → B < u i t → (∀ j, u j t ≤ u i t) →
      ∃ v : ℝ, HasDerivAt (u i) v t ∧ v < 0) :
    ∀ i t, t ∈ Icc 0 T → u i t ≤ B := by
  intro i t ht
  by_contra! high
  choose p hp hmax using fun j => isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) (hc j)
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_max_image (fun j => u j (p j)) ⟨i, Finset.mem_univ i⟩
  have all : ∀ j s, s ∈ Icc 0 T → u j s ≤ u k (p k) :=
    fun j s hs => (show u j s ≤ u j (p j) from hmax j hs).trans (hk j (Finset.mem_univ j))
  have e := high.trans_le (all i t ht)
  have hpk : p k ∈ Ioc 0 T := by
    refine ⟨lt_of_le_of_ne (hp k).1 ?_, (hp k).2⟩
    intro he
    exact e.not_ge (he ▸ h0 k)
  obtain ⟨v, hd, hv⟩ := inward k _ hpk e (fun j => all j _ (hp k))
  exact hv.not_ge (left_max hpk (all k) hd)

/-- Comparison with a constant barrier for forced and damped diffusion.
No spectral representation, row normalization or time step constraint. -/
theorem upper {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) {T κ B : ℝ}
    (hT : 0 ≤ T) (hκ : 0 < κ) (u F : ι → ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (u i) (Icc 0 T)) (h0 : ∀ i, u i 0 ≤ B)
    (hF : ∀ i t, t ∈ Ioc 0 T → F i t ≤ κ * B)
    (heq : ∀ i t, t ∈ Ioc 0 T → HasDerivAt (u i)
      (diffusion w (fun j => u j t) i - κ * u i t + F i t) t) :
    ∀ i t, t ∈ Icc 0 T → u i t ≤ B := by
  apply no_excess hT u hc h0
  intro i t ht hgt hm
  refine ⟨_, heq i t ht, ?_⟩
  have hl := at_max hw (u := fun j => u j t) (i := i) hm
  linarith only [hl, hF i t ht, mul_lt_mul_of_pos_left hgt hκ]

theorem invariant {w : ι → ι → ℝ} (hw : ∀ i j, 0 ≤ w i j) {T κ B : ℝ}
    (hT : 0 ≤ T) (hκ : 0 < κ) (u F : ι → ℝ → ℝ)
    (hc : ∀ i, ContinuousOn (u i) (Icc 0 T)) (h0 : ∀ i, |u i 0| ≤ B)
    (hF : ∀ i t, t ∈ Ioc 0 T → |F i t| ≤ κ * B)
    (heq : ∀ i t, t ∈ Ioc 0 T → HasDerivAt (u i)
      (diffusion w (fun j => u j t) i - κ * u i t + F i t) t) :
    ∀ i t, t ∈ Icc 0 T → |u i t| ≤ B := by
  have plus := upper hw hT hκ u F hc (fun i => (le_abs_self _).trans (h0 i))
    (fun i t ht => (le_abs_self _).trans (hF i t ht)) heq
  have minus := upper hw hT hκ (fun i s => -u i s) (fun i s => -F i s)
    (fun i => (hc i).neg) (fun i => (neg_le_abs _).trans (h0 i))
    (fun i t ht => (neg_le_abs _).trans (hF i t ht)) (by
      intro i t ht
      have e := (heq i t ht).neg
      rw [neg w (fun j => u j t) i]
      convert e using 1
      ring)
  intro i t ht
  exact abs_le.mpr ⟨neg_le.mp (minus i t ht), plus i t ht⟩

end NonLocalLib.Kernel.FiniteDiffusion
