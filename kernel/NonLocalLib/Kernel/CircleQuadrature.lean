module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Periodic trapezoidal inversion and aliasing

On the parametrized unit circle z = exp(-2πix), the monomial
z^(-k) is precisely the k-th Fourier character in x. The normalization
below uses one complete turn as the period. The coefficients can be
vectors in a complex Banach space.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.CircleQuadrature
open Filter Topology

abbrev Turn := AddCircle (1 : ℝ)

def step (N : ℕ) : Turn := ((1 / (N : ℝ) : ℝ) : Turn)

theorem primitive {N : ℕ} (hn : 0 < N) :
    IsPrimitiveRoot ((step N).toCircle : ℂ) N := by
  rw [← AddCircle.fourier_one, step, AddCircle.fourier_coe_apply]
  simpa [div_eq_mul_inv] using Complex.isPrimitiveRoot_exp N hn.ne'

theorem grid_monomial (N j : ℕ) (k : ℤ) :
    AddCircle.fourier k (j • step N) = (((step N).toCircle : ℂ) ^ k) ^ j := by
  rw [AddCircle.fourier_apply, smul_comm k j, AddCircle.toCircle_nsmul,
    AddCircle.toCircle_zsmul, Circle.coe_pow, Circle.coe_zpow]

theorem character_sum {N : ℕ} (hn : 0 < N) (d : ℤ) :
    (∑ j ∈ Finset.range N, AddCircle.fourier d (j • step N)) =
      if (N : ℤ) ∣ d then (N : ℂ) else 0 := by
  simp_rw [grid_monomial]
  have h := primitive hn
  split
  · next hd => simp [(h.zpow_eq_one_iff_dvd d).mpr hd]
  · next hd =>
    have he := (h.zpow_eq_one_iff_dvd (d * N)).mpr (dvd_mul_left _ _)
    rw [zpow_mul, zpow_natCast] at he
    rw [geom_sum_eq (mt (h.zpow_eq_one_iff_dvd d).mp hd), he, sub_self, zero_div]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {a : ℤ → E} {N : ℕ}

def series (a : ℤ → E) (x : Turn) : E :=
  ∑' k, AddCircle.fourier k x • a k

def trapezoid (N : ℕ) (m : ℤ) (F : Turn → E) : E :=
  ∑ j ∈ Finset.range N, ((N : ℂ)⁻¹ * AddCircle.fourier (-m) (j • step N)) • F (j • step N)

/-- Exact single-turn integral in the same normalization as the samples. -/
theorem inversion (ha : Summable fun k => ‖a k‖) (m : ℤ) :
    (∫ x : ℝ in (0 : ℝ)..1, AddCircle.fourier (-m) (x : Turn) • series a x) = a m := by
  have h := congrFun (AddCircle.fourierCoeff_tsum_fourier_smul (T := 1) ha) m
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0] at h
  simpa only [series, div_one, one_smul, zero_add] using h

/-- For any two-sided absolutely summable sequence, the rule returns
exactly all coefficients in the sampled residue class, including m. -/
theorem aliasing (ha : Summable fun k => ‖a k‖) (hn : 0 < N) (m : ℤ) :
    trapezoid N m (series a) = ∑' k, if (N : ℤ) ∣ k-m then a k else 0 := by
  let F := fun (j : ℕ) (k : ℤ) =>
    ((N : ℂ)⁻¹ * AddCircle.fourier (-m) (j • step N)) •
      (AddCircle.fourier k (j • step N) • a k)
  have hs (j : ℕ) : Summable (F j) := by
    apply Summable.const_smul
    apply Summable.of_norm
    simpa [norm_smul] using ha
  calc
    _ = ∑ j ∈ Finset.range N, ∑' k, F j k := by
      unfold trapezoid series F
      simp_rw [tsum_const_smul'']
    _ = ∑' k, ∑ j ∈ Finset.range N, F j k :=
      (Summable.tsum_finsetSum fun j _ => hs j).symm
    _ = _ := by
      apply tsum_congr
      intro k
      unfold F
      simp_rw [smul_smul, mul_assoc, ← AddCircle.fourier_add,
        show -m+k = k-m by omega]
      rw [← Finset.sum_smul, ← Finset.mul_sum, character_sum hn]
      split
      · rw [inv_mul_cancel₀ (by exact_mod_cast hn.ne'), one_smul]
      · rw [mul_zero, zero_smul]

theorem large_grid {k m : ℤ} (h : (k-m).natAbs < N) :
    (N : ℤ) ∣ k-m ↔ k = m := by
  rw [Int.ofNat_dvd_left]
  constructor
  · intro hd
    by_contra hne
    exact h.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hd)
  · rintro rfl
    simp

/-- A support band of radius strictly below N around m gives exactness. -/
theorem exact_of_gap (ha : Summable fun k => ‖a k‖) (hn : 0 < N) (m : ℤ)
    (hg : ∀ k, N ≤ (k-m).natAbs → a k = 0) :
    trapezoid N m (series a) = a m := by
  rw [aliasing ha hn, ← tsum_ite_eq m a]
  apply tsum_congr
  intro k
  rcases lt_or_ge (k-m).natAbs N with h | h
  · simp only [large_grid h]
  · simp [hg k h]

/-- The aliasing error consists of the two tails on the lattice of
spacing N. Both tails are present for a bilateral transform. -/
theorem alias_tails (ha : Summable fun k => ‖a k‖) (hn : 0 < N) (m : ℤ) :
    trapezoid N m (series a) - a m =
      ∑' j : ℕ, (a (m + (N : ℤ) * (↑j+1)) + a (m - (N : ℤ) * (↑j+1))) := by
  let g := fun d : ℤ => m + (N : ℤ) * d
  have hg : Function.Injective g := by
    intro d e h
    exact (Int.mul_eq_mul_left_iff (by exact_mod_cast hn.ne' : (N : ℤ) ≠ 0)).mp
      (add_left_cancel h)
  have he : trapezoid N m (series a) = ∑' d, a (g d) := by
    rw [aliasing ha hn]
    let F := fun k : ℤ => if (N : ℤ) ∣ k-m then a k else 0
    have hr : Function.support F ⊆ Set.range g := by
      intro k hk
      by_cases h : (N : ℤ) ∣ k-m
      · obtain ⟨d, hd⟩ := h
        exact ⟨d, by unfold g; rw [← hd, add_sub_cancel]⟩
      · exact False.elim (hk (ite_eq_right h))
    rw [← hg.tsum_eq hr]
    apply tsum_congr
    intro d
    exact ite_eq_left (by simp [g])
  have hs : Summable (fun d => a (g d)) := ha.of_norm.comp_injective hg
  have hp := hs.comp_injective (i := fun j : ℕ => (j : ℤ)) (by intro i j h; dsimp only at h; omega)
  have hn' := hs.comp_injective (i := fun j : ℕ => -((j : ℤ)+1)) (by intro i j h; dsimp only at h; omega)
  have hshift := hp.comp_injective (i := fun j : ℕ => j+1) (by intro i j h; dsimp only at h; omega)
  simp only [Function.comp_def] at hp hn' hshift
  rw [he, tsum_of_nat_of_neg_add_one hp hn', hp.tsum_eq_zero_add]
  simp only [g, Nat.cast_zero, mul_zero, add_zero, Nat.cast_add,
    Nat.cast_one, mul_neg, ← sub_eq_add_neg] at hshift hn' ⊢
  rw [Summable.tsum_add hshift hn']
  abel

/-- A geometric coefficient envelope gives an explicit quadrature
error. The bound applies independently to vectors of boundary values. -/
theorem geometric_error (ha : Summable fun k => ‖a k‖) (hn : 0 < N) (m : ℤ)
    {C q : ℝ} (hq : 0 ≤ q) (hq' : q < 1)
    (hb : ∀ k : ℤ, ‖a k‖ ≤ C * q ^ (k-m).natAbs) :
    ‖trapezoid N m (series a) - a m‖ ≤ 2 * C * q ^ N / (1 - q ^ N) := by
  rw [alias_tails ha hn]
  let F := fun j : ℕ => a (m + (N : ℤ) * (↑j+1)) + a (m - (N : ℤ) * (↑j+1))
  have h (j : ℕ) : ‖F j‖ ≤ 2 * C * q ^ N * (q ^ N)^j := by
    refine (norm_add_le _ _).trans ((add_le_add (hb _) (hb _)).trans ?_)
    rw [add_sub_cancel_left, sub_right_comm, sub_self, zero_sub, Int.natAbs_neg,
      Int.natAbs_mul, Int.natAbs_natCast, show ((j : ℤ)+1).natAbs = j+1 by omega,
      pow_mul, pow_succ]
    exact le_of_eq (by ring)
  have hs := (hasSum_geometric_of_lt_one (pow_nonneg hq N)
    (pow_lt_one₀ hq hq' hn.ne')).mul_left (2 * C * q ^ N)
  have hi := Summable.of_nonneg_of_le (fun j => norm_nonneg (F j)) h hs.summable
  rw [div_eq_mul_inv, ← hs.tsum_eq]
  exact (norm_tsum_le_tsum_norm hi).trans (hi.tsum_le_tsum h hs.summable)

theorem converges (ha : Summable fun k => ‖a k‖) (m : ℤ) :
    Tendsto (fun N => trapezoid N m (series a)) atTop (𝓝 (a m)) := by
  let F := fun (N : ℕ) (k : ℤ) => if (N : ℤ) ∣ k-m then a k else 0
  have hlim (k : ℤ) : Tendsto (fun N => F N k) atTop (𝓝 (if k = m then a k else 0)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (k-m).natAbs] with N h
    simp only [F, large_grid h]
  have hs := tendsto_tsum_of_dominated_convergence (f := F)
    (g := fun k => if k = m then a k else 0) ha hlim
    (Eventually.of_forall fun n k => by
      unfold F
      split
      · exact le_rfl
      · rw [norm_zero]
        exact norm_nonneg _)
  rw [tsum_ite_eq] at hs
  refine hs.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hn
  exact (aliasing ha hn m).symm

end NonLocalLib.Kernel.CircleQuadrature
