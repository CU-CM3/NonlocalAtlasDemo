module

public import NonLocalLib.Application.N14GridBarrier
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# N14 · Stability of the two discrete Dirichlet schemes

Huang–Oberman, arXiv:1311.7691v3, §4, Definition 4.1 and Theorem 4.1, p. 15.
The sole use of the continuous equation is substitution of the load f at
the free nodes. A converging paired sum is enough to define each discrete
action. Only the difference is zero off the grid, so absolute convergence
of the separate exterior contributions need not be imposed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.N14.Quadrature

open NonLocalLib.Kernel.DiscreteComparison
open Filter Topology

/-- The grid of (4.2). -/
def grid (h : ℝ) : Finset ℤ := Finset.Ioo (-⌈1/h⌉) ⌈1/h⌉

theorem mem_grid {h : ℝ} (hh : 0 < h) (i : ℤ) :
    i ∈ grid h ↔ |(i:ℝ)*h| < 1 := by
  rw [grid, Finset.mem_Ioo, neg_lt, Int.lt_ceil, Int.lt_ceil, Int.cast_neg,
    lt_div_iff₀ hh, lt_div_iff₀ hh, neg_mul, abs_lt, neg_lt]

theorem grid_inhabited {h : ℝ} (hh : 0 < h) : (grid h).Nonempty :=
  ⟨0,(mem_grid hh 0).mpr (by simp)⟩

/-- Partial sums of (4.1), along even upper bounds on the distance index. -/
def action (q : Bool) (a h : ℝ) (u : ℤ → ℝ) (i : ℤ) (r : ℝ) : Prop :=
  Tendsto (fun N => ∑ k ∈ Finset.range N, block q a h u i k) atTop (𝓝 r)

theorem block_sub (q : Bool) (a h : ℝ) (u v : ℤ → ℝ) (i : ℤ) (k : ℕ) :
    block q a h (fun j => u j - v j) i k =
      block q a h u i k - block q a h v i k := by
  simp only [block, paired]
  ring

theorem subtract_rows {q : Bool} {a h : ℝ} (ha : 0 < a) (hb : a < 2) (hh : 0 < h)
    {u v : ℤ → ℝ} (he : ∀ j ∉ grid h, u j = v j)
    {i : ℤ} {r f : ℝ} (hu : action q a h u i r) (hv : action q a h v i f) :
    op (row q a h) shift (fun _ => 0) (fun j => u j - v j) i = r - f := by
  have hz : ∀ j ∉ grid h, u j - v j = 0 := fun j hj => sub_eq_zero.mpr (he j hj)
  have hext := summableExtend (x := i) (w := row q a h) (next := shift)
    (weight_sum q ha hb hh) (fun j => u j - v j) (grid h)
  rw [extend_eq hz] at hext
  apply tendsto_nhds_unique (row_to_blocks q a h _ _ hext).tendsto_sum_nat
  refine (Tendsto.sub hu hv).congr' (Eventually.of_forall fun N => ?_)
  simp only [block_sub, Finset.sum_sub_distrib]

-- claim: N14-t4-1@2
/-- Theorem 4.1, (4.8). For any 0 < α < 2 and all sufficiently small
mesh spacings, the linear and quadratic rules of §3 with the same exterior
values obey the factor-four error bound. Here f equals the continuous
operator on the free nodes by (FLD), v solves (FLDh), and d is the
discrete operator applied to the sampled continuous solution. The sign
of the residual follows Definition 4.1. This proves stability, without
requiring a specific rate of decay of the truncation error. -/
theorem maximum_error (q : Bool) {a : ℝ} (ha : 0 < a) (hb : a < 2) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ hh : 0 < h,
    ∀ (u f : ℝ → ℝ) (v d : ℤ → ℝ),
    (∀ i : ℤ, 1 ≤ |(i:ℝ)*h| → u (i*h) = v i) →
    (∀ i ∈ grid h, action q a h v i (f (i*h))) →
    (∀ i ∈ grid h, action q a h (fun j => u (j*h)) i (d i)) →
      maxNorm (grid h) (grid_inhabited hh) (fun i => u (i*h) - v i) ≤
      4 * maxNorm (grid h) (grid_inhabited hh) (fun i => f (i*h) - d i) := by
  filter_upwards [barrier_for_rule q ha hb] with h hbarr
  intro hh u f v d he hv hu
  let R := maxNorm (grid h) (grid_inhabited hh) (fun i => f (i*h) - d i)
  have sup (i : ℤ) (hi : i ∈ grid h) : |f (i*h) - d i| ≤ R :=
    Finset.le_sup' (fun j : ℤ => |f (j*h) - d j|) hi
  have hR : 0 ≤ R := by
    obtain ⟨i,hi⟩ := grid_inhabited hh
    exact (abs_nonneg _).trans (sup i hi)
  have hz (j : ℤ) (hj : j ∉ grid h) : u (j*h) = v j :=
    he j (le_of_not_gt fun H => hj ((mem_grid hh j).mpr H))
  have strict (i : ℤ) (hi : i ∈ grid h) : 0 < barrier h i :=
    lt_trans (by norm_num) (cap_interior ((mem_grid hh i).mp hi))
  apply Finset.sup'_le
  refine errorBound (w := row q a h) (next := shift) (q := fun _ => 0)
    (fun _ _ => weight_sum q ha hb hh) (fun _ _ => weight_nonneg q ha hb hh)
    hR strict (fun _ _ => cap_le _) (hbarr _ (mem_grid hh))
    (fun j hj => sub_eq_zero.mpr (hz j hj)) ?_
  intro i hi
  rw [subtract_rows ha hb hh hz (hu i hi) (hv i hi), abs_sub_comm]
  exact sup i hi

#print axioms maximum_error

end NonLocalLib.Application.N14.Quadrature
