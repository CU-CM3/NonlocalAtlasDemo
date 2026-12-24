module

public import NonLocalLib.Kernel.SourceLimit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniqueness in a Dirichlet energy closure

The boundary input is a density property. Each ambient H¹ function
vanishing outside the open set is an L² limit of smooth interior tests
Cauchy in the Dirichlet energy. We use this input only to identify the
limit uniquely, after passing the nonlocal Poincaré inequality to the
local form on smooth tests. The density property cannot simply be taken
for granted on arbitrary open sets.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Laplacian
open scoped Classical ContDiff RealInnerProductSpace

namespace NonLocalLib.Kernel.SourceForm

open BondScale BondGraph Isotropic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ω : Set E} {u v : E → ℝ} {k : ℝ → ℝ} {C a c : ℝ} {r : ℕ → ℝ}
    {f g q : Lp ℝ 2 (volume : Measure E)}

local notation "X" => Lp ℝ 2 (volume : Measure E)

structure Interior (Ω : Set E) (v : E → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ v
  compact : HasCompactSupport v
  inside : tsupport v ⊆ Ω

theorem Interior.square (a : Interior Ω v) : Square v :=
  square_of_compact a.smooth.continuous a.compact

def localPair (Ω : Set E) (u v : E → ℝ) : ℝ := ∫ x in Ω, u x * (-(Δ v) x)

/-- A precise closure hypothesis on the boundary. For smooth interior
functions the quadratic form uses the negative Laplacian. -/
def TraceDensity (Ω : Set E) : Prop :=
  ∀ g : X, FirstOrder univ g → (∀ᵐ x ∂volume, x ∉ Ω → g x = 0) →
    ∃ (v : ℕ → E → ℝ) (hv : ∀ n, Interior Ω (v n)),
      Tendsto (fun n => (hv n).square.asLp) atTop (𝓝 g) ∧
      ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N,
        localPair Ω (v m - v n) (v m - v n) ≤ ε

theorem first_sub (a : FirstOrder univ g) (b : FirstOrder univ q) :
    FirstOrder univ (g - q) := by
  intro e he
  obtain ⟨d, hd⟩ := a e he
  obtain ⟨l, hl⟩ := b e he
  refine ⟨d - l, fun φ smooth supp inside => ?_⟩
  have test := square_of_compact smooth.continuous supp
  have der : Square (fun x => fderiv ℝ φ x e) := square_of_compact
    ((smooth.continuous_fderiv (by simp)).clm_apply continuous_const) (supp.fderiv_apply ℝ e)
  rw [← test_lp _ test, ← test_lp _ der, inner_sub_left, inner_sub_left,
    test_lp d test, test_lp l test, test_lp g der, test_lp q der,
    hd _ smooth supp inside, hl _ smooth supp inside]
  ring

theorem local_pair_eq (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (v₀ : Interior Ω v) :
    ∃ t : X, (∀ u : E → ℝ, ∀ hu : Square u, localPair Ω u v = ⟪hu.asLp, t⟫) ∧
      ∀ g : X, localPair Ω g v = ⟪g, t⟫ := by
  obtain ⟨M, b⟩ := Horizon.bounds v₀.smooth v₀.compact
  have sq := square_restricted o.measurableSet bounded (Horizon.continuous_laplacian b).neg
  have eq (u : E → ℝ) :
      localPair Ω u v = ∫ x, u x * Ω.indicator (-(Δ v)) x := by
    rw [localPair, ← integral_indicator o.measurableSet]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ Ω <;> simp [hx]
  exact ⟨sq.asLp, fun u hu => by rw [hu.test sq, eq],
    fun g => by rw [test_lp g sq, eq]⟩

theorem smooth_pair (core : Core k a c) (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (pos : ∀ n, 0 < r n) (lim : Tendsto r atTop (𝓝 0))
    (hu : Interior Ω u) (hv : Interior Ω v) :
    Tendsto (fun n => sourceBilinear Ω k (r n) u v) atTop (𝓝 (localPair Ω u v)) := by
  obtain ⟨M, b⟩ := Horizon.bounds hu.smooth hu.compact
  have tr (n : ℕ) : Trial Ω k (r n) u :=
    smooth_trial o.measurableSet p b (pos n) hu.compact hu.inside
  have t := test_limit core o bounded p hv.smooth hv.compact hv.inside pos lim tr
    (tendsto_const_nhds (x := hu.square.asLp))
  obtain ⟨z, eq, lp⟩ := local_pair_eq o bounded hv
  change Tendsto _ _ (𝓝 (localPair Ω hu.square.asLp v)) at t
  rwa [eq u hu.square, ← lp hu.square.asLp]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Interior.sub (h : Interior Ω v) (g : Interior Ω u) : Interior Ω (v - u) :=
  ⟨h.smooth.sub g.smooth, h.compact.sub g.compact,
    (tsupport_sub v u).trans (union_subset h.inside g.inside)⟩

theorem local_bound (core : Core k a c) (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (pos : ∀ n, 0 < r n) (lim : Tendsto r atTop (𝓝 0))
    (hC : 0 ≤ C) (est : ∀ n, Estimate Ω k (r n) C)
    (hv : Interior Ω v) (hu : Interior Ω u) :
    ‖hv.square.asLp‖ ^ 2 ≤ C * (localPair Ω (v - u) (v - u) + 2 * localPair Ω u v) := by
  have d := hv.sub hu
  have t := smooth_pair core o bounded p pos lim d d
  have z := smooth_pair core o bounded p pos lim hu hv
  apply ge_of_tendsto ((t.add (z.const_mul 2)).const_mul C)
  filter_upwards with n
  have adm {w : E → ℝ} (a : Interior Ω w) : Admissible univ Ω False k (r n) w := by
    obtain ⟨M, b⟩ := Horizon.bounds a.smooth a.compact
    exact (trial_iff core o.measurableSet p (pos n)).mp
      (smooth_trial o.measurableSet p b (pos n) a.compact a.inside)
  obtain ⟨x, hx⟩ := of_admissible MeasurableSet.univ p (pos n) bounded.measure_lt_top.ne (adm hv)
  obtain ⟨y, hy⟩ := of_admissible MeasurableSet.univ p (pos n) bounded.measure_lt_top.ne (adm hu)
  have diff : ⇑(observe _ (x - y)) =ᵐ[volume] v - u := by
    rw [map_sub]
    exact (Lp.coeFn_sub _ _).trans (hx.sub hy)
  rw [← source_apply o.measurableSet p (pos n) (adm d) (adm d) diff diff,
    ← source_apply o.measurableSet p (pos n) (adm hu) (adm hv) hy hx,
    ← lp_eq hv.square hx]
  apply (control o.measurableSet p (pos n) (est n) x).trans
  apply mul_le_mul_of_nonneg_left _ hC
  let F := sourceField o.measurableSet bounded.measure_lt_top.ne k (r n)
  rw [← field_squared, ← field_squared]
  change ‖F x‖ ^ 2 ≤ ‖F (x - y)‖ ^ 2 + 2 * ⟪F y, F x⟫
  rw [map_sub, norm_sub_sq_real, real_inner_comm (F y)]
  linarith only [sq_nonneg ‖F y‖]

/-- The density input and the Poincaré estimate identify the solution,
without assuming uniqueness of the limiting equation. -/
theorem Poisson.unique (left : Poisson Ω f g) (right : Poisson Ω f q)
    (core : Core k a c) (o : IsOpen Ω) (bounded : Bornology.IsBounded Ω)
    (p : Profile E k) (pos : ∀ n, 0 < r n) (lim : Tendsto r atTop (𝓝 0))
    (hC : 0 ≤ C) (est : ∀ n, Estimate Ω k (r n) C)
    (density : TraceDensity Ω) : g = q := by
  have out : ∀ᵐ x ∂volume, x ∉ Ω → (g - q) x = 0 := by
    filter_upwards [Lp.coeFn_sub g q, left.outside, right.outside] with x h hg hq
    intro hx
    rw [h, Pi.sub_apply, hg hx, hq hx, sub_zero]
  obtain ⟨v, hv, close, cauchy⟩ := density (g - q)
    (first_sub left.derivative right.derivative) out
  have zero (m : ℕ) : Tendsto (fun n => localPair Ω (v n) (v m)) atTop (𝓝 0) := by
    obtain ⟨t, eq, lp⟩ := local_pair_eq o bounded (hv m)
    have l : localPair Ω g (v m) = localPair Ω q (v m) :=
      (left.tests _ (hv m).smooth (hv m).compact (hv m).inside).trans
        (right.tests _ (hv m).smooth (hv m).compact (hv m).inside).symm
    have lim₀ := close.inner (𝕜 := ℝ) (tendsto_const_nhds (x := t))
    rw [inner_sub_left, ← lp g, ← lp q, l, sub_self] at lim₀
    simp_rw [fun n => eq _ (hv n).square]
    exact lim₀
  have small (ε : ℝ) (hε : 0 < ε) : ‖g - q‖ ^ 2 ≤ C * ε := by
    obtain ⟨N, step⟩ := cauchy ε hε
    apply le_of_tendsto (close.norm.pow 2)
    filter_upwards [eventually_ge_atTop N] with m hm
    have z := (((zero m).const_mul 2).const_add ε).const_mul C
    rw [mul_zero, add_zero] at z
    apply ge_of_tendsto z
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (local_bound core o bounded p pos lim hC est (hv m) (hv n)).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left (step m hm n hn) _) hC)
  have tend : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝 0) := by
    simpa only [mul_zero] using
      (show Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_mul C
  have nonpos : ‖g - q‖ ^ 2 ≤ 0 := by
    apply ge_of_tendsto tend
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact small ε hε
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm nonpos (sq_nonneg _))))

end NonLocalLib.Kernel.SourceForm
