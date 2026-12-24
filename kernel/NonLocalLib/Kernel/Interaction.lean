module

public import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interaction regions, flux balance and scalar nonlocal energy

A flux is oriented from its first endpoint to its second. The interaction region
only describes edges starting in the interior. No geometric restriction is
imposed on edges starting outside it. The measure can be continuous or atomic.
-/

@[expose] public section

open MeasureTheory Function

noncomputable section

namespace NonLocalLib.Kernel.Interaction

variable {X E : Type*}

section Domain

variable [Zero E] {Ω Γ : Set X} {a : X → X → E}

/-- Exterior points reached by at least one nonzero interaction from the interior. -/
def collar (Ω : Set X) (a : X → X → E) : Set X :=
  {y | y ∉ Ω ∧ ∃ x ∈ Ω, a x y ≠ 0}

/-- An exterior cover of all interactions from Ω, possibly larger than the exact collar. -/
structure Covers (Ω Γ : Set X) (a : X → X → E) : Prop where
  disjoint : Disjoint Ω Γ
  outside : ∀ x ∈ Ω, ∀ y ∉ Ω ∪ Γ, a x y = 0

theorem covers_iff : Covers Ω Γ a ↔ Disjoint Ω Γ ∧ collar Ω a ⊆ Γ := by
  constructor
  · intro h
    refine ⟨h.disjoint, ?_⟩
    rintro y ⟨hy, x, hx, hxy⟩
    by_contra hn
    exact hxy (h.outside x hx y fun hu => hu.elim hy hn)
  · rintro ⟨hd, h⟩
    refine ⟨hd, ?_⟩
    intro x hx y hy
    by_contra hxy
    exact hy (Or.inr (h ⟨fun hi => hy (Or.inl hi), x, hx, hxy⟩))

theorem covers_collar (Ω : Set X) (a : X → X → E) : Covers Ω (collar Ω a) a :=
  covers_iff.mpr ⟨Set.disjoint_left.mpr (fun _ hx hy => hy.1 hx), Set.Subset.rfl⟩

/-- Applying an edgewise operation which preserves zero cannot enlarge the collar. -/
theorem Covers.of_zero {F : Type*} [Zero F] {b : X → X → F} (h : Covers Ω Γ a)
    (hb : ∀ x y, a x y = 0 → b x y = 0) : Covers Ω Γ b :=
  ⟨h.disjoint, fun x hx y hy => hb x y (h.outside x hx y hy)⟩

theorem covers_compl (Ω : Set X) (a : X → X → E) : Covers Ω Ωᶜ a :=
  covers_iff.mpr ⟨disjoint_compl_right, fun _ hy => hy.1⟩

theorem measurable_collar [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace E] [T1Space E] (hΩ : MeasurableSet Ω)
    (ha : ∀ x ∈ Ω, Continuous (a x)) : MeasurableSet (collar Ω a) := by
  have hset : collar Ω a = Ωᶜ ∩ ⋃ x ∈ Ω, {y | a x y ≠ 0} := by
    ext
    simp only [collar, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_iUnion,
      exists_prop]
  rw [hset]
  refine hΩ.compl.inter (isOpen_biUnion fun x hx => ?_).measurableSet
  exact isClosed_singleton.isOpen_compl.preimage (ha x hx)

variable [PseudoMetricSpace X]

/-- Open-ball convention. A kernel supported on closed balls may need the boundary as well. -/
def horizonCollar (Ω : Set X) (δ : ℝ) : Set X :=
  {y | y ∉ Ω ∧ ∃ x ∈ Ω, dist y x < δ}

theorem measurable_horizonCollar [MeasurableSpace X] [OpensMeasurableSpace X]
    (hΩ : MeasurableSet Ω) (δ : ℝ) : MeasurableSet (horizonCollar Ω δ) := by
  have hset : horizonCollar Ω δ = Ωᶜ ∩ ⋃ x ∈ Ω, Metric.ball x δ := by
    ext
    simp only [horizonCollar, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
      Set.mem_iUnion, Metric.mem_ball, exists_prop]
  rw [hset]
  exact hΩ.compl.inter (isOpen_biUnion fun _ _ => Metric.isOpen_ball).measurableSet

theorem covers_horizon {δ : ℝ} (Ω : Set X)
    (hr : ∀ x y, δ ≤ dist x y → a x y = 0) : Covers Ω (horizonCollar Ω δ) a := by
  refine covers_iff.mpr ⟨Set.disjoint_left.mpr (fun _ hx hy => hy.1 hx), ?_⟩
  rintro y ⟨hy, x, hx, hxy⟩
  exact ⟨hy, x, hx, lt_of_not_ge (fun h => hxy (hr x y (by rwa [dist_comm])))⟩

end Domain

section Flux

variable [MeasurableSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {μ ν : Measure X} {q : X → X → E} {Ω Γ : Set X}

/-- Aggregate an oriented flux in its second variable. -/
def net (μ : Measure X) (q : X → X → E) (x : X) : E := ∫ y, q x y ∂μ

omit [NormedSpace ℝ E] in
/-- Restrict only the second endpoint. This is used when testing with an interior measure. -/
theorem restrict_right [SFinite ν] (hq : Integrable (uncurry q) (μ.prod ν)) (s : Set X) :
    Integrable (uncurry q) (μ.prod (ν.restrict s)) :=
  hq.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)

/-- Pointwise decomposition. A section-integrability hypothesis makes both pieces honest
Bochner integrals. -/
theorem net_split (hs : Covers Ω Γ q) (hΓ : MeasurableSet Γ) {x : X} (hx : x ∈ Ω)
    (hq : Integrable (q x) μ) :
    net μ q x = net (μ.restrict Ω) q x + net (μ.restrict Γ) q x := by
  unfold net
  rw [← setIntegral_union hs.disjoint hΓ hq.integrableOn hq.integrableOn]
  exact (setIntegral_eq_integral_of_forall_compl_eq_zero (hs.outside x hx)).symm

variable [SFinite μ]

/-- No integrability is needed for edges whose first endpoint lies outside Ω. -/
theorem integral_net_split (hs : Covers Ω Γ q) (hΩ : MeasurableSet Ω) (hΓ : MeasurableSet Γ)
    (hq : Integrable (uncurry q) ((μ.restrict Ω).prod μ)) :
    (∫ x in Ω, net μ q x ∂μ) =
      (∫ x in Ω, net (μ.restrict Ω) q x ∂μ) +
      ∫ x in Ω, net (μ.restrict Γ) q x ∂μ := by
  have hin : Integrable (net (μ.restrict Ω) q) (μ.restrict Ω) :=
    (restrict_right hq Ω).integral_prod_left
  have hout : Integrable (net (μ.restrict Γ) q) (μ.restrict Ω) :=
    (restrict_right hq Γ).integral_prod_left
  rw [← integral_add hin hout]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hΩ, hq.prod_right_ae] with x hx hi
  exact net_split hs hΓ hx hi

/-- Fubini turns orientation reversal into the action-reaction law. -/
theorem exchange [SFinite ν] (hskew : ∀ x y, q y x = -q x y)
    (hq : Integrable (uncurry q) (μ.prod ν)) :
    (∫ x, net ν q x ∂μ) = -(∫ y, net μ q y ∂ν) := by
  unfold net
  rw [integral_integral_swap hq, ← integral_neg]
  apply integral_congr_ae
  filter_upwards with y
  rw [← integral_neg]
  apply integral_congr_ae
  filter_upwards with x
  exact hskew y x

/-- The total flux of all edges with both endpoints in the same volume vanishes. -/
theorem net_zero (hskew : ∀ x y, q y x = -q x y)
    (hq : Integrable (uncurry q) (μ.prod μ)) :
    (∫ x, net μ q x ∂μ) = 0 := by
  have h : (2 : ℝ) • (∫ x, net μ q x ∂μ) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp (exchange hskew hq)
  exact (smul_eq_zero.mp h).resolve_left two_ne_zero

/-- Volume/flux identity with the outer integral on the interior in both terms. -/
theorem gauss (hs : Covers Ω Γ q) (hΩ : MeasurableSet Ω) (hΓ : MeasurableSet Γ)
    (hskew : ∀ x y, q y x = -q x y)
    (hq : Integrable (uncurry q) ((μ.restrict Ω).prod μ)) :
    (∫ x in Ω, net μ q x ∂μ) = ∫ x in Ω, net (μ.restrict Γ) q x ∂μ := by
  rw [integral_net_split hs hΩ hΓ hq, net_zero hskew (restrict_right hq Ω), zero_add]

end Flux

section Directed

variable [NormedAddCommGroup E] {f : X → X → E}

/-- Difference of directed states. The state itself need not be antisymmetric. -/
def directed (f : X → X → E) (x y : X) : E := f x y - f y x

theorem directed_skew (f : X → X → E) (x y : X) : directed f y x = -directed f x y :=
  (neg_sub _ _).symm

variable [MeasurableSpace X] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure X} [SFinite μ] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {T : X → E →L[ℝ] F}

omit [CompleteSpace E] [SFinite μ] in
/-- Extending both directed fields by zero is valid for symmetric neighborhoods. -/
theorem directed_restrict {H : X → Set X} (hs : ∀ x y, x ∈ H y ↔ y ∈ H x)
    (hz : ∀ x y, y ∉ H x → f x y = 0) (x : X) :
    net (μ.restrict (H x)) (directed f) x = net μ (directed f) x := by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro y hy
  rw [directed, hz x y hy, hz y x (mt (hs x y).mp hy), sub_self]

/-- Test a directed force by a family of linear maps. Swapping the second
term places the difference on the tests. The output can be vector valued,
as for angular momentum. -/
theorem tested_exchange (hf : Integrable (uncurry (directed f)) (μ.prod μ))
    (hl : Integrable (fun z : X × X => T z.1 (f z.1 z.2)) (μ.prod μ))
    (hr : Integrable (fun z : X × X => T z.2 (f z.1 z.2)) (μ.prod μ)) :
    (∫ x, T x (net μ (directed f) x) ∂μ) =
      ∫ z : X × X, T z.1 (f z.1 z.2) - T z.2 (f z.1 z.2) ∂μ.prod μ := by
  let a := fun z : X × X => T z.1 (f z.1 z.2)
  let b := fun z : X × X => T z.2 (f z.1 z.2)
  have ha : Integrable a (μ.prod μ) := hl
  have hb : Integrable b (μ.prod μ) := hr
  have hs : Integrable (fun z => b z.swap) (μ.prod μ) := hb.swap
  calc
    _ = ∫ x, ∫ y, T x (directed f x y) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hf.prod_right_ae] with x hx
      exact ((T x).integral_comp_comm hx).symm
    _ = ∫ z, a z - b z.swap ∂μ.prod μ := by
      rw [integral_prod (fun z => a z - b z.swap) (ha.sub hs)]
      simp only [directed, map_sub, a, b, Prod.swap_prod_mk]
    _ = ∫ z, a z - b z ∂μ.prod μ := by
      rw [integral_sub ha hs, integral_sub ha hb, integral_prod_swap b]

end Directed

section Bounds

variable [MeasurableSpace X] {μ : Measure X}

/-- A weighted Cauchy–Schwarz estimate with a supplied upper bound on the
second moment. It also applies when the weight itself has infinite mass. -/
theorem weighted_square_bound {w f g : X → ℝ} {M : ℝ} (hM : 0 < M)
    (hw : ∀ x, 0 ≤ w x)
    (hf : Integrable (fun x => w x * f x ^ 2) μ)
    (hg : Integrable (fun x => w x * g x ^ 2) μ)
    (hfg : Integrable (fun x => w x * (f x * g x)) μ)
    (hmg : (∫ x, w x * g x ^ 2 ∂μ) ≤ M) :
    (∫ x, w x * (f x * g x) ∂μ) ^ 2 ≤ M * ∫ x, w x * f x ^ 2 ∂μ := by
  let t := (∫ x, w x * (f x * g x) ∂μ) / M
  have h : 0 ≤ ∫ x, w x * f x ^ 2 - (2 * t) * (w x * (f x * g x)) +
      t ^ 2 * (w x * g x ^ 2) ∂μ := by
    apply integral_nonneg
    intro x
    convert mul_nonneg (hw x) (sq_nonneg (f x - t * g x)) using 1
    ring
  have hdiff : Integrable (fun x => w x * f x ^ 2 - (2 * t) * (w x * (f x * g x))) μ :=
    hf.sub (hfg.const_mul _)
  rw [integral_add hdiff (hg.const_mul _),
    integral_sub hf (hfg.const_mul _), integral_const_mul, integral_const_mul] at h
  have h' := h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmg (sq_nonneg t)))
  unfold t at h'
  field_simp at h'
  simp only [mul_assoc] at h'
  linarith only [h']

/-- A scalar quantity dominated by the length of a vector jump has bounded
ordered-pair energy under a symmetric nonnegative kernel of bounded row mass. -/
theorem jump_bound [SFinite μ] [NormedAddCommGroup E] {u : X → E} {w j : X → X → ℝ}
    {M : ℝ} (hs : ∀ x y, w y x = w x y) (hp : ∀ x y, 0 ≤ w x y)
    (hm : ∀ᵐ x ∂μ, net μ w x ≤ M) (hj : ∀ x y, |j x y| ≤ ‖u x - u y‖)
    (hu : Integrable (fun x => ‖u x‖ ^ 2) μ)
    (hw : Integrable (fun z : X × X => w z.1 z.2 * ‖u z.1‖ ^ 2) (μ.prod μ))
    (he : Integrable (fun z : X × X => w z.1 z.2 * j z.1 z.2 ^ 2) (μ.prod μ)) :
    (∫ x, ∫ y, w x y * j x y ^ 2 ∂μ ∂μ) ≤ 4 * M * ∫ x, ‖u x‖ ^ 2 ∂μ := by
  let p := fun z : X × X => w z.1 z.2 * ‖u z.1‖ ^ 2
  have hi : Integrable p (μ.prod μ) := hw
  have hr : Integrable (fun z => p z.swap) (μ.prod μ) := hi.swap
  have hrow : (∫ z, p z ∂μ.prod μ) ≤ M * ∫ x, ‖u x‖ ^ 2 ∂μ := by
    rw [integral_prod p hi, ← integral_const_mul]
    apply integral_mono_ae hi.integral_prod_left (hu.const_mul M)
    filter_upwards [hm] with x hx
    change (∫ y, w x y * ‖u x‖ ^ 2 ∂μ) ≤ M * ‖u x‖ ^ 2
    rw [integral_mul_const]
    exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
  rw [← integral_prod _ he]
  calc
    _ ≤ ∫ z, (2 : ℝ) * (p z + p z.swap) ∂μ.prod μ := by
      apply integral_mono he ((hi.add hr).const_mul _)
      rintro ⟨x, y⟩
      change w x y * j x y ^ 2 ≤ 2 * (w x y * ‖u x‖ ^ 2 + w y x * ‖u y‖ ^ 2)
      rw [hs x y]
      have hsq : j x y ^ 2 ≤ 2 * (‖u x‖ ^ 2 + ‖u y‖ ^ 2) := by
        rw [← sq_abs]
        refine (pow_le_pow_left₀ (abs_nonneg _) ((hj x y).trans (norm_sub_le _ _)) 2).trans ?_
        nlinarith [sq_nonneg (‖u x‖ - ‖u y‖)]
      exact (mul_le_mul_of_nonneg_left hsq (hp x y)).trans_eq (by ring)
    _ ≤ _ := by
      rw [integral_const_mul, integral_add hi hr, integral_prod_swap p]
      linarith

end Bounds

namespace Scalar

/-! ## Symmetric scalar diffusion

The sign is positive: the point operator takes the difference u(x) − u(y).
The form uses one half because both orientations are integrated. -/

variable {k : X → X → ℝ} {u v : X → ℝ}

def bond (k : X → X → ℝ) (u : X → ℝ) (x y : X) : ℝ := k x y * (u x - u y)

theorem bond_skew (hk : ∀ x y, k y x = k x y) (u : X → ℝ) (x y : X) :
    bond k u y x = -bond k u x y := by
  rw [bond, bond, hk x y, ← neg_sub (u x), mul_neg]

def weighted (k : X → X → ℝ) (u v : X → ℝ) (x y : X) : ℝ := u x * bond k v x y

def density (k : X → X → ℝ) (u v : X → ℝ) (x y : X) : ℝ :=
  k x y * ((u x - u y) * (v x - v y))

theorem density_eq (hk : ∀ x y, k y x = k x y) (u v : X → ℝ) (x y : X) :
    density k u v x y = weighted k u v x y + weighted k u v y x := by
  rw [weighted, weighted, bond_skew hk v x y]
  unfold density bond
  ring

variable [MeasurableSpace X] {μ : Measure X}

/-- The bilinear form of the positive scalar operator under the half normalization. -/
def dirichlet (μ : Measure X) (k : X → X → ℝ) (u v : X → ℝ) : ℝ :=
  (1 / 2) * ∫ z : X × X, density k u v z.1 z.2 ∂μ.prod μ

theorem dirichlet_symm : dirichlet μ k u v = dirichlet μ k v u := by
  unfold dirichlet
  congr 1
  apply integral_congr_ae
  filter_upwards with z
  rw [density, density, mul_comm (u z.1 - u z.2)]

theorem dirichlet_nonneg (hk : ∀ x y, 0 ≤ k x y) : 0 ≤ dirichlet μ k u u := by
  apply mul_nonneg (half_pos zero_lt_one).le
  exact integral_nonneg fun z => mul_nonneg (hk z.1 z.2) (mul_self_nonneg _)

/-- Zero energy forces equality along almost every positive-weight edge.
Integrability is essential because a divergent Bochner integral is defined to be zero. -/
theorem dirichlet_eq_zero_iff (hk : ∀ x y, 0 ≤ k x y)
    (hi : Integrable (uncurry (density k u u)) (μ.prod μ)) :
    dirichlet μ k u u = 0 ↔ ∀ᵐ z ∂μ.prod μ, 0 < k z.1 z.2 → u z.1 = u z.2 := by
  have hp : 0 ≤ᵐ[μ.prod μ] uncurry (density k u u) :=
    ae_of_all _ fun z => mul_nonneg (hk z.1 z.2) (mul_self_nonneg _)
  change (1 / 2 : ℝ) * (∫ z, uncurry (density k u u) z ∂μ.prod μ) = 0 ↔ _
  rw [mul_eq_zero, or_iff_right (half_pos zero_lt_one).ne',
    integral_eq_zero_iff_of_nonneg_ae hp hi]
  constructor
  · intro h
    filter_upwards [h] with z hz
    intro hpos
    change k z.1 z.2 * ((u z.1 - u z.2) * (u z.1 - u z.2)) = 0 at hz
    exact sub_eq_zero.mp (mul_self_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hpos.ne'))
  · intro h
    filter_upwards [h] with z hz
    change k z.1 z.2 * ((u z.1 - u z.2) * (u z.1 - u z.2)) = 0
    rcases (hk z.1 z.2).eq_or_lt with he | he
    · rw [← he, zero_mul]
    · rw [hz he, sub_self, zero_mul, mul_zero]

variable [SFinite μ]

theorem integrable_density (hk : ∀ x y, k y x = k x y)
    (hi : Integrable (uncurry (weighted k u v)) (μ.prod μ)) :
    Integrable (uncurry (density k u v)) (μ.prod μ) := by
  apply (hi.add hi.swap).congr
  filter_upwards with z
  exact (density_eq hk u v z.1 z.2).symm

theorem dirichlet_eq (hk : ∀ x y, k y x = k x y)
    (hi : Integrable (uncurry (weighted k u v)) (μ.prod μ)) :
    dirichlet μ k u v = ∫ x, net μ (weighted k u v) x ∂μ := by
  let w := uncurry (weighted k u v)
  have hs : Integrable (fun z => w z.swap) (μ.prod μ) := hi.swap
  calc
    _ = (1 / 2) * ∫ z, w z + w z.swap ∂μ.prod μ := by
      unfold dirichlet
      congr 1
      apply integral_congr_ae
      filter_upwards with z
      exact density_eq hk u v z.1 z.2
    _ = ∫ z, w z ∂μ.prod μ := by
      have hw : Integrable w (μ.prod μ) := hi
      rw [integral_add hw hs, integral_prod_swap w]
      ring
    _ = _ := integral_prod w hi

theorem pairing (hk : ∀ x y, k y x = k x y)
    (hi : Integrable (uncurry (weighted k u v)) (μ.prod μ)) :
    (∫ x, u x * net μ (bond k v) x ∂μ) = dirichlet μ k u v := by
  rw [dirichlet_eq hk hi]
  simp only [net, weighted, integral_const_mul]

/-- If every interior point interacts with positive mass of the prescribed
zero collar, this mass supplies an explicit lower bound. The hypothesis is
an almost-everywhere bound on the collar integral, not merely connectivity. -/
theorem collar_bound {Ω Γ : Set X} {c : ℝ} (hs : Covers Ω Γ k) (hΩ : MeasurableSet Ω)
    (hΓ : MeasurableSet Γ) (hk : ∀ x y, k y x = k x y) (hp : ∀ x y, 0 ≤ k x y)
    (hzero : ∀ᵐ y ∂μ.restrict Γ, u y = 0)
    (hmass : ∀ᵐ x ∂μ.restrict Ω, c ≤ net (μ.restrict Γ) k x)
    (hu : Integrable (fun x => u x ^ 2) (μ.restrict Ω))
    (hi : Integrable (uncurry (weighted k u u)) ((μ.restrict Ω).prod μ)) :
    c * (∫ x in Ω, u x ^ 2 ∂μ) ≤ ∫ x in Ω, u x * net μ (bond k u) x ∂μ := by
  have hw : Covers Ω Γ (weighted k u u) := by
    apply hs.of_zero
    intro x y hxy
    simp [weighted, bond, hxy]
  have he : Integrable (net (μ.restrict Γ) (weighted k u u)) (μ.restrict Ω) :=
    (restrict_right hi Γ).integral_prod_left
  have hl : c * (∫ x in Ω, u x ^ 2 ∂μ) ≤
      ∫ x in Ω, net (μ.restrict Γ) (weighted k u u) x ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hu.const_mul c) he
    filter_upwards [hmass] with x hx
    refine (mul_le_mul_of_nonneg_right hx (sq_nonneg (u x))).trans_eq ?_
    unfold net
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hzero] with y hy
    rw [weighted, bond, hy]
    ring
  calc
    _ ≤ dirichlet (μ.restrict Ω) k u u + ∫ x in Ω, net (μ.restrict Γ) (weighted k u u) x ∂μ :=
      le_add_of_nonneg_of_le (dirichlet_nonneg hp) hl
    _ = ∫ x in Ω, net μ (weighted k u u) x ∂μ := by
      rw [dirichlet_eq hk (restrict_right hi Ω), integral_net_split hw hΩ hΓ hi]
    _ = _ := by simp only [net, weighted, integral_const_mul]

end Scalar

end NonLocalLib.Kernel.Interaction
