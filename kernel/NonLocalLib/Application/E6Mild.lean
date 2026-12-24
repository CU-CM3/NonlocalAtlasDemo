module

public import NonLocalLib.Application.E6Jump
public import NonLocalLib.Kernel.ResolventStability
public import NonLocalLib.Application.E8Sobolev
public import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# E6 · The implicit formula and nonlinear limit for integrable data

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1104.0306v1 (2011),
Theorem 8.4 and (8.8), PDF p. 28.
SHA256 0e97ec416a842660760f7e0d31aa751537ec9835ac9c6c57074ed279eea639b1.

The input on bounded data is the jump resolvent, its implicit evolution
formula and continuity in time. Elliptic solvability and generation on
that smaller class remain separate results. Here contractivity of the
elliptic step is derived, then the Euler limit is extended to arbitrary
L¹ data. A second argument passes *both* pairings of (8.8) to the limit.
The matching of tests with fractional Laplacians is in E6MildTests.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Mild
open NonLocalLib.Kernel NonLocalLib.Kernel.ContractiveExtension NonLocalLib.Kernel.ImplicitFlow
open MeasureTheory Filter Topology Set Real
open scoped NNReal ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {m h M : ℝ}

abbrev Resolver (μ : Measure X) := ℝ → bounded μ → bounded μ

/-- The stationary equation uses bounded data and bounded finite-energy
tests in the natural trace space L^(1+1/m). -/
def Stationary (μ : Measure X) (κ : Measure (X × X)) (m : ℝ) (J : Resolver μ) : Prop :=
  ∀ h > 0, ∀ f : bounded μ, ∃ G,
    E6Jump.Step μ κ m h (J h f).val f.val G

variable {J : Resolver μ}

theorem Stationary.lip (hJ : Stationary μ κ m J) (hm : 0 < m) (hh : 0 < h) :
    LipschitzWith 1 (fun f : bounded μ => (J h f).val) := by
  have mono (f g : bounded μ) : directed (J h f).val (J h g).val ≤ directed f.val g.val := by
    obtain ⟨G,hG⟩ := hJ h hh f
    obtain ⟨H,hH⟩ := hJ h hh g
    rw [ContractiveExtension.integral,ContractiveExtension.integral]
    exact hG.gap hH hm hh (L1.integrable_coeFn _) (L1.integrable_coeFn _)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [NNReal.coe_one,one_mul,Subtype.dist_eq,ContractiveExtension.split,
    ContractiveExtension.split]
  exact add_le_add (mono f g) (mono g f)

def step (J : Resolver μ) (h : ℝ) : Lp ℝ 1 μ → Lp ℝ 1 μ :=
  (bounded_dense μ).extend (fun f => (J h f).val)

theorem Stationary.agree (hJ : Stationary μ κ m J) (hm : 0 < m) (hh : 0 < h)
    (f : bounded μ) (n : ℕ) :
    (step J h)^[n] f.val = ((J h)^[n] f).val := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',ih]
    exact (bounded_dense μ).extend_eq (hJ.lip hm hh).continuous _

def width (t : ℝ≥0) (n : ℕ) := (t : ℝ) / ((n:ℝ)+1)

def euler (J : Resolver μ) (t : ℝ≥0) (n : ℕ) := (step J (width t n))^[n+1]

def Mild (J : Resolver μ) (f : Lp ℝ 1 μ) (U : ℝ≥0 → Lp ℝ 1 μ) : Prop :=
  U 0 = f ∧ Continuous U ∧ ∀ t > 0,
    Tendsto (fun n => euler J t n f) atTop (𝓝 (U t))

structure BoundedFlow (κ : Measure (X × X)) (m : ℝ) (J : Resolver μ)
    (T : Flow (bounded μ)) : Prop where
  equation : Stationary μ κ m J
  time : ∀ f, Continuous (fun t => (T.run t f).val)
  limit : ∀ f : bounded μ, ∀ t > 0,
    Tendsto (fun n => ((J (width t n))^[n+1] f).val) atTop (𝓝 (T.run t f).val)

variable {T : Flow (bounded μ)}

theorem BoundedFlow.moving (hT : BoundedFlow κ m J T) (hm : 0 < m)
    {t : ℝ≥0} (ht : 0 < t) {g : ℕ → Lp ℝ 1 μ} {f : Lp ℝ 1 μ}
    (hg : Tendsto g atTop (𝓝 f)) :
    Tendsto (fun n => euler J t n (g n)) atTop (𝓝 (T.evolve t f)) := by
  have hw (n : ℕ) : 0 < width t n :=
    div_pos (NNReal.coe_pos.mpr ht) (by positivity)
  refine ResolventStability.moving (R := euler J t) (bounded_dense μ)
    (fun n => ?_) (T.lipschitz t) ?_ hg
  · have hl : LipschitzWith 1 (step J (width t n)) :=
      (bounded_dense μ).lipschitzWith_extend (hT.equation.lip hm (hw n))
    simpa only [one_pow,euler] using hl.iterate (n+1)
  · intro x hx
    let y : bounded μ := ⟨x,hx⟩
    change Tendsto (fun n => euler J t n y.val) atTop (𝓝 (T.evolve t y.val))
    rw [T.agree]
    unfold euler
    simp_rw [fun n => hT.equation.agree hm (hw n) y (n+1)]
    exact hT.limit y t ht

theorem BoundedFlow.mild (hT : BoundedFlow κ m J T) (hm : 0 < m)
    (f : Lp ℝ 1 μ) : Mild J f (fun t => T.evolve t f) :=
  ⟨T.zero f,T.time hT.time f,fun _ ht => hT.moving hm ht tendsto_const_nhds⟩

theorem Mild.unique {f : Lp ℝ 1 μ} {U V : ℝ≥0 → Lp ℝ 1 μ}
    (hu : Mild J f U) (hv : Mild J f V) : U = V := by
  funext t
  rcases (show 0 ≤ t from bot_le).eq_or_lt with ht|ht
  · rw [← ht,hu.1,hv.1]
  exact tendsto_nhds_unique (hu.2.2 t ht) (hv.2.2 t ht)

/-- Subadditivity applied separately to the two halves of the signed power. -/
theorem signed_diff (hm : 0 < m) (hm1 : m ≤ 1) (x y : ℝ) :
    |pressure m x - pressure m y| ≤ 2 * |x-y|^m := by
  have pos (a b : ℝ) : max a 0 ^ m ≤ max b 0 ^ m + |a-b|^m := by
    apply (rpow_le_rpow (le_max_right _ _)
      (show max a 0 ≤ max b 0 + |a-b| from max_le
        (by linarith only [le_abs_self (a-b),le_max_left b 0])
        (add_nonneg (le_max_right _ _) (abs_nonneg _))) hm.le).trans
    exact rpow_add_le_add_rpow (le_max_right _ _) (abs_nonneg _) hm.le hm1
  have one (a b : ℝ) : pressure m a - pressure m b ≤ 2 * |a-b|^m := by
    have neg := pos (-b) (-a)
    rw [show -b - -a = a-b by ring] at neg
    unfold pressure
    linarith only [pos a b,neg]
  rw [abs_le]
  have h₂ := one y x
  rw [abs_sub_comm y x] at h₂
  exact ⟨by linarith only [h₂],one x y⟩

theorem identity (x : ℝ) : pressure 1 x = x := by
  rw [pressure,rpow_one,rpow_one]
  rcases le_total 0 x with hx|hx
  · rw [max_eq_left hx,max_eq_right (neg_nonpos.mpr hx),sub_zero]
  · rw [max_eq_right hx,max_eq_left (neg_nonneg.mpr hx)]
    ring

structure Profile (μ : Measure X) (b : X → ℝ) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  finite : Integrable b μ
  bound : ∀ x, |b x| ≤ M
  mass : (∫ x, |b x| ∂μ) ≤ M

variable {b : X → ℝ}

def dual (μ : Measure X) (m : ℝ) (b : X → ℝ) (u : Lp ℝ 1 μ) :=
  ∫ x, pressure m (u x) * b x ∂μ

theorem envelope (hm : 0 < m) (hm1 : m ≤ 1) (hb : Profile μ b M)
    (u v : Lp ℝ 1 μ) {r : ℝ} (hr : 0 < r) (x : X) :
    |(pressure m (u x) - pressure m (v x)) * b x| ≤
      2 * r^m * (|b x| + M / r * |u x-v x|) := by
  rw [abs_mul]
  have hu := E8Sobolev.scale_bound (x := u x-v x) hm hm1 hr
  rw [rpow_one,rpow_one] at hu
  have hh := mul_le_mul_of_nonneg_right ((signed_diff hm hm1 (u x) (v x)).trans
    (mul_le_mul_of_nonneg_left hu (by norm_num))) (abs_nonneg (b x))
  refine hh.trans ?_
  have hv := mul_le_mul_of_nonneg_left (hb.bound x)
    (show 0 ≤ 2 * r^m * (|u x-v x| / r) by positivity)
  simp only [div_eq_mul_inv] at hv ⊢
  linarith only [hv]

theorem Profile.integrable (hb : Profile μ b M) (hm : 0 < m) (hm1 : m ≤ 1)
    (u : Lp ℝ 1 μ) : Integrable (fun x => pressure m (u x) * b x) μ := by
  have hc : Continuous (pressure m) :=
    ((continuous_rpow_const hm.le).comp (continuous_id.max continuous_const)).sub
      ((continuous_rpow_const hm.le).comp (continuous_id.neg.max continuous_const))
  have hi := L1.integrable_coeFn u
  have ha : Integrable (fun x => 2 * (|b x| + M * |u x|)) μ :=
    (hb.finite.abs.add (hi.abs.const_mul _)).const_mul _
  refine ha.mono' ((hc.comp_aestronglyMeasurable hi.aestronglyMeasurable).mul
    hb.finite.aestronglyMeasurable) ?_
  filter_upwards [Lp.coeFn_zero ℝ 1 μ] with x hx
  rw [Real.norm_eq_abs]
  simpa only [hx,Pi.zero_apply,pressure_zero,sub_zero,one_rpow,mul_one,div_one] using
    envelope hm hm1 hb u 0 one_pos x

theorem Profile.continuity (hb : Profile μ b M) (hm : 0 < m) (hm1 : m ≤ 1)
    (u v : Lp ℝ 1 μ) :
    |dual μ m b u - dual μ m b v| ≤ 4 * M * (dist u v)^m := by
  have hn := hb.nonneg
  rcases eq_or_ne u v with he|he
  · rw [he,sub_self,abs_zero]
    positivity
  have hr := dist_pos.mpr he
  have hi := L1.integrable_coeFn u
  have hj := L1.integrable_coeFn v
  have hd : Integrable (fun x => |u x-v x|) μ := (hi.sub hj).abs
  have heq : (∫ x, |u x-v x| ∂μ) = dist u v := by
    rw [dist_eq_norm,L1.norm_eq_integral_norm]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub u v] with x hx
    rw [hx,Real.norm_eq_abs]
    rfl
  have h₁ := hb.integrable hm hm1 u
  have h₂ := hb.integrable hm hm1 v
  have h₃ : Integrable (fun x => 2 * (dist u v)^m *
      (|b x| + M / dist u v * |u x-v x|)) μ :=
    (hb.finite.abs.add (hd.const_mul _)).const_mul _
  rw [dual,dual,← integral_sub h₁ h₂,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono (h₁.sub h₂).norm h₃ (fun x => ?_)).trans ?_
  · simp only [Pi.sub_apply,Real.norm_eq_abs,← sub_mul]
    exact envelope hm hm1 hb u v hr x
  rw [integral_const_mul,integral_add hb.finite.abs (hd.const_mul _),
    integral_const_mul,heq,div_mul_cancel₀ _ hr.ne']
  apply (mul_le_mul_of_nonneg_left (add_le_add hb.mass (le_refl M)) (by positivity)).trans_eq
  ring

variable {Y : Type*} [MeasurableSpace Y] {τ : Measure Y} [IsFiniteMeasure τ]

/-- The approximants need no common pointwise envelope on the spatial domain.
The scalar pairing converges uniformly in the outer variable. -/
theorem close_integrals {r : ℕ → Y → ℝ} {R : Y → ℝ} {k : ℕ → ℝ}
    (hi : ∀ n, Integrable (r n) τ)
    (hb : ∀ n t, |r n t - R t| ≤ k n)
    (hk : Tendsto k atTop (𝓝 0)) :
    Integrable R τ ∧ Tendsto (fun n => ∫ t, r n t ∂τ) atTop (𝓝 (∫ t, R t ∂τ)) := by
  have hp (t : Y) : Tendsto (fun n => r n t) atTop (𝓝 (R t)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hk.eventually (gt_mem_nhds hε)] with n hn
    rw [Real.dist_eq]
    exact (hb n t).trans_lt hn
  have hm : AEStronglyMeasurable R τ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun n => (hi n).aestronglyMeasurable)
      (Eventually.of_forall hp)
  have hR : Integrable R τ := by
    refine ((hi 0).abs.add (integrable_const (k 0))).mono' hm ?_
    refine Eventually.of_forall fun t => ?_
    rw [Real.norm_eq_abs,Pi.add_apply]
    linarith only [hb 0 t,abs_sub_abs_le_abs_sub (R t) (r 0 t),
      abs_sub_comm (R t) (r 0 t)]
  refine ⟨hR,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hk' : Tendsto (fun n => τ.real univ * k n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hk.const_mul (τ.real univ)
  filter_upwards [hk'.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq,← integral_sub (hi n) hR,← Real.norm_eq_abs]
  refine lt_of_le_of_lt ((norm_integral_le_integral_norm _).trans
    (integral_mono ((hi n).sub hR).norm (integrable_const (k n)) ?_)) ?_
  · intro t
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using hb n t
  · rw [integral_const,smul_eq_mul]
    exact hn

def value (μ : Measure X) (m : ℝ) (B : Y → X → ℝ) (s : Y → ℝ≥0)
    (U : ℝ≥0 → Lp ℝ 1 μ) (t : Y) := dual μ m (B t) (U (s t))

theorem pass (hm : 0 < m) (hm1 : m ≤ 1) {B : Y → X → ℝ}
    (hb : ∀ t, Profile μ (B t) M) (s : Y → ℝ≥0)
    {g : ℕ → bounded μ} {f : Lp ℝ 1 μ} (hg : Tendsto (fun n => (g n).val) atTop (𝓝 f))
    (hi : ∀ v, Integrable (value μ m B s (fun t => (T.run t v).val)) τ) :
    Integrable (value μ m B s (fun t => T.evolve t f)) τ ∧
    Tendsto (fun n => ∫ t, value μ m B s (fun r => (T.run r (g n)).val) t ∂τ)
      atTop (𝓝 (∫ t, value μ m B s (fun r => T.evolve r f) t ∂τ)) := by
  apply close_integrals (k := fun n => 4 * M * (dist (g n).val f)^m)
    (fun n => hi (g n))
  · intro n t
    dsimp only [value]
    rw [← T.agree]
    exact ((hb t).continuity hm hm1 _ _).trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow dist_nonneg (T.nonexpansive (s t) _ _) hm.le)
      (mul_nonneg (by norm_num) (hb t).nonneg))
  · have hdist := hg.dist (tendsto_const_nhds (x := f))
    rw [dist_self] at hdist
    simpa only [zero_rpow hm.ne',mul_zero] using
      (hdist.rpow_const (p := m) (Or.inr hm.le)).const_mul (4*M)

/-- The linear pairing uses exponent one. The function [identity] above
identifies the signed power of order one with the solution itself. -/
structure Equation (μ : Measure X) (τ : Measure Y) (m : ℝ) (A B : Y → X → ℝ)
    (s : Y → ℝ≥0) (U : ℝ≥0 → Lp ℝ 1 μ) : Prop where
  time : Integrable (value μ 1 A s U) τ
  space : Integrable (value μ m B s U) τ
  equality : (∫ t, value μ 1 A s U t ∂τ) = ∫ t, value μ m B s U t ∂τ

theorem transfer (hm : 0 < m) (hm1 : m ≤ 1) {A B : Y → X → ℝ} {L : ℝ}
    (ha : ∀ t, Profile μ (A t) L) (hb : ∀ t, Profile μ (B t) M) (s : Y → ℝ≥0)
    (eqn : ∀ v, Equation μ τ m A B s (fun t => (T.run t v).val))
    (f : Lp ℝ 1 μ) : Equation μ τ m A B s (fun t => T.evolve t f) := by
  obtain ⟨u,hu,th⟩ := mem_closure_iff_seq_limit.mp (bounded_dense μ f)
  let g : ℕ → bounded μ := fun n => ⟨u n,hu n⟩
  obtain ⟨hA,limA⟩ := pass (T := T) (g := g) one_pos le_rfl ha s th
    (fun v => (eqn v).time)
  obtain ⟨hB,limB⟩ := pass (T := T) (g := g) hm hm1 hb s th
    (fun v => (eqn v).space)
  exact ⟨hA,hB,tendsto_nhds_unique (limA.congr' (Eventually.of_forall
    (fun n => (eqn (g n)).equality))) limB⟩

#print axioms BoundedFlow.mild
#print axioms transfer

end NonLocalLib.Application.E6Mild
