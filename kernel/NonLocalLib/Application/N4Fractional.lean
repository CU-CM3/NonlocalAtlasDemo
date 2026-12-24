module

public import NonLocalLib.Application.N4
public import NonLocalLib.Kernel.BondCompact
public import NonLocalLib.Kernel.FractionalSymbol
public import NonLocalLib.Kernel.WeakMinimum
public import NonLocalLib.Kernel.WeakForm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

open MeasureTheory Module Set Filter Topology NonLocalLib.Kernel NonLocalLib.Kernel.BondScale
open scoped RealInnerProductSpace

/-!
# N4 · Comparison for zero extensions, and the expanding-horizon limit

X is an ambient Euclidean space and z = y - x. The full and truncated
energies below omit the common positive normalization C(n,s)/2. The
truncated integral uses the physical ball, including interactions with
zero exterior values. Lemma 11 is proved directly by summing translations
until the support is disjoint and estimating the remaining tail.
-/

noncomputable section

namespace NonLocalLib.Application.N4.FractionalEnergy

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Nontrivial X]
    {s R L : ℝ} {u : X → ℝ}

def ball (R : ℝ) : Set X := {z | ‖z‖ ≤ R}

def outer (R : ℝ) : Set X := {z | R < ‖z‖}

def shell (R : ℝ) : Set X := {z | R / 2 < ‖z‖ ∧ ‖z‖ < R}

def q (s : ℝ) (u : X → ℝ) (z : X) :=
  Fractional.weight (2 * s) z * shift univ u z

def full (s : ℝ) (u : X → ℝ) := ∫ z, q s u z

def cut (s R : ℝ) (u : X → ℝ) := ∫ z in ball R, q s u z

def zeroOutside (L : ℝ) (u : X → ℝ) : Prop := ∀ x, L < ‖x‖ → u x = 0

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Nontrivial X] in
private theorem shellOpen (R : ℝ) : IsOpen (shell R : Set X) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

omit [InnerProductSpace ℝ X] [FiniteDimensional ℝ X] [Nontrivial X] in
private theorem ballSet (R : ℝ) : MeasurableSet (ball R : Set X) :=
  measurableSet_le measurable_norm measurable_const

omit [Nontrivial X] in
private theorem qpos (s : ℝ) (u : X → ℝ) (z : X) : 0 ≤ q s u z :=
  mul_nonneg (Fractional.weight_nonneg _ _) (shift_nonneg _ _ _)

private theorem tail (hs : 0 < s) (hs' : s < 1) (hr : 0 < R) :
    IntegrableOn (Fractional.weight (2 * s)) (outer R : Set X) := by
  have hm : MeasurableSet (outer R : Set X) := measurableSet_lt measurable_const measurable_norm
  let f := (outer R : Set X).indicator (fun _ => (1 : ℝ))
  have hh : Integrable (fun z : X => Fractional.weight (2 * s) z * f z) := by
    apply Fractional.quadratic_integrable hs hs' (f := f) (L := 1 / R ^ 2) (B := 1)
      (by positivity) zero_le_one (measurable_const.indicator hm).aestronglyMeasurable
    · intro z _
      by_cases hz : R < ‖z‖
      · rw [show f z = 1 from indicator_of_mem hz _, norm_one, one_div, inv_mul_eq_div]
        exact (one_le_div (by positivity : 0 < R ^ 2)).mpr (pow_le_pow_left₀ hr.le hz.le _)
      · rw [show f z = 0 from indicator_of_notMem hz _, norm_zero]
        positivity
    · intro z _
      by_cases hz : z ∈ outer R <;> simp [f, hz]
  rw [← integrable_indicator_iff hm]
  convert hh using 1
  funext z
  by_cases hz : z ∈ outer R <;> simp [f, hz]

private theorem shellWeight (hs : 0 < s) (hs' : s < 1) (hr : 0 < R) :
    0 < ∫ z : X in shell R, Fractional.weight (2 * s) z := by
  have hi := (tail (X := X) hs hs' (half_pos hr)).mono_set
    (show (shell R : Set X) ⊆ outer (R / 2) from fun _ h => h.1)
  rw [integral_pos_iff_support_of_nonneg (fun z => Fractional.weight_nonneg _ z) hi]
  have ne : (shell R : Set X).Nonempty := by
    obtain ⟨z, hz⟩ := (NormedSpace.sphere_nonempty (x := (0 : X)) (r := 3 * R / 4)).mpr
      (by positivity)
    rw [Metric.mem_sphere, dist_zero_right] at hz
    exact ⟨z, by dsimp [shell]; constructor <;> linarith⟩
  have incl : (shell R : Set X) ⊆ Function.support (Fractional.weight (2 * s)) := by
    intro z hz
    exact (Real.rpow_pos_of_pos ((half_pos hr).trans hz.1) _).ne'
  refine lt_of_lt_of_le ?_ (measure_mono incl)
  rw [Measure.restrict_apply_self]
  exact (shellOpen R).measure_pos _ ne

omit [Nontrivial X] in
private theorem outsideShift (hu : Square u) (out : zeroOutside L u) (z : X)
    (hz : 2 * L < ‖z‖) : mass u ≤ shift univ u z := by
  refine integral_mono hu.finite (hu.integrable MeasurableSet.univ z) fun x => ?_
  by_cases hx : L < ‖x‖
  · simpa [out _ hx] using sq_nonneg (increment univ u z x)
  · have h : L < ‖x + z‖ := by
      have hn := norm_sub_le (x + z) x
      rw [add_sub_cancel_left] at hn
      linarith
    simp [increment, out _ h]

/-- A single annulus inside the cutoff suffices to bound the total
mass. The integer number of translations depends only on R and L. -/
theorem poincare (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Nontrivial X]
    (hs : 0 < s) (hs' : s < 1) (hr : 0 < R) (hl : 0 < L) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : X → ℝ, Square u → zeroOutside L u →
      IntegrableOn (q s u) (ball R) → mass u ≤ B * cut s R u := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * L / (R / 2))
  have hp : 0 < (n : ℝ) := lt_trans (by positivity) hn
  have hn' : 0 < n := by exact_mod_cast hp
  let m := ∫ z : X in shell R, Fractional.weight (2 * s) z
  have hm : 0 < m := shellWeight hs hs' hr
  refine ⟨n ^ 2 / m, by positivity, ?_⟩
  intro u hu out finite
  have incl : (shell R : Set X) ⊆ ball R := fun _ h => h.2.le
  have si := (tail (X := X) hs hs' (half_pos hr)).mono_set
    (show (shell R : Set X) ⊆ outer (R / 2) from fun _ h => h.1)
  have b : mass u * m ≤ (n : ℝ) ^ 2 * ∫ z in shell R, q s u z := by
    unfold m
    rw [← integral_const_mul, ← integral_const_mul]
    refine integral_mono_ae (si.const_mul _) ((finite.mono_set incl).const_mul _) ?_
    filter_upwards [ae_restrict_mem (shellOpen R).measurableSet] with z hz
    have big : 2 * L < ‖n • z‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ n z, norm_smul_of_nonneg hp.le]
      exact ((div_lt_iff₀ (half_pos hr)).mp hn).trans (mul_lt_mul_of_pos_left hz.1 hp)
    have h := (outsideShift hu out _ big).trans
      (shift_mul hu MeasurableSet.univ (convex_univ) hn' z)
    change mass u * Fractional.weight (2 * s) z ≤ n ^ 2 * q s u z
    unfold q
    rw [mul_left_comm ((n : ℝ) ^ 2), mul_comm (mass u)]
    exact mul_le_mul_of_nonneg_left h (Fractional.weight_nonneg _ _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hm]
  exact b.trans (mul_le_mul_of_nonneg_left
    (setIntegral_mono_set finite (.of_forall (qpos _ _)) (.of_forall fun _ hx => incl hx))
    (sq_nonneg _))

private theorem tailBound (hu : Square u) (hs : 0 < s) (hs' : s < 1) (hr : 0 < R) :
    IntegrableOn (q s u) (outer R) ∧
      (∫ z in outer R, q s u z) ≤ (4 * ∫ z : X in outer R, Fractional.weight (2 * s) z) * mass u := by
  have h := (tail (X := X) hs hs' hr).mul_const (4 * mass u)
  have bound (z : X) : q s u z ≤ Fractional.weight (2 * s) z * (4 * mass u) :=
    mul_le_mul_of_nonneg_left (shift_bound hu MeasurableSet.univ z)
      (Fractional.weight_nonneg _ _)
  have m : Measurable (q s u) := (Fractional.weight_measurable _).mul
    (hu.meas_shift MeasurableSet.univ)
  have i : IntegrableOn (q s u) (outer R) := by
    apply h.mono' m.aestronglyMeasurable
    exact .of_forall fun z => (Real.norm_of_nonneg (qpos _ _ z)).trans_le (bound z)
  refine ⟨i, (integral_mono i h bound).trans_eq ?_⟩
  rw [integral_mul_const]
  ring

theorem finite_iff (hs : 0 < s) (hs' : s < 1) (hr : 0 < R) (hu : Square u) :
    IntegrableOn (q s u) (ball R) ↔ Integrable (q s u) := by
  refine ⟨fun i => ?_, fun h => h.integrableOn⟩
  have complement : (ball R : Set X)ᶜ = outer R := by ext z; simp [ball, outer]
  have both := i.union (tailBound hu hs hs' hr).1
  rwa [← complement, union_compl_self, integrableOn_univ] at both

omit [Nontrivial X] in
theorem cut_le (s R : ℝ) (u : X → ℝ) (h : Integrable (q s u)) : cut s R u ≤ full s u :=
  setIntegral_le_integral h (.of_forall (qpos _ _))

omit [Nontrivial X] in
theorem cut_mono (h : Integrable (q s u)) : Monotone fun R => cut s R u := by
  intro a b hab
  exact setIntegral_mono_set h.integrableOn (.of_forall (qpos _ _))
    (.of_forall fun _ hz => le_trans hz hab)

omit [Nontrivial X] in
theorem cut_limit (h : Integrable (q s u)) :
    Tendsto (fun R => cut s R u) atTop (𝓝 (full s u)) := by
  have lim := (truncatedEnergy (q s u) (fun z => ‖z‖) h (.of_forall (qpos _ _))
    measurable_norm id tendsto_id).2
  refine lim.congr' (.of_forall fun R => ?_)
  exact integral_indicator (ballSet R)

theorem comparison (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Nontrivial X]
    (hs : 0 < s) (hs' : s < 1) (hr : 0 < R) (hl : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : X → ℝ, Square u → zeroOutside L u →
      Integrable (q s u) → full s u ≤ C * cut s R u := by
  obtain ⟨B, hB, bound⟩ := poincare X hs hs' hr hl
  let T := 4 * ∫ z : X in outer R, Fractional.weight (2 * s) z
  have hT : 0 ≤ T := mul_nonneg (by norm_num) (integral_nonneg fun z => Fractional.weight_nonneg _ z)
  refine ⟨1 + T * B, by positivity, ?_⟩
  intro u hu out h
  have complement : (ball R : Set X)ᶜ = outer R := by ext z; simp [ball, outer]
  have b : (∫ z in outer R, q s u z) ≤ T * (B * cut s R u) :=
    (tailBound hu hs hs' hr).2.trans (mul_le_mul_of_nonneg_left (bound u hu out h.integrableOn) hT)
  unfold full
  rw [← integral_add_compl (ballSet R) h, complement, add_mul, one_mul, mul_assoc]
  exact add_le_add_right b _

-- claim: N4-result-2@1
/-- Lemma 11, p. 1372. For zero extensions supported inside the
ball of radius L, the same constant works for every cutoff ≥ 1.
The norm is the square root of the fractional energy. Multiplication
of both norms by the same positive normalization preserves these bounds. -/
theorem equivalence (X : Type*) [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] [Nontrivial X]
    (hs : 0 < s) (hs' : s < 1) (hl : 0 < L) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : X → ℝ, Square u → zeroOutside L u →
      (∀ r ≥ (1 : ℝ), IntegrableOn (q s u) (ball r) ↔ Integrable (q s u)) ∧
      (Integrable (q s u) →
        (∀ r ≥ (1 : ℝ), Real.sqrt (cut s r u) ≤ Real.sqrt (full s u) ∧
          Real.sqrt (full s u) ≤ C * Real.sqrt (cut s r u)) ∧
        Tendsto (fun r => Real.sqrt (cut s r u)) atTop (𝓝 (Real.sqrt (full s u)))) := by
  obtain ⟨C, hC, b⟩ := comparison X hs hs' zero_lt_one hl
  refine ⟨Real.sqrt C, Real.sqrt_pos.mpr hC, ?_⟩
  intro u hu out
  refine ⟨fun r hr => finite_iff hs hs' (zero_lt_one.trans_le hr) hu,
    fun h => ⟨fun r hr => ⟨Real.sqrt_le_sqrt (cut_le _ _ _ h), ?_⟩, (cut_limit h).sqrt⟩⟩
  rw [← Real.sqrt_mul hC.le]
  exact Real.sqrt_le_sqrt ((b u hu out h).trans
    (mul_le_mul_of_nonneg_left (cut_mono h hr) hC.le))

#print axioms equivalence

open Variational

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The fractional energy realization. Fields use measurable zero
extensions. J forgets derivatives. D is their normalized signed difference
in (z,x) coordinates, where z = y - x. Its isometry is the definition of
the full energy norm. The scalar c is C(n,s)/2. -/
structure Realization (E X : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X] (s L : ℝ) where
  hs : 0 < s
  hs' : s < 1
  hl : 0 < L
  c : ℝ
  hc : 0 < c
  J : E →L[ℝ] Lp ℝ 2 (volume : Measure X)
  D : E →ₗᵢ[ℝ] Lp ℝ 2 ((volume : Measure X).prod (volume : Measure X))
  field : E → X → ℝ
  square : ∀ u, Square (field u)
  repr : ∀ u, ⇑(J u) =ᵐ[volume] field u
  out : ∀ u, zeroOutside L (field u)
  difference : ∀ u, ∀ᵐ p ∂(volume : Measure X).prod (volume : Measure X),
    D u p = Real.sqrt (c * Fractional.weight (2*s) p.1) * (field u (p.2 + p.1) - field u p.2)

namespace Realization

variable (F : Realization E X s L)

def A : E →L[ℝ] E →L[ℝ] ℝ :=
  (pivotLoad F.D.toContinuousLinearMap).comp F.D.toContinuousLinearMap

def B (r : ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  let C := (WeakForm.restrictL ((volume : Measure X).prod (volume : Measure X))
    {p | ‖p.1‖ ≤ r}).comp F.D.toContinuousLinearMap
  (pivotLoad C).comp C

omit [Nontrivial X] in
private theorem normA (x : E) : F.A x x = ‖x‖ ^ 2 :=
  (F.D.inner_map_map x x).trans (real_inner_self_eq_norm_sq x)

omit [Nontrivial X] in
private theorem symA (x y : E) : F.A x y = F.A y x :=
  real_inner_comm (F.D y) (F.D x)

omit [Nontrivial X] in
private theorem symB (r : ℝ) (x y : E) : F.B r x y = F.B r y x := by
  let C := WeakForm.restrictL ((volume : Measure X).prod (volume : Measure X))
    {p | ‖p.1‖ ≤ r}
  exact real_inner_comm (C (F.D y)) (C (F.D x))

omit [Nontrivial X] in
theorem coerciveA : IsCoercive F.A := by
  refine ⟨1, one_pos, fun x => ?_⟩
  rw [F.normA, one_mul, sq]

omit [Nontrivial X] in
private theorem slice (x : E) : ∀ᵐ z,
    (∫ y, ⟪F.D x (z,y), F.D x (z,y)⟫) = F.c * q s (F.field x) z := by
  filter_upwards [Measure.ae_ae_of_ae_prod (F.difference x)] with z hz
  unfold q shift
  rw [← mul_assoc, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hz] with y hy
  rw [Real.inner_apply, ← sq, hy, mul_pow,
    Real.sq_sqrt (mul_nonneg F.hc.le (Fractional.weight_nonneg _ _))]
  simp [increment]

omit [Nontrivial X] in
theorem fullFormula (x : E) : Integrable (q s (F.field x)) ∧ F.A x x = F.c * full s (F.field x) := by
  have int := L2.integrable_inner (𝕜 := ℝ) (F.D x) (F.D x)
  constructor
  · have h : Integrable (fun z => F.c * q s (F.field x) z) :=
      int.integral_prod_left.congr (F.slice x)
    simpa only [← mul_assoc, inv_mul_cancel₀ F.hc.ne', one_mul] using h.const_mul F.c⁻¹
  · change ⟪F.D x, F.D x⟫ = _
    rw [L2.inner_def, integral_prod _ int, full, ← integral_const_mul]
    exact integral_congr_ae (F.slice x)

omit [Nontrivial X] in
theorem cutFormula (r : ℝ) (x : E) : F.B r x x = F.c * cut s r (F.field x) := by
  let μ := (volume : Measure X).prod (volume : Measure X)
  let U := {p : X × X | ‖p.1‖ ≤ r}
  let f (p : X × X) := ⟪F.D x p, F.D x p⟫
  have m : MeasurableSet U := measurableSet_le measurable_fst.norm measurable_const
  have i : Integrable (U.indicator f) μ := (L2.integrable_inner _ _).indicator m
  have eq : F.B r x x = ∫ p in U, f p ∂μ := by
    change ⟪WeakForm.restrictL μ U (F.D x), WeakForm.restrictL μ U (F.D x)⟫ = _
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [WeakForm.restrictL_coe U (F.D x)] with p hp
    rw [hp]
  rw [eq, ← integral_indicator m, integral_prod _ i, cut,
    ← integral_indicator (ballSet r), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [F.slice x] with z hz
  by_cases h : ‖z‖ ≤ r
  · simpa [U, f, ball, h, indicator] using hz
  · simp [U, ball, h, indicator]

omit [Nontrivial X] in
private theorem dominated (r : ℝ) (x : E) : F.B r x x ≤ F.A x x := by
  obtain ⟨hi, he⟩ := F.fullFormula x
  rw [F.cutFormula, he]
  exact mul_le_mul_of_nonneg_left (cut_le _ _ _ hi) F.hc.le

omit [Nontrivial X] in
private theorem tailLimit (x : E) :
    Tendsto (fun r => F.B r x x) atTop (𝓝 (F.A x x)) := by
  obtain ⟨hi, he⟩ := F.fullFormula x
  simp_rw [F.cutFormula, he]
  exact (cut_limit hi).const_mul _

theorem lower (hr : 0 < R) :
    ∃ a : ℝ, 0 < a ∧ ∀ r ≥ R, ∀ x : E, a * ‖x‖ ^ 2 ≤ F.B r x x := by
  obtain ⟨C, hc, bound⟩ := comparison X F.hs F.hs' hr F.hl
  refine ⟨C⁻¹, inv_pos.mpr hc, fun r h x => ?_⟩
  obtain ⟨hi, he⟩ := F.fullFormula x
  rw [← F.normA, he, F.cutFormula, inv_mul_le_iff₀ hc, mul_left_comm C]
  apply mul_le_mul_of_nonneg_left _ F.hc.le
  exact (bound _ (F.square x) (F.out x) hi).trans (mul_le_mul_of_nonneg_left (cut_mono hi h) hc.le)

theorem coerciveB (hr : 0 < R) : IsCoercive (F.B R) := by
  obtain ⟨a, ha, h⟩ := F.lower hr
  refine ⟨a, ha, fun x => ?_⟩
  rw [mul_assoc, ← sq]
  exact h R le_rfl x

variable [CompleteSpace E]

/-- The load on the energy space is the L² pairing with the extension. -/
def load (f : Lp ℝ 2 (volume : Measure X)) := pivotLoad F.J f

def solution (f : Lp ℝ 2 (volume : Measure X)) :=
  solve F.A F.coerciveA (F.load f)

/-- The value at nonpositive radii is immaterial to the limit. -/
def truncated (f : Lp ℝ 2 (volume : Measure X)) (r : ℝ) :=
  if h : 0 < r then solve (F.B r) (F.coerciveB h) (F.load f) else 0

-- claim: N4-result-4@1
/-- Theorem 14, pp. 1373–1374. Existence and uniqueness at every
positive radius and at infinity, and convergence in the full energy
norm and in L², the two components of Hˢ for the zero extensions. -/
theorem continuous (f : Lp ℝ 2 (volume : Measure X)) :
    (∀ r : ℝ, 0 < r → ∃! u, ∀ v, F.B r u v = ⟪f, F.J v⟫) ∧
    (∃! u, ∀ v, F.A u v = ⟪f, F.J v⟫) ∧
    (∀ r : ℝ, 0 < r → ∀ v, F.B r (F.truncated f r) v = ⟪f, F.J v⟫) ∧
    (∀ v, F.A (F.solution f) v = ⟪f, F.J v⟫) ∧
    Tendsto (F.truncated f) atTop (𝓝 (F.solution f)) ∧
    Tendsto (fun r => F.J (F.truncated f r)) atTop (𝓝 (F.J (F.solution f))) := by
  obtain ⟨a, ha, h⟩ := F.lower zero_lt_one
  have pos (r : ℝ) : 0 < max 1 r := zero_lt_one.trans_le (le_max_left _ _)
  have large : Tendsto (fun r : ℝ => max 1 r) atTop atTop :=
    tendsto_atTop_mono (fun r => le_max_right _ _) tendsto_id
  have lim := (continuousLimit F.A (fun r => F.B (max 1 r)) F.coerciveA
    (fun r => F.coerciveB (pos r)) F.symA (fun r => F.symB _) F.normA
    (fun r => F.dominated _) ha (fun r => h _ (le_max_left _ _))
    (fun x => (F.tailLimit x).comp large) (F.load f)).2.2
  have trueLim : Tendsto (F.truncated f) atTop (𝓝 (F.solution f)) := by
    refine lim.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
    simp only [truncated, dite_eq_left (zero_lt_one.trans_le hr), max_eq_right hr]
  refine ⟨fun r hr => Variational.existsUnique _ (F.coerciveB hr) (F.load f),
    Variational.existsUnique _ F.coerciveA (F.load f), ?_,
    pivotSolution_apply F.J F.A F.coerciveA f, trueLim,
    (F.J.continuous.tendsto _).comp trueLim⟩
  intro r hr v
  rw [truncated, dite_eq_left hr]
  exact pivotSolution_apply F.J _ _ _ _

#print axioms continuous

-- claim: N4-result-1@2
/-- Theorem 16, p. 1375. Simultaneous limits with no coupling between
the increasing radii and the refinement. The spaces are conforming
with (14), so the exact fractional solution has trial approximants.
Any path of radii tending to infinity is eventually at least one. -/
theorem simultaneous {ι : Type*} {l : Filter ι} (R : ι → ℝ)
    (large : Tendsto R l atTop) (W : ι → Submodule ℝ E) [∀ i, CompleteSpace (W i)]
    (dense : ∀ x : E, ∃ v : ι → E, (∀ i, v i ∈ W i) ∧ Tendsto v l (𝓝 x))
    (f : Lp ℝ 2 (volume : Measure X)) (w : ι → E) (trial : ∀ i, w i ∈ W i)
    (weak : ∀ᶠ i in l, ∀ v ∈ W i, F.B (R i) (w i) v = ⟪f, F.J v⟫) :
    Tendsto w l (𝓝 (F.solution f)) ∧
    Tendsto (fun i => F.J (w i)) l (𝓝 (F.J (F.solution f))) := by
  obtain ⟨a, ha, h⟩ := F.lower zero_lt_one
  let r (i : ι) := max 1 (R i)
  have pos (i) : 0 < r i := zero_lt_one.trans_le (le_max_left _ _)
  have limit : Tendsto r l atTop := tendsto_atTop_mono (fun i => le_max_right _ _) large
  have hB (i) := F.coerciveB (pos i)
  let g (i) := (galerkin (F.B (r i)) (hB i) (W i) (F.load f) : E)
  have lim : Tendsto g l (𝓝 (F.solution f)) := jointLimit F.A (fun i => F.B (r i))
    F.coerciveA hB F.symA (fun i => F.symB _) F.normA (fun i => F.dominated _)
    ha (fun i => h _ (le_max_left _ _)) (fun x => (F.tailLimit x).comp limit)
    (F.load f) W (dense _)
  have same : Tendsto w l (𝓝 (F.solution f)) := by
    refine lim.congr' ?_
    filter_upwards [large.eventually (eventually_ge_atTop 1), weak] with i hi eq
    have member : g i ∈ W i := (galerkin (F.B (r i)) (hB i) (W i) (F.load f)).property
    have hm := (W i).sub_mem member (trial i)
    have hg : F.B (r i) (g i) (g i - w i) = ⟪f, F.J (g i - w i)⟫ :=
      galerkin_apply _ (hB i) (W i) (F.load f) _ hm
    have hw : F.B (r i) (w i) (g i - w i) = ⟪f, F.J (g i - w i)⟫ := by
      rw [show r i = R i from max_eq_right hi]
      exact eq _ hm
    have close := h (r i) (le_max_left _ _) (g i - w i)
    rw [map_sub, F.symB _ _ (g i), F.symB _ _ (w i), hg, hw, sub_self] at close
    have zero := le_antisymm close (mul_nonneg ha.le (sq_nonneg _))
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      ((mul_eq_zero.mp zero).resolve_left ha.ne')))
  exact ⟨same, (F.J.continuous.tendsto _).comp same⟩

#print axioms simultaneous

omit [Nontrivial X] [CompleteSpace E] in
private theorem scatterBound {r : ℝ} (hr : 0 < r) (x : E) :
    scatter univ (F.field x) r ≤
      (r ^ finrank ℝ X * r ^ (2 * s)) * full s (F.field x) := by
  let g (z : X) := if ‖z‖ ≤ r then shift univ (F.field x) z else 0
  let b := r ^ finrank ℝ X * r ^ (2 * s)
  have bp : 0 ≤ b := by unfold b; positivity
  have bound (z : X) : g z ≤ b * q s (F.field x) z := by
    by_cases hz : ‖z‖ ≤ r
    · simp only [g, ite_eq_left hz]
      by_cases h0 : z = 0
      · rw [h0, shift_zero]
        exact mul_nonneg bp (qpos _ _ _)
      have hp := norm_pos_iff.mpr h0
      have one : 1 ≤ b * Fractional.weight (2 * s) z := by
        unfold b Fractional.weight
        rw [← Real.rpow_natCast, ← Real.rpow_add hr, show -(finrank ℝ X : ℝ) - 2 * s = -((finrank ℝ X : ℝ) + 2 * s) by ring, Real.rpow_neg hp.le,
          ← div_eq_mul_inv]
        exact (one_le_div (Real.rpow_pos_of_pos hp _)).mpr
          (Real.rpow_le_rpow hp.le hz (by have := F.hs; positivity))
      unfold q
      rw [← mul_assoc]
      exact le_mul_of_one_le_left (shift_nonneg _ _ _) one
    · simp only [g, ite_eq_right hz]
      exact mul_nonneg bp (qpos _ _ _)
  have i := (F.fullFormula x).1.const_mul b
  have ig : Integrable g := by
    have m : Measurable g := Measurable.ite (ballSet r)
      ((F.square x).meas_shift MeasurableSet.univ) measurable_const
    apply i.mono' m.aestronglyMeasurable
    refine .of_forall fun z => ?_
    have hg : 0 ≤ g z := by unfold g; split <;> [exact shift_nonneg _ _ _; exact le_rfl]
    rw [Real.norm_of_nonneg hg]
    exact bound z
  unfold full
  rw [← integral_const_mul]
  exact integral_mono ig i bound

omit [Nontrivial X] in
private theorem closedImage (t : ℝ) (ht : 0 ≤ t) :
    IsClosed (F.J '' Metric.closedBall 0 t) := by
  apply isClosed_of_closure_subset
  intro y hy
  let K := Metric.closedBall (0 : E) t
  let H := (pivotLoad F.J).comp F.J
  let f := pivotLoad F.J y
  let objective (z : E) := H z z / 2 - f z
  have sym (z w : E) : H z w = H w z := real_inner_comm (F.J w) (F.J z)
  have pos (z : E) : 0 ≤ H z z := show 0 ≤ ⟪F.J z, F.J z⟫ from real_inner_self_nonneg
  obtain ⟨z, hz, opt⟩ := WeakMinimum.minimum (K := K) Metric.isClosed_closedBall
    (convex_closedBall _ _) objective (Metric.mem_closedBall_self ht)
    (R := t) (fun x hx _ => by simpa [K, Metric.mem_closedBall] using hx)
    ((WeakMinimum.quadratic H sym pos f).lowerSemicontinuousOn _)
  have formula (w : E) : ‖F.J w - y‖ ^ 2 = 2 * objective w + ‖y‖ ^ 2 := by
    change ‖F.J w - y‖ ^ 2 = 2 * (⟪F.J w, F.J w⟫ / 2 - ⟪y, F.J w⟫) + ‖y‖ ^ 2
    rw [norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_comm y (F.J w)]
    ring
  let closed := {q | ‖F.J z - y‖ ^ 2 ≤ ‖q - y‖ ^ 2}
  have subset : F.J '' K ⊆ closed := by
    rintro _ ⟨w, hw, rfl⟩
    change ‖F.J z - y‖ ^ 2 ≤ ‖F.J w - y‖ ^ 2
    rw [formula, formula]
    linarith only [isMinOn_iff.mp opt w hw]
  have hc : IsClosed closed := isClosed_le continuous_const
    (((continuous_id.sub continuous_const).norm).pow 2)
  have hit : ‖F.J z - y‖ ^ 2 ≤ ‖y - y‖ ^ 2 := closure_minimal subset hc hy
  rw [sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hit
  exact ⟨z, hz, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hit (sq_nonneg _))))⟩

omit [Nontrivial X] [CompleteSpace E] in
private theorem sampleBound (x : E) {S : Set X} (finite : volume S ≠ ⊤) :
    |∫ z in S, F.field x z| ≤ volume.real S + mass (F.field x) := by
  have one : IntegrableOn (fun _ : X => (1 : ℝ)) S := integrableOn_const finite
  have h := (F.square x).finite
  have both : IntegrableOn (fun z => 1 + F.field x z ^ 2) S := one.add h.integrableOn
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le both (.of_forall fun z => ?_)).trans ?_
  · rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith only [sq_nonneg (F.field x z + 1 / 2), sq_nonneg (F.field x z - 1 / 2)]
  · rw [integral_add one h.integrableOn, setIntegral_const, smul_eq_mul, mul_one]
    exact add_le_add_right (setIntegral_le_integral h (.of_forall fun _ => sq_nonneg _)) _

omit [CompleteSpace E] in
private theorem finiteSamples (t : ℝ) :
    TotallyBounded (F.J '' Metric.closedBall 0 t) := by
  let K := Metric.closedBall (0 : X) L
  let κ := volume.real (Metric.ball (0 : X) 1) / 2 ^ finrank ℝ X
  have reg : Regular univ K κ := regular_space Metric.isClosed_closedBall.measurableSet
    Metric.isBounded_closedBall
  have pos := reg.pos
  let P := t ^ 2 / F.c
  have bound (x : E) (hx : x ∈ Metric.closedBall 0 t) : full s (F.field x) ≤ P := by
    rw [Metric.mem_closedBall, dist_zero_right] at hx
    unfold P
    rw [le_div_iff₀ F.hc, mul_comm, ← (F.fullFormula x).2, F.normA]
    exact pow_le_pow_left₀ (norm_nonneg _) hx _
  obtain ⟨B, hB, p⟩ := poincare X F.hs F.hs' zero_lt_one F.hl
  have massBound (x : E) (hx : x ∈ Metric.closedBall 0 t) : mass (F.field x) ≤ B * P := by
    have hi := (F.fullFormula x).1
    exact (p _ (F.square x) (F.out x) hi.integrableOn).trans
      (mul_le_mul_of_nonneg_left ((cut_le _ _ _ hi).trans (bound _ hx)) hB.le)
  have out (x : E) (z : X) (hz : z ∉ K) : F.field x z = 0 := by
    apply F.out
    simpa [K, Metric.mem_closedBall] using hz
  apply Metric.totallyBounded_iff.mpr
  intro ε hε
  have idlim : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have expo : 0 < 2 * s := by have := F.hs; positivity
  have power : Tendsto (fun r => r ^ (2 * s)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [Real.zero_rpow expo.ne'] using idlim.rpow_const (Or.inr expo.le)
  have small : Tendsto (fun r => 8 * P / κ * r ^ (2 * s) + 4 * volume.real K * r ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (power.const_mul (8 * P / κ)).add ((idlim.pow 2).const_mul (4 * volume.real K))
  have unit : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ∈ Ioc 0 1 := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨r, hr, little⟩ := (unit.and (small.eventually
    (gt_mem_nhds (sq_pos_of_pos hε)))).exists
  obtain ⟨T, centers, finite, cover⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_closedBall (0 : X) L).totallyBounded _ (half_pos hr.1)
  let : Fintype T := finite.fintype
  let a (x : E) (i : T) := ∫ y in tests univ r i.val, F.field x y
  let b (i : T) := volume.real (tests univ r i.val) + B * P
  have bounded : TotallyBounded (a '' Metric.closedBall 0 t) := by
    apply (isCompact_univ_pi (s := fun i => Icc (-(b i)) (b i))
      (fun _ => isCompact_Icc)).totallyBounded.subset
    rintro _ ⟨x, hx, rfl⟩ i _
    exact abs_le.mp ((F.sampleBound x (tests_finite univ r i.val)).trans
      (add_le_add_right (massBound x hx) _))
  let η := r * (κ * r ^ finrank ℝ X)
  have hp : 0 < η := mul_pos hr.1 (mul_pos pos (pow_pos hr.1 _))
  obtain ⟨Y, sub, fin, net⟩ := Metric.finite_approx_of_totallyBounded bounded _ hp
  have reps : ∀ y : Y, ∃ x ∈ Metric.closedBall 0 t, a x = y.val := fun y => sub y.property
  choose v hv eq using reps
  have : Finite Y := fin.to_subtype
  refine ⟨range (fun i => F.J (v i)), finite_range _, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy, close⟩ := mem_iUnion₂.mp (net (mem_image_of_mem _ hx))
  let i : Y := ⟨y, hy⟩
  refine mem_iUnion₂.mpr ⟨F.J (v i), mem_range_self i, ?_⟩
  have meet : dist (a x) (a (v i)) < η := by rw [eq]; exact close
  have near (z : X) (hz : z ∈ T) : |(∫ y in tests univ r z, F.field x y) -
      ∫ y in tests univ r z, F.field (v i) y| ≤ η := by
    simpa only [Real.dist_eq] using ((dist_pi_lt_iff hp).mp meet ⟨z, hz⟩).le
  have sc (w) (hw : w ∈ Metric.closedBall 0 t) : scatter univ (F.field w) r ≤
      (r ^ finrank ℝ X * r ^ (2 * s)) * P := by
    have := hr.1
    exact (F.scatterBound hr.1 w).trans (mul_le_mul_of_nonneg_left (bound w hw) (by positivity))
  have repr (w) : F.J w = (F.square w).asLp :=
    Lp.ext ((F.repr w).trans (F.square w).coe_asLp.symm)
  rw [Metric.mem_ball, repr x, repr (v i)]
  apply (sq_lt_sq₀ dist_nonneg hε.le).mp
  rw [dist_sq]
  apply lt_of_le_of_lt _ little
  have rp := hr.1
  apply le_of_mul_le_mul_left _ (mul_pos pos (pow_pos rp (finrank ℝ X)))
  refine (sample_global reg hr centers cover (F.square x) (F.square (v i))
    (out x) (out (v i)) near).trans ?_
  apply (add_le_add_left (mul_le_mul_of_nonneg_left
    (add_le_add (sc x hx) (sc _ (hv i))) (by norm_num : (0 : ℝ) ≤ 4)) _).trans
  apply le_of_eq
  field_simp
  ring

-- claim: N4-result-3@1
/-- Lemma 12, p. 1372. The sequence uses the common energy space
of Lemma 11. Uniform energy bounds imply precompactness in the
ambient L² and membership of every limit point in that same space.
The proof obtains compactness from finitely many local averages. -/
theorem compactness (r : ℕ → ℝ) (large : Tendsto r atTop atTop)
    (u : ℕ → E) {M : ℝ} (bound : ∀ n, F.B (r n) (u n) (u n) ≤ M) :
    IsCompact (closure (range (fun n => F.J (u n)))) ∧
    closure (range (fun n => F.J (u n))) ⊆ range F.J := by
  obtain ⟨a, ha, h⟩ := F.lower zero_lt_one
  obtain ⟨N, hN⟩ := eventually_atTop.mp (large.eventually (eventually_ge_atTop 1))
  let t := (∑ j ∈ Finset.range N, ‖u j‖) + Real.sqrt (M / a)
  have prefixNonneg : 0 ≤ ∑ j ∈ Finset.range N, ‖u j‖ :=
    Finset.sum_nonneg fun _ _ => norm_nonneg _
  have pos : 0 ≤ t := add_nonneg prefixNonneg (Real.sqrt_nonneg _)
  have inc : range (fun n => F.J (u n)) ⊆ F.J '' Metric.closedBall 0 t := by
    rintro _ ⟨n, rfl⟩
    refine ⟨u n, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases lt_or_ge n N with hn | hn
    · exact (Finset.single_le_sum (f := fun j => ‖u j‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hn)).trans
          (le_add_of_nonneg_right (Real.sqrt_nonneg _))
    · refine le_trans (Real.le_sqrt_of_sq_le ?_) (le_add_of_nonneg_left prefixNonneg)
      rw [le_div_iff₀ ha, mul_comm]
      exact (h _ (hN n hn) (u n)).trans (bound n)
  have closed := F.closedImage t pos
  have sub := closure_minimal inc closed
  exact ⟨((F.finiteSamples t).subset sub).isCompact_of_isClosed isClosed_closure,
    sub.trans (image_subset_range _ _)⟩

#print axioms compactness

end Realization

end NonLocalLib.Application.N4.FractionalEnergy

end
