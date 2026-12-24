module

public import NonLocalLib.Kernel.Energy
public import NonLocalLib.Kernel.Variational
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Successive orthogonal corrections

For an ordered list of closed trial spaces we record a decomposition
together with the cost of the projected tails. This avoids assuming a
direct sum or uniqueness of the individual components. Forward correction
and backward reconstruction yield the two variational bounds for the
Xu–Zikatanov identity.
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace

namespace NonLocalLib.Kernel.Corrections

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Energy projection onto one closed block. -/
def project (V : ClosedSubmodule ℝ E) : E →L[ℝ] E :=
  V.toSubmodule.starProjection

/-- The first space in the list corrects the error first. -/
def sweep : List (ClosedSubmodule ℝ E) → E →L[ℝ] E
  | [] => ContinuousLinearMap.id ℝ E
  | V :: W => (sweep W).comp (ContinuousLinearMap.id ℝ E - project V)

@[simp] theorem sweep_nil (x : E) : sweep [] x = x := rfl

@[simp] theorem sweep_cons (V : ClosedSubmodule ℝ E) (W : List (ClosedSubmodule ℝ E))
    (x : E) : sweep (V :: W) x = sweep W (x - project V x) := rfl

/-- Decompose a vector into a leading component v and an ordered tail y.
Each step charges the squared projection of the tail onto the leading space.
The empty list represents only zero and has zero cost. -/
inductive Decomposition : List (ClosedSubmodule ℝ E) → E → ℝ → Prop
  | nil : Decomposition [] 0 0
  | cons {V : ClosedSubmodule ℝ E} {W : List (ClosedSubmodule ℝ E)} {v y : E} {c : ℝ}
      (hv : v ∈ V) (tail : Decomposition W y c) :
      Decomposition (V :: W) (v + y) (‖project V y‖ ^ 2 + c)

variable {W : List (ClosedSubmodule ℝ E)} {x y v : E} {c : ℝ}

theorem Decomposition.nonneg (h : Decomposition W y c) : 0 ≤ c := by
  induction h with
  | nil => exact le_rfl
  | cons _ _ ih => exact add_nonneg (sq_nonneg _) ih

theorem Decomposition.smul (h : Decomposition W y c) (t : ℝ) :
    Decomposition W (t • y) (t ^ 2 * c) := by
  induction h with
  | nil => simpa only [smul_zero, mul_zero] using (nil (E := E))
  | @cons V W v y c hv _ ih =>
    have eq : ‖project V (t • y)‖ ^ 2 = t ^ 2 * ‖project V y‖ ^ 2 := by
      rw [map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    rw [smul_add, mul_add, ← eq]
    exact cons (V.smul_mem t hv) ih

theorem project_mem (V : ClosedSubmodule ℝ E) (x : E) : project V x ∈ V :=
  V.toSubmodule.starProjection_apply_mem x

theorem project_fixed (V : ClosedSubmodule ℝ E) (hv : v ∈ V) : project V v = v :=
  V.toSubmodule.starProjection_eq_self_iff.mpr hv

theorem residual_shift (V : ClosedSubmodule ℝ E) (hv : v ∈ V) (y : E) :
    (v + y) - project V (v + y) = y - project V y := by
  rw [map_add, project_fixed V hv, add_sub_add_left_eq_sub]

theorem norm_split (V : ClosedSubmodule ℝ E) (x : E) :
    ‖x‖ ^ 2 = ‖x - project V x‖ ^ 2 + ‖project V x‖ ^ 2 := by
  simpa only [sub_zero, project] using
    (Energy.projected V.toSubmodule x).pythagoras V.toSubmodule.zero_mem

theorem inner_split (V : ClosedSubmodule ℝ E) (x y : E) :
    ⟪x, y⟫ = ⟪x - project V x, y - project V y⟫ + ⟪project V x, project V y⟫ := by
  have h (p q : E) : ⟪p - project V p, project V q⟫ = 0 :=
    (Energy.projected V.toSubmodule p).orthogonal _ (project_mem V q)
  rw [inner_sub_right, h, sub_zero]
  have hh : ⟪project V x, y - project V y⟫ = 0 := by
    rw [real_inner_comm]
    exact h y x
  rw [inner_sub_left]
  rw [inner_sub_right] at hh
  linarith only [hh]

theorem residual_inner (V : ClosedSubmodule ℝ E) (x y : E) :
    ⟪x - project V x, y - project V y⟫ = ⟪x - project V x, y⟫ := by
  have h : ⟪x - project V x, project V y⟫ = 0 :=
    (Energy.projected V.toSubmodule x).orthogonal _ (project_mem V y)
  rw [inner_sub_right, h, sub_zero]

theorem residual_inner' (V : ClosedSubmodule ℝ E) (x y : E) :
    ⟪x - project V x, y - project V y⟫ = ⟪x, y - project V y⟫ := by
  rw [real_inner_comm, residual_inner, real_inner_comm]

theorem cost_split (V : ClosedSubmodule ℝ E) (hv : v ∈ V) (y : E) :
    ‖v + y‖ ^ 2 + ‖project V y‖ ^ 2 = ‖y‖ ^ 2 + ‖project V (v + y)‖ ^ 2 := by
  have e := norm_split V (v + y)
  rw [residual_shift V hv] at e
  linarith only [e, norm_split V y]

/-- The correction loss is dual to the energy plus projected-tail cost.
This bound holds for every admissible decomposition. -/
theorem Decomposition.dual (h : Decomposition W y c) (x : E) :
    2 * ⟪x, y⟫ ≤ ‖x‖ ^ 2 - ‖sweep W x‖ ^ 2 + ‖y‖ ^ 2 + c := by
  induction h generalizing x with
  | nil => simp
  | @cons V W v y c hv _ ih =>
    rw [sweep_cons, inner_split V x (v + y), residual_shift V hv, residual_inner]
    have sq := sq_nonneg ‖project V x - project V (v + y)‖
    rw [norm_sub_sq_real] at sq
    linarith only [ih (x - project V x), sq, cost_split V hv y, norm_split V x]

/-- Backward reconstruction attains the dual bound. The head is chosen
so that the full vector and x agree after projection to the first space. -/
theorem reconstruct (W : List (ClosedSubmodule ℝ E)) (x : E) :
    ∃ y c, Decomposition W y c ∧
      (∀ z, ⟪y, z⟫ = ⟪x, z⟫ - ⟪sweep W x, sweep W z⟫) ∧
      ‖y‖ ^ 2 + c = ‖x‖ ^ 2 - ‖sweep W x‖ ^ 2 := by
  induction W generalizing x with
  | nil => exact ⟨0, 0, .nil, by simp, by simp⟩
  | cons V W ih =>
    obtain ⟨y, c, decomp, pair, value⟩ := ih (x - project V x)
    let v := project V x - project V y
    have hv : v ∈ V := V.sub_mem (project_mem V x) (project_mem V y)
    have proj : project V (v + y) = project V x := by
      rw [map_add, project_fixed V hv]
      exact sub_add_cancel _ _
    refine ⟨v + y, _, .cons hv decomp, ?_, ?_⟩
    · intro z
      rw [sweep_cons, sweep_cons, inner_split V (v + y) z, residual_shift V hv,
        proj, residual_inner', pair, inner_split V x z]
      ring
    · have eq := cost_split V hv y
      rw [proj] at eq
      rw [sweep_cons]
      linarith only [eq, value, norm_split V x]

/-- Coverage means that each vector admits a sum of block components.
No bound on the price of such a decomposition is assumed. -/
def Covers (W : List (ClosedSubmodule ℝ E)) : Prop :=
  ∀ y, ∃ c, Decomposition W y c

/-- The unit ball of the correction loss is weakly bounded by duality
with arbitrary decompositions. Uniform boundedness makes it norm bounded. -/
theorem Covers.coercive (cover : Covers W) :
    ∃ a : ℝ, 0 < a ∧ a ≤ 1 ∧
      ∀ x, a * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖sweep W x‖ ^ 2 := by
  let S := {x : E // ‖x‖ ^ 2 - ‖sweep W x‖ ^ 2 ≤ 1}
  let T : S → E →L[ℝ] ℝ := fun z => innerSL ℝ z.val
  have pointwise (y : E) : ∃ C, ∀ z, ‖T z y‖ ≤ C := by
    obtain ⟨c, h⟩ := cover y
    refine ⟨(1 + ‖y‖ ^ 2 + c) / 2, fun z => ?_⟩
    change ‖⟪z.val, y⟫‖ ≤ _
    rw [Real.norm_eq_abs]
    have neg := h.dual (-z.val)
    rw [inner_neg_left, norm_neg, map_neg, norm_neg] at neg
    exact abs_le.mpr ⟨by linarith only [neg, z.property],
      by linarith only [h.dual z.val, z.property]⟩
  obtain ⟨M, bound⟩ := banach_steinhaus (g := T) pointwise
  let A := |M| + 1
  have ha : 1 ≤ A := le_add_of_nonneg_left (abs_nonneg M)
  have pos := zero_lt_one.trans_le ha
  have sq : 0 < A ^ 2 := pow_pos pos _
  refine ⟨(A ^ 2)⁻¹, inv_pos.mpr sq, inv_le_one_of_one_le₀ (one_le_pow₀ ha), fun x => ?_⟩
  by_cases eq : x = 0
  · simp [eq]
  have hx := norm_pos_iff.mpr eq
  let t := A / ‖x‖
  have ht := div_pos pos hx
  have gap : 1 < ‖t • x‖ ^ 2 - ‖sweep W (t • x)‖ ^ 2 := by
    by_contra! small
    have lim := bound ⟨t • x, small⟩
    change ‖innerSL ℝ (t • x)‖ ≤ M at lim
    rw [innerSL_apply_norm, norm_smul, Real.norm_of_nonneg ht.le, div_mul_cancel₀ A hx.ne'] at lim
    exact (not_lt_of_ge lim) ((le_abs_self M).trans_lt (lt_add_one _))
  rw [map_smul, norm_smul, norm_smul, Real.norm_of_nonneg ht.le,
    mul_pow, mul_pow, ← mul_sub] at gap
  rw [div_pow, div_mul_eq_mul_div, lt_div_iff₀ (pow_pos hx _), one_mul] at gap
  exact (inv_mul_le_iff₀ sq).mpr gap.le

/-- The form measuring one sweep's energy decrease. -/
def lossForm (W : List (ClosedSubmodule ℝ E)) : E →L[ℝ] E →L[ℝ] ℝ :=
  innerSL ℝ - (innerSL ℝ).bilinearComp (sweep W) (sweep W)

theorem lossForm_apply (W : List (ClosedSubmodule ℝ E)) (x y : E) :
    lossForm W x y = ⟪x, y⟫ - ⟪sweep W x, sweep W y⟫ := rfl

/-- Minimize the projected-tail cost by solving the coercive loss equation
and reconstructing the ordered decomposition backwards. -/
theorem Covers.minimizer (cover : Covers W) (y : E) :
    ∃ x c, Decomposition W y c ∧
      ‖y‖ ^ 2 + c = ⟪y, x⟫ ∧
      ⟪y, x⟫ = ‖x‖ ^ 2 - ‖sweep W x‖ ^ 2 ∧
      ∀ d, Decomposition W y d → c ≤ d := by
  obtain ⟨a, ha, _, bound⟩ := cover.coercive
  have h : IsCoercive (lossForm W) := by
    refine ⟨a, ha, fun x => ?_⟩
    rw [lossForm_apply, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
    simpa only [sq, mul_assoc] using bound x
  obtain ⟨x, hx, _⟩ := Variational.existsUnique (lossForm W) h (innerSL ℝ y)
  obtain ⟨z, c, hz, test, cost⟩ := reconstruct W x
  have eq : z = y := by
    apply ext_inner_right ℝ
    intro v
    rw [test, ← lossForm_apply, hx]
    rfl
  subst z
  have value := test x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at value
  refine ⟨x, c, hz, cost.trans value.symm, value, fun d hd => ?_⟩
  have a := hd.dual x
  rw [real_inner_comm] at a
  linarith only [a, value, cost]

/-- Algebraic sum of the ordered blocks. No closure is inserted at a
finite sum, since coverage asks for actual decompositions. -/
def blockSum : List (ClosedSubmodule ℝ E) → Submodule ℝ E
  | [] => ⊥
  | V :: W => V.toSubmodule ⊔ blockSum W

theorem decomposable (W : List (ClosedSubmodule ℝ E)) (y : E) :
    (∃ c, Decomposition W y c) ↔ y ∈ blockSum W := by
  induction W generalizing y with
  | nil =>
    rw [blockSum, Submodule.mem_bot]
    constructor
    · rintro ⟨c, d⟩
      cases d
      rfl
    · rintro rfl
      exact ⟨0, .nil⟩
  | cons V W ih =>
    rw [blockSum, Submodule.mem_sup]
    constructor
    · rintro ⟨c, d⟩
      cases d with
      | cons hv tail => exact ⟨_, hv, _, (ih _).mp ⟨_, tail⟩, rfl⟩
    · rintro ⟨v, hv, z, hz, rfl⟩
      obtain ⟨c, d⟩ := (ih z).mpr hz
      exact ⟨_, .cons hv d⟩

theorem covers_of_sum (full : blockSum W = ⊤) : Covers W := by
  intro y
  rw [decomposable, full]
  exact Submodule.mem_top

/-- Infimum of all projected-tail costs for the prescribed vector. -/
def price (W : List (ClosedSubmodule ℝ E)) (y : E) : ℝ :=
  sInf {c : ℝ | Decomposition W y c}

/-- The infimum is attained. The point x realizes the dual variational
problem and controls the cost by a coercivity estimate. -/
theorem Covers.price_spec (cover : Covers W) (y : E) :
    Decomposition W y (price W y) ∧
      ∃ x, ‖y‖ ^ 2 + price W y = ⟪y, x⟫ ∧
        ⟪y, x⟫ = ‖x‖ ^ 2 - ‖sweep W x‖ ^ 2 := by
  obtain ⟨x, c, d, val, norm, least⟩ := cover.minimizer y
  have h : IsLeast {d : ℝ | Decomposition W y d} c := ⟨d, fun t ht => least t ht⟩
  rw [price, h.csInf_eq]
  exact ⟨d, x, val, norm⟩

theorem Covers.price_bound (cover : Covers W) {a : ℝ} (ha : 0 < a)
    (loss : ∀ x, a * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖sweep W x‖ ^ 2) (y : E) :
    price W y ≤ (a⁻¹ - 1) * ‖y‖ ^ 2 := by
  obtain ⟨_, x, val, eq⟩ := cover.price_spec y
  have inner : ⟪y, x⟫ ≤ ‖y‖ * ‖x‖ := (le_abs_self _).trans (abs_real_inner_le_norm y x)
  have control := Variational.norm_le_div_of_energy x ha (norm_nonneg y)
    ((loss x).trans (eq.ge.trans inner))
  rw [div_eq_mul_inv] at control
  linarith only [val, inner.trans (mul_le_mul_of_nonneg_left control (norm_nonneg y))]

/-- Convert pointwise energy loss into an operator norm estimate. -/
theorem norm_of_loss {a : ℝ} (ha : a ≤ 1)
    (loss : ∀ x, a * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖sweep W x‖ ^ 2) :
    ‖sweep W‖ ^ 2 ≤ 1 - a := by
  have bound : ‖sweep W‖ ≤ Real.sqrt (1 - a) := by
    apply (sweep W).opNorm_le_bound (Real.sqrt_nonneg _)
    intro x
    apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, Real.sq_sqrt (sub_nonneg.mpr ha)]
    linarith only [loss x]
  exact (pow_le_pow_left₀ (norm_nonneg _) bound 2).trans_eq (Real.sq_sqrt (sub_nonneg.mpr ha))

/-- A stable choice of components suffices for a contraction estimate.
This direction needs no minimization or completeness of a sum. -/
theorem norm_of_decomposition {C : ℝ} (hC : 0 ≤ C)
    (stable : ∀ y, ∃ c, Decomposition W y c ∧ c ≤ C * ‖y‖ ^ 2) :
    ‖sweep W‖ ^ 2 ≤ 1 - (1 + C)⁻¹ := by
  let t := (1 + C)⁻¹
  have hp := add_pos_of_pos_of_nonneg zero_lt_one hC
  have ht : 0 < t := inv_pos.mpr hp
  apply norm_of_loss (inv_le_one_of_one_le₀ (le_add_of_nonneg_right hC))
  intro x
  obtain ⟨c, d, hc⟩ := stable (t • x)
  have bound := d.dual x
  rw [inner_smul_right, real_inner_self_eq_norm_sq] at bound
  rw [norm_smul, Real.norm_of_nonneg ht.le, mul_pow] at hc bound
  have cancel : (1 + C) * t ^ 2 = t := by
    rw [sq, ← mul_assoc]
    exact (congrArg (· * t) (mul_inv_cancel₀ hp.ne')).trans (one_mul t)
  change t * ‖x‖ ^ 2 ≤ _
  linarith only [hc, bound, congrArg (· * ‖x‖ ^ 2) cancel]

/-- Supremum of the minimal projected-tail costs on the unit sphere. -/
def constant (W : List (ClosedSubmodule ℝ E)) : ℝ :=
  sSup {c : ℝ | ∃ y, ‖y‖ = 1 ∧ price W y = c}

theorem Covers.bounded (cover : Covers W) :
    BddAbove {c : ℝ | ∃ y, ‖y‖ = 1 ∧ price W y = c} := by
  obtain ⟨a, ha, _, loss⟩ := cover.coercive
  refine ⟨a⁻¹ - 1, ?_⟩
  rintro c ⟨y, hy, rfl⟩
  simpa only [hy, one_pow, mul_one] using cover.price_bound ha loss y

theorem Covers.admissible (cover : Covers W) (y : E) :
    ∃ c, Decomposition W y c ∧ c ≤ constant W * ‖y‖ ^ 2 := by
  by_cases hy : y = 0
  · obtain ⟨c, h⟩ := cover y
    exact ⟨0, by simpa [hy] using h.smul 0, by simp [hy]⟩
  have pos := norm_pos_iff.mpr hy
  let z := ‖y‖⁻¹ • y
  have hz : ‖z‖ = 1 := by
    rw [show z = _ from rfl, norm_smul, Real.norm_of_nonneg (inv_pos.mpr pos).le,
      inv_mul_cancel₀ pos.ne']
  have bound : price W z ≤ constant W := le_csSup cover.bounded ⟨z, hz, rfl⟩
  have d := (cover.price_spec z).1.smul ‖y‖
  have back : ‖y‖ • z = y := smul_inv_smul₀ pos.ne' y
  rw [back] at d
  refine ⟨_, d, ?_⟩
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right bound (sq_nonneg _)

variable [Nontrivial E]

theorem Covers.constant_nonneg (cover : Covers W) : 0 ≤ constant W := by
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  obtain ⟨c, d, bound⟩ := cover.admissible y
  exact nonneg_of_mul_nonneg_left (d.nonneg.trans bound) (pow_pos (norm_pos_iff.mpr hy) 2)

/-- The exact Xu–Zikatanov identity, in an arbitrary nontrivial real Hilbert
space covered by a finite ordered family of closed subspaces. -/
theorem identity (full : blockSum W = ⊤) :
    ‖sweep W‖ ^ 2 = 1 - (1 + constant W)⁻¹ := by
  have cover := covers_of_sum full
  have pos : 0 < 1 + constant W := add_pos_of_pos_of_nonneg zero_lt_one cover.constant_nonneg
  have upper := norm_of_decomposition cover.constant_nonneg cover.admissible
  have gap : 0 < 1 - ‖sweep W‖ ^ 2 := by
    linarith only [upper, inv_pos.mpr pos]
  have lower (x : E) : (1 - ‖sweep W‖ ^ 2) * ‖x‖ ^ 2 ≤ ‖x‖ ^ 2 - ‖sweep W x‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) ((sweep W).le_opNorm x) 2
    rw [mul_pow] at h
    linarith only [h]
  have nonempty : {c : ℝ | ∃ y, ‖y‖ = 1 ∧ price W y = c}.Nonempty := by
    obtain ⟨y, hy⟩ := exists_ne (0 : E)
    have h := norm_pos_iff.mpr hy
    refine ⟨_, ‖y‖⁻¹ • y, ?_, rfl⟩
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr h).le, inv_mul_cancel₀ h.ne']
  have bound : constant W ≤ (1 - ‖sweep W‖ ^ 2)⁻¹ - 1 := by
    apply csSup_le nonempty
    rintro c ⟨y, hy, rfl⟩
    simpa only [hy, one_pow, mul_one] using cover.price_bound gap lower y
  have reciprocal := one_div_le_one_div_of_le pos
    (show 1 + constant W ≤ (1 - ‖sweep W‖ ^ 2)⁻¹ from by linarith only [bound])
  rw [one_div, one_div, inv_inv] at reciprocal
  exact le_antisymm upper (by linarith only [reciprocal])

end NonLocalLib.Kernel.Corrections
