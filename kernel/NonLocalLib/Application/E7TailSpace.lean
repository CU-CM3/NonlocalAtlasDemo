module

public import NonLocalLib.Application.E7TailBond
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E7 · Exponential planes and translated excess
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

def plane (B : ℝ) (e x : E) := B*exp ⟪e,x⟫
def cap (B η : ℝ) (e x : E) := plane B e x + η
def over (B η : ℝ) (e : E) (u : E → ℝ) (x : E) :=
  excess η (u x) (plane B e x)

structure Slice (L M : ℝ) (u : E → ℝ) : Prop where
  cont : Continuous u
  zero : Tendsto u (cocompact E) (𝓝 0)
  bounds : ∀ x, u x ∈ Icc 0 L
  int : Integrable u
  mass : (∫ x, u x) ≤ M

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem plane_shift (B : ℝ) (e x y : E) :
    plane B e (x+y) = plane B e x * exp ⟪e,y⟫ := by
  rw [plane,plane,inner_add_right,exp_add,mul_assoc]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem plane_pos (hB : 0 < B) (e x : E) : 0 < plane B e x := by
  unfold plane; positivity

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem over_cont (h : Continuous u) (B η : ℝ) (e : E) :
    Continuous (over B η e u) := by
  unfold over excess plane
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem over_compact (h : Tendsto u (cocompact E) (𝓝 0))
    (hB : 0 < B) (he : 0 < η) (e : E) : HasCompactSupport (over B η e u) := by
  obtain ⟨s,hs,hu⟩ := mem_cocompact.mp (h.eventually_lt_const he)
  apply HasCompactSupport.intro hs
  intro x hx
  have : u x < η := hu hx
  exact max_eq_right (sub_nonpos.mpr (this.le.trans (le_add_of_nonneg_left
    (plane_pos hB e x).le)))

omit [Nontrivial E] in
theorem Slice.test (hu : Slice L M u) (hB : 0 < B) (he : 0 < η) (e : E)
    (f : E → ℝ) (hf : Continuous f)
    (hs : ∀ x, over B η e u x = 0 → f x = 0) : Integrable f := by
  apply hf.integrable_of_hasCompactSupport
  exact HasCompactSupport.of_support_subset_isCompact (over_compact hu.zero hB he e)
    (fun x hx => subset_closure (show x ∈ Function.support (over B η e u) from
      fun eq => hx (hs x eq)))

omit [Nontrivial E] in
theorem Slice.work (hu : Slice L M u) (hB : 0 < B) (he : 0 < η) (e : E) :
    Integrable (fun x => u x * over B η e u x ^ 2) := by
  apply hu.test hB he e _ (hu.cont.mul ((over_cont hu.cont B η e).pow 2))
  intro x hx; simp [hx]

omit [Nontrivial E] in
theorem Slice.receipt (hu : Slice L M u) (hB : 0 < B) (he : 0 < η) (e : E)
    (c k μ g : ℝ) :
    Integrable (fun x => pickup c k μ η (plane B e x) g (over B η e u x)) := by
  apply hu.test hB he e
  · have ho := over_cont hu.cont B η e
    unfold pickup potential face plane
    fun_prop
  · intro x hx; simp [hx,pickup,potential]

#print axioms plane_shift
#print axioms plane_pos
#print axioms over_cont
#print axioms over_compact
#print axioms Slice.test
#print axioms Slice.work
#print axioms Slice.receipt

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

def transfer (c k μ η B : ℝ) (e : E) (u : E → ℝ) (y x : E) :=
  moved c k μ η (plane B e x) ⟪e,y⟫ (over B η e u x) (over B η e u (x+y))

def bond (c k μ η B : ℝ) (e : E) (u : E → ℝ) (y x : E) :=
  turns c k μ η (plane B e x) ⟪e,y⟫ (over B η e u x) (u x) (u (x+y)) (u (x-y))

def amount (B η : ℝ) (e : E) (u : E → ℝ) (x : E) :=
  u x * over B η e u x ^ 2

omit [Nontrivial E] in
theorem transfer_zero (hu : Slice L M u) (hB : 0 < B) (he : 0 < η)
    (e : E) (c k μ : ℝ) (y : E) : Integrable (transfer c k μ η B e u y) ∧
      (∫ x, transfer c k μ η B e u y x) = 0 := by
  let f := fun x => pickup c k μ η (plane B e x) ⟪e,y⟫ (over B η e u x)
  have hf : Integrable f := hu.receipt hB he e c k μ _
  have eq : transfer c k μ η B e u y = fun x => f (x+y) - f x := by
    funext x
    unfold f transfer moved pickup
    rw [plane_shift, mul_assoc (plane B e x), ← exp_add,add_neg_cancel,exp_zero,mul_one]
  rw [eq]
  refine ⟨(hf.comp_add_right y).sub hf,?_⟩
  rw [integral_sub (hf.comp_add_right y) hf,integral_add_right_eq_self,sub_self]

omit [Nontrivial E] in
theorem bond_int (hu : Slice L M u) (hB : 0 < B) (he : 0 < η)
    (e : E) (c k μ : ℝ) (y : E) : Integrable (bond c k μ η B e u y) := by
  apply hu.test hB he e
  · have ho := over_cont hu.cont B η e
    have h := hu.cont
    unfold bond turns push stroke plane
    fun_prop
  · intro x hx; simp [bond,turns,push,stroke,hx]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem side (u : E → ℝ) (hB : 0 < B) (hm : μ ∈ Icc 0 η)
    (hk : 0 ≤ k) (hg : |c*⟪e,y⟫| ≤ k) (x : E) :
    localFlux c k μ η (plane B e x) ⟪e,y⟫ (over B η e u x) * (u (x+y) - u x) ≤
      transfer c k μ η B e u y x +
        charge c k μ η (plane B e x) ⟪e,y⟫ (over B η e u x) := by
  apply local_step hk (plane_pos hB _ _).le hm rfl _ hg
  rw [← plane_shift]
  rfl

#print axioms transfer_zero
#print axioms bond_int
#print axioms side

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

def tariff (c k a L : ℝ) := 2 * bill c k * L * a^2

omit [Nontrivial E] in
theorem Slice.nn (hu : Slice L M u) : 0 ≤ L ∧ 0 ≤ M :=
  ⟨(hu.bounds 0).1.trans (hu.bounds 0).2,
    (integral_nonneg fun x => (hu.bounds x).1).trans hu.mass⟩

omit [Nontrivial E] in
theorem Slice.amount_nn (hu : Slice L M u) (B η : ℝ) (e x : E) :
    0 ≤ amount B η e u x := mul_nonneg (hu.bounds x).1 (sq_nonneg _)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem plane_dir (he : ‖e‖ ≤ a) (y : E) : |⟪e,y⟫| ≤ a*‖y‖ :=
  (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))

omit [Nontrivial E] in
theorem local_bound (hu : Slice L M u) (hB : 0 < B) (hm : μ ∈ Icc 0 η)
    (hc : 0 < c) (hk : 0 < k) (he : ‖e‖ ≤ a)
    (h₁ : a*‖y‖ ≤ 1) (h₂ : c*a*‖y‖ ≤ k) (x : E) :
    bond c k μ η B e u y x ≤
      transfer c k μ η B e u y x + transfer c k μ η B e u (-y) x +
        tariff c k a L * ‖y‖^2 * amount B η e u x := by
  have hd := plane_dir he y
  have ha := (norm_nonneg _).trans he
  have hg : |c*⟪e,y⟫| ≤ k := by
    rw [abs_mul,abs_of_pos hc]
    exact (mul_le_mul_of_nonneg_left hd hc.le).trans (by rwa [← mul_assoc])
  have hp := side u hB hm hk.le hg x
  have hn := side (y:=-y) (e:=e) (c:=c) u hB hm hk.le
    (by rw [inner_neg_right,mul_neg,abs_neg]; exact hg) x
  rw [inner_neg_right,← sub_eq_add_neg] at hn
  have hb := charge_pair hk.le hc.le (plane_pos hB e x).le hm (hu.bounds x)
    (rfl : over B η e u x = _) (hd.trans h₁)
  have hh : ⟪e,y⟫^2 ≤ a^2 * ‖y‖^2 := by
    rw [← mul_pow,sq_le_sq,abs_of_nonneg (show 0 ≤ a*‖y‖ by positivity)]
    exact hd
  have hpay : 0 ≤ 2 * bill c k * L * (u x * over B η e u x ^ 2) := by
    have := hu.nn.1
    have : 0 ≤ u x := (hu.bounds _).1
    unfold bill; positivity
  rw [bond,turns_eq]
  unfold tariff amount
  linarith only [hp,hn,hb.trans (mul_le_mul_of_nonneg_left hh hpay)]

omit [Nontrivial E] in
theorem near_sum (hu : Slice L M u) (hB : 0 < B) (hη : 0 < η) (hm : μ ∈ Icc 0 η)
    (hc : 0 < c) (hk : 0 < k) (he : ‖e‖ ≤ a)
    (h₁ : a*‖y‖ ≤ 1) (h₂ : c*a*‖y‖ ≤ k) :
    (∫ x, bond c k μ η B e u y x) ≤
      tariff c k a L * ‖y‖^2 * (∫ x, amount B η e u x) := by
  obtain ⟨hp,ep⟩ := transfer_zero hu hB hη e c k μ y
  obtain ⟨hn,en⟩ := transfer_zero hu hB hη e c k μ (-y)
  have hq : Integrable (amount B η e u) := hu.work hB hη e
  refine (integral_mono (bond_int hu hB hη e c k μ y)
    ((hp.add hn).add (hq.const_mul (tariff c k a L * ‖y‖^2)))
    (local_bound hu hB hm hc hk he h₁ h₂)).trans_eq ?_
  simp only [Pi.add_apply]
  have hh : Integrable (fun x => transfer c k μ η B e u y x + transfer c k μ η B e u (-y) x) := hp.add hn
  rw [integral_add hh (hq.const_mul _),integral_add hp hn,
    ep,en,zero_add,zero_add,integral_const_mul]

#print axioms Slice.nn
#print axioms Slice.amount_nn
#print axioms plane_dir
#print axioms local_bound
#print axioms near_sum

end NonLocalLib.Application.E7Fifth.Viscous

namespace NonLocalLib.Application.E7Fifth.Viscous
open MeasureTheory Filter Topology Set Metric Module Real
open E12Energy
open scoped NNReal ENNReal RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {a b c d k s r T t A B C L D M η δ μ α β : ℝ}
    {x y z e : E} {u : E → ℝ} {U : ℝ → E → ℝ}

variable {q h w v n g Q P F ρ ε m B₀ : ℝ} {ℓ : StrongDual ℝ E}

def visits (B η : ℝ) (e : E) (u : E → ℝ) (y x : E) :=
  amount B η e u x * (u (x+y) + u (x-y))

def visiting (B η : ℝ) (e : E) (u : E → ℝ) (y : E) :=
  ∫ x, visits B η e u y x

omit [Nontrivial E] in
theorem visits_int (hu : Slice L M u) (hB : 0 < B) (hη : 0 < η) (e y : E) :
    Integrable (visits B η e u y) := by
  apply hu.test hB hη e
  · have h := hu.cont
    have hh := over_cont hu.cont B η e
    unfold visits amount
    fun_prop
  · intro x hx; simp [hx,visits,amount]

omit [Nontrivial E] in
theorem visits_nn (hu : Slice L M u) (B η : ℝ) (e y x : E) :
    0 ≤ visits B η e u y x :=
  mul_nonneg (hu.amount_nn B η e x) (add_nonneg (hu.bounds _).1 (hu.bounds _).1)

omit [Nontrivial E] in
theorem visits_eq (hu : Slice L M u) (B η : ℝ) (e x : E) :
    (∫ y, visits B η e u y x) = amount B η e u x * (2 * ∫ z, u z) := by
  unfold visits
  rw [integral_const_mul,integral_add (hu.int.comp_add_left x) (hu.int.comp_sub_left x),
    integral_add_left_eq_self,integral_sub_left_eq_self,two_mul]

omit [Nontrivial E] in
theorem total_visits (hu : Slice L M u) (hB : 0 < B) (hη : 0 < η) (e : E) :
    Integrable (visiting B η e u) ∧
    (∫ y, visiting B η e u y) ≤ (∫ x, amount B η e u x) * (2*M) := by
  let f := fun p : E × E => visits B η e u p.2 p.1
  have hw : Integrable (amount B η e u) := hu.work hB hη e
  have hm : Continuous f := by
    have h := hu.cont
    have hh := over_cont hu.cont B η e
    unfold f visits amount
    fun_prop
  have hi : Integrable f (volume.prod volume) := by
    refine (integrable_prod_iff hm.aestronglyMeasurable).mpr
      ⟨Eventually.of_forall fun x => ((hu.int.comp_add_left x).add
        (hu.int.comp_sub_left x)).const_mul (amount B η e u x),?_⟩
    apply (hw.mul_const (2*∫ z, u z)).congr
    apply Eventually.of_forall
    intro x
    dsimp only [f]
    simp_rw [Real.norm_of_nonneg (visits_nn hu B η e _ x)]
    exact (visits_eq hu B η e x).symm
  refine ⟨hi.integral_prod_right,?_⟩
  change (∫ y, ∫ x, f (x,y)) ≤ _
  rw [← integral_prod_symm _ hi, integral_prod _ hi]
  dsimp only [f]
  simp_rw [visits_eq hu]
  rw [integral_mul_const]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu.mass])
    (integral_nonneg (hu.amount_nn B η e))

#print axioms visits_int
#print axioms visits_nn
#print axioms visits_eq
#print axioms total_visits

end NonLocalLib.Application.E7Fifth.Viscous
