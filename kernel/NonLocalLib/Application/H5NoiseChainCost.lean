module

public import NonLocalLib.Application.H5NoiseSymbolBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H5, comparison of successive frozen laws
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

structure ProbeBound (g : Phase X) (G : ℝ) : Prop where
  pos : 1 ≤ G
  grad : ∀ x, ‖fderiv ℝ g x‖ ≤ G
  slope : ∀ x v, ‖fderiv ℝ g (x+v) - fderiv ℝ g x‖ ≤ G*‖v‖
  second : ∀ x v, |g (x+v)-g x-fderiv ℝ g x v| ≤ G*‖v‖^2

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem Test2.probe_bound (hg : Test2 g) : ∃ G, ProbeBound g G := by
  obtain ⟨M,hM,hm⟩ := bounded_support (f:=fderiv ℝ g)
    (hg.2.fderiv ℝ) (hg.1.continuous_fderiv (by norm_num))
  obtain ⟨N,hN,hn⟩ := hg.bound_hessian
  let G := 1+M+N
  have hG : 1 ≤ G := by unfold G; linarith
  have hv (x) : ‖fderiv ℝ (fderiv ℝ g) x‖ ≤ G :=
    (hn x).trans (by unfold G; linarith)
  have hd := hg.smooth_gradient.differentiable one_ne_zero
  refine ⟨G,hG,fun x => (hm x).trans (by unfold G; linarith),?_,
    taylor_base hd (hg.1.differentiable (by norm_num)) (zero_le_one.trans hG) hv⟩
  intro x v
  have hh := (convex_univ : Convex ℝ (univ : Set (X × ℝ))).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (f:=fderiv ℝ g) (fun p _ => hd p) (fun p _ => hv p)
    (mem_univ x) (mem_univ (x+v))
  simpa using hh

omit [MeasurableSpace X] [BorelSpace X] [ProperSpace X] in
theorem ProbeBound.pair (hg : ProbeBound g G) (x w l : X × ℝ) (he : 0 < ε) :
    |g (x+w)-g (x+l)-fderiv ℝ g x (w-l)| ≤
      ε*‖l‖^2 + (G+G^2/ε)*‖w-l‖^2 := by
  have h := hg.second (x+l) (w-l)
  rw [show x+l+(w-l) = x+w by abel] at h
  have h₁ := (fderiv ℝ g (x+l) - fderiv ℝ g x).le_opNorm (w-l)
  change |fderiv ℝ g (x+l) (w-l)-fderiv ℝ g x (w-l)| ≤ _ at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_right (hg.slope x l) (norm_nonneg _))
  have h₃ : G*‖l‖*‖w-l‖ ≤ ε*‖l‖^2+G^2/ε*‖w-l‖^2 := by
    apply le_of_mul_le_mul_left _ he
    rw [mul_add ε,← mul_assoc ε (G^2/ε),mul_div_cancel₀ _ he.ne']
    nlinarith only [sq_nonneg (ε*‖l‖-G*‖w-l‖),sq_nonneg (G*‖w-l‖),sq_nonneg (ε*‖l‖)]
  rw [abs_le] at h h₂ ⊢
  constructor <;> linarith only [h,h₂,h₃]

#print axioms Test2.probe_bound
#print axioms ProbeBound.pair

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

omit [NormedSpace ℝ X] [ProperSpace X] in
theorem slideAvg_cost {α : Measure (X × ℝ)} [IsProbabilityMeasure α]
    {f g : X × ℝ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (h₁ : ∀ x, |f x| ≤ B) (h₂ : ∀ x, |g x| ≤ B) (hd : ∀ x, |f x - g x| ≤ C)
    (x : X × ℝ) : |slideAvg α f x-slideAvg α g x| ≤ C :=
  avg_sub_bound (avg_finite (hf.comp (measurable_id.const_add x)) (fun _ => h₁ _))
    (avg_finite (hg.comp (measurable_id.const_add x)) (fun _ => h₂ _))
    (fun _ => hd _)

theorem Frozen.compare_grid (W : Frozen X) {g : Phase X}
    (hc : ∀ x, |slideAvg (W.increment h z) g x-slideAvg (W.increment h y) g x| ≤
      (h:ℝ)*C) (m : ℕ) (x : X × ℝ) :
    |slideAvg (W.increment (tick h m) z) g x -
      slideAvg (W.increment (tick h m) y) g x| ≤ (tick h m:ℝ)*C := by
  induction m generalizing x with
  | zero => simp [tick,inc_zero]
  | succ m ih =>
    have := W.inc_prob h z
    have := W.inc_prob h y
    have := W.inc_prob (tick h m) z
    have := W.inc_prob (tick h m) y
    have hm := (map_continuous g).measurable
    have h₀ := phase_le g
    have hu := slideAvg_cost (α:=W.increment h z)
      (slideAvg_meas _ hm) (slideAvg_meas _ hm)
      (slideAvg_cap _ h₀) (slideAvg_cap _ h₀) ih x
    have hv := slideAvg_cost (α:=W.increment (tick h m) y)
      (slideAvg_meas _ hm) (slideAvg_meas _ hm)
      (slideAvg_cap _ h₀) (slideAvg_cap _ h₀) hc x
    rw [slideAvg_swap hm h₀ (β:=W.increment h z),
      slideAvg_swap hm h₀ (β:=W.increment h y)] at hv
    rw [tick_succ,inc_add,inc_add,slideAvg_conv hm h₀,slideAvg_conv hm h₀,NNReal.coe_add]
    exact (abs_sub_le _ _ _).trans ((add_le_add hu hv).trans_eq (by ring))

#print axioms slideAvg_cost
#print axioms Frozen.compare_grid

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

variable (bk : BlocksAt W π z h D ρ k)
include bk

omit [ProperSpace X] [BorelSpace X] [CompleteSpace H] in
theorem BlocksAt.total_second (x : X × ℝ) :
    MemLp (fun w => π (k x w)) 2 ρ ∧
    ‖∫ w, π (k x w) ∂ρ‖ ≤ h*D*‖π (x-z)‖+h*D ∧
    (∫ w, ‖π (k x w)‖^2 ∂ρ) ≤ 2*(h*D*‖π (x-z)‖^2)+2*(h*D) := by
  let f := fun w => π (k x w - k z w)
  let l := fun w => π (k z w)
  have hx : MemLp f 2 ρ := (bk.diff x).sq
  have hz : MemLp l 2 ρ := bk.base.sq
  have he : (fun w => π (k x w)) = f+l := by
    funext w
    simp [f,l]
  rw [he]
  refine ⟨hx.add hz,?_,?_⟩
  · rw [integral_add' (hx.integrable (by norm_num)) (hz.integrable (by norm_num))]
    exact (norm_add_le _ _).trans (add_le_add (bk.diff x).mean bk.base.mean)
  have hi := (memLp_two_iff_integrable_sq_norm hx.aestronglyMeasurable).mp hx
  have hj := (memLp_two_iff_integrable_sq_norm hz.aestronglyMeasurable).mp hz
  have hu := (memLp_two_iff_integrable_sq_norm (hx.add hz).aestronglyMeasurable).mp (hx.add hz)
  simp_rw [show ∀ w, π (k x w) = (f+l) w from fun w => congrFun he w]
  refine (integral_mono hu ((hi.const_mul 2).add (hj.const_mul 2)) ?_).trans ?_
  · intro w
    change ‖f w+l w‖^2 ≤ 2*‖f w‖^2+2*‖l w‖^2
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (f w) (l w)) 2,
      sq_nonneg (‖f w‖-‖l w‖)]
  rw [integral_add' (hi.const_mul 2) (hj.const_mul 2),integral_const_mul,
    integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (bk.diff x).bound (by positivity))
    (mul_le_mul_of_nonneg_left bk.base.bound (by positivity))

omit [ProperSpace X] [BorelSpace X] in
theorem BlocksAt.displacement (hD : 0 ≤ D) (x : X × ℝ) :
    Integrable (fun w => ‖π (x+k x w-z)‖^2) ρ ∧
    (∫ w, ‖π (x+k x w-z)‖^2 ∂ρ) ≤ ‖π (x-z)‖^2 + h*(5*D)*(1+‖π (x-z)‖^2) := by
  obtain ⟨hx,hn,he⟩ := bk.total_second x
  have hi := (memLp_const (π (x-z)) (μ:=ρ)).add hx
  have heq (w) : π (x+k x w-z) = π (x-z) + π (k x w) := by
    rw [← map_add,add_sub_right_comm]
  simp_rw [heq]
  refine ⟨(memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi,?_⟩
  rw [shift_sq_mean hx]
  have hm := (real_inner_le_norm (π (x-z)) _).trans
    (mul_le_mul_of_nonneg_left hn (norm_nonneg _))
  linarith only [hm,he,mul_nonneg (mul_nonneg h.coe_nonneg hD)
    (sq_nonneg (‖π (x-z)‖-1)),mul_nonneg h.coe_nonneg hD]

#print axioms BlocksAt.total_second
#print axioms BlocksAt.displacement

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

variable (bk : BlocksAt W π z h D ρ k)
include bk

theorem BlocksAt.roll (hD : 0 ≤ D) (hB : 0 ≤ B)
    (m : ℕ) (hLim : ∀ y, |chainValue W h m g y -
      slideAvg (W.increment (tick h m) z) g y| ≤ tick h m * (R+B*‖π (y-z)‖^2))
    (x : X × ℝ) :
    |chainValue W h (m+1) g x -
      ∫ w, slideAvg (W.increment (tick h m) z) g (x+k x w) ∂ρ| ≤
      tick h m * (R+B*(‖π (x-z)‖^2 + h*(5*D)*(1+‖π (x-z)‖^2))) := by
  have := W.inc_prob (tick h m) z
  have hv (x : X × ℝ) : |chainValue W h m g x| ≤ ‖g‖ := by
    have : IsProbabilityMeasure (W.grid h x m) := W.grid_prob (t:=(h:ℝ)) h.2 x m
    exact int_cap (phase_le g)
  have hm : Measurable (fun w => x+k x w) := (bk.meas x).const_add x
  have hi := int_bounded (M:=ρ) ((chain_meas W h m g).comp hm) (fun _ => hv _)
  have hj := int_bounded (M:=ρ)
    ((slideAvg_meas (W.increment (tick h m) z) (map_continuous g).measurable).comp hm)
    (fun _ => slideAvg_cap _ (phase_le g) _)
  obtain ⟨hp,hq⟩ := bk.displacement hD x
  have hk := (integrable_const (μ:=ρ) R).add (hp.const_mul B)
  rw [chain_next,bk.read _ (chain_meas _ _ _ _)]
  simp only [Function.comp_def] at hi hj
  rw [← integral_sub hi hj,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hk.const_mul (tick h m:ℝ))
    (Eventually.of_forall fun _ => hLim _)).trans ?_
  rw [integral_const_mul,integral_add' (integrable_const R) (hp.const_mul B),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hq hB)) (by positivity)

#print axioms BlocksAt.roll

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

variable (bk : BlocksAt W π z h D ρ k)
include bk

theorem BlocksAt.payoff (hπ : ∀ w, ‖w‖ ≤ ‖π w‖)
    (hg : ProbeBound g G) (he : 0 < ε) (x y : X × ℝ) :
    |(∫ w, g (y+k x w) ∂ρ) - ∫ w, g (y+k z w) ∂ρ| ≤
    ε*(h*D)+(G+G^2/ε)*(h*D*‖π (x-z)‖^2)+G*(h*D*‖π (x-z)‖) := by
  let f := fun w => k x w-k z w
  let ℓ := fderiv ℝ g y
  have h₀ := bk.base
  have h₁ := bk.diff x
  have hG := zero_le_one.trans hg.pos
  have hu (a) : Integrable (fun w => g (y+k a w)) ρ :=
    int_bounded ((map_continuous g).measurable.comp ((bk.meas a).const_add y))
      (fun _ => phase_le _ _)
  have hv : Integrable (fun w => ℓ (f w)) ρ :=
    ℓ.integrable_comp ((h₁.plain hπ).integrable (by norm_num))
  have hz : Integrable (fun w => ‖π (k z w)‖^2) ρ :=
    (memLp_two_iff_integrable_sq_norm h₀.sq.aestronglyMeasurable).mp h₀.sq
  have hx : Integrable (fun w => ‖π (f w)‖^2) ρ :=
    (memLp_two_iff_integrable_sq_norm h₁.sq.aestronglyMeasurable).mp h₁.sq
  rw [← integral_sub (hu x) (hu z)]
  have hq (u v : ℝ) : |u| ≤ |u-v|+|v| := by simpa using abs_sub_le u v 0
  refine (hq _ (∫ w, ℓ (f w) ∂ρ)).trans (add_le_add ?_
    ((h₁.linear hπ ℓ).trans (mul_le_mul_of_nonneg_right (hg.grad y)
      ((norm_nonneg _).trans h₁.mean))))
  rw [← integral_sub ((hu x).sub' (hu z)) hv,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le
    ((hz.const_mul ε).add (hx.const_mul (G+G^2/ε))) ?_).trans ?_
  · filter_upwards with w
    refine (hg.pair y (k x w) (k z w) he).trans (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hπ _) 2) he.le)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hπ _) 2) (by positivity)))
  rw [integral_add' (hz.const_mul ε) (hx.const_mul (G+G^2/ε)),integral_const_mul,
    integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left h₀.bound he.le)
    (mul_le_mul_of_nonneg_left h₁.bound (by positivity))

#print axioms BlocksAt.payoff

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

variable (bk : BlocksAt W π z h D ρ k)
include bk

theorem BlocksAt.change (hπ : ∀ w, ‖w‖ ≤ ‖π w‖)
    (hg : ProbeBound g G) (hD : 0 ≤ D) (he : 0 < ε) (x y : X × ℝ) :
    |slideAvg (W.increment h x) g y - slideAvg (W.increment h z) g y| ≤
    h*(2*ε*D + D*(G+2*(G^2/ε))*‖π (x-z)‖^2) := by
  rw [slideAvg,← bk.law,integral_map (bk.meas x).aemeasurable
      (show Measurable (fun w => g (y+w)) from by fun_prop).aestronglyMeasurable,
    slideAvg,bk.base_read y (map_continuous g).measurable]
  apply (bk.payoff hπ hg he x y).trans
  have ht : G*‖π (x-z)‖ ≤ ε + G^2/ε*‖π (x-z)‖^2 := by
    apply le_of_mul_le_mul_left _ he
    rw [mul_add ε,← mul_assoc ε (G^2/ε),mul_div_cancel₀ _ he.ne']
    nlinarith only [sq_nonneg (ε-G*‖π (x-z)‖),sq_nonneg ε,sq_nonneg (G*‖π (x-z)‖)]
  linarith only [mul_le_mul_of_nonneg_left ht (mul_nonneg h.coe_nonneg hD)]

theorem BlocksAt.compare (hπ : ∀ w, ‖w‖ ≤ ‖π w‖)
    (hg : ProbeBound g G) (hD : 0 ≤ D) (he : 0 < ε)
    (x : X × ℝ) (u : ℝ≥0) :
    |(∫ w, slideAvg (W.increment u z) g (x+k x w) ∂ρ) -
      slideAvg (W.increment (h+u) z) g x| ≤
      h*(2*ε*D+D*(G+2*(G^2/ε))*‖π (x-z)‖^2) := by
  have := W.inc_prob u z
  have := W.inc_prob h x
  have := W.inc_prob h z
  have hm := (map_continuous g).measurable
  have hf := slideAvg_meas (W.increment u z) hm
  have hv : (∫ w, slideAvg (W.increment u z) g (x+k x w) ∂ρ) =
      slideAvg (W.increment h x) (slideAvg (W.increment u z) g) x := by
    rw [← bk.read x hf,slideAvg,W.inc_eval h x hf]
  rw [hv,W.inc_add,slideAvg_conv hm (phase_le g),
    slideAvg_swap hm (phase_le g) (α:=W.increment h x),
    slideAvg_swap hm (phase_le g) (α:=W.increment h z)]
  exact avg_sub_bound (avg_finite
      ((slideAvg_meas _ hm).comp (measurable_id.const_add x))
      (fun _ => slideAvg_cap _ (phase_le g) _))
    (avg_finite ((slideAvg_meas _ hm).comp (measurable_id.const_add x))
      (fun _ => slideAvg_cap _ (phase_le g) _)) (fun _ => bk.change hπ hg hD he _ _)

#print axioms BlocksAt.change
#print axioms BlocksAt.compare

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

def rollCost (D G ε : ℝ) := D*(G+2*(G^2/ε))+2*ε*D

variable (bk : BlocksAt W π z h D ρ k)
include bk

theorem BlocksAt.global_change (hπ : ∀ y, ‖y‖ ≤ ‖π y‖)
    (hD : 0 ≤ D) (hg : ProbeBound g G) (he : 0 < ε) (m : ℕ)
    (ht : tick h m * (5*D) * rollCost D G ε ≤ 2*ε*D) (x : X × ℝ) :
    |chainValue W h m g x - slideAvg (W.increment (tick h m) z) g x| ≤
      tick h m * (4*ε*D+rollCost D G ε*‖π (x-z)‖^2) := by
  have hg' := zero_le_one.trans hg.pos
  have hB : 0 ≤ rollCost D G ε := by unfold rollCost; positivity
  induction m generalizing x with
  | zero =>
    simp [tick,chainValue,Frozen.grid,slideAvg,W.inc_zero]
  | succ m ih =>
    have hm := NNReal.coe_le_coe.mpr (tick_monotone h (Nat.le_succ m))
    have hp := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm
      (by positivity : (0:ℝ) ≤ 5*D)) hB).trans ht
    have h₁ := bk.roll hD hB m (ih hp) x
    have h₂ := bk.compare hπ hg hD he x (tick h m)
    rw [tick_succ,NNReal.coe_add]
    refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
    have hv := mul_le_mul_of_nonneg_right hp
      (show 0 ≤ (h:ℝ)*(1+‖π (x-z)‖^2) by positivity)
    unfold rollCost at hv ⊢
    linarith only [hv]

#print axioms BlocksAt.global_change

end NonLocalLib.Application.H5Path

namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [MeasurableSpace X] [BorelSpace X] [ProperSpace X] {d : ℕ}
    {A : Action (Phase X)} {F : Coefficients X d}
    {D : Set (Phase X)} {L : Family X} {f : Payoff X} {C s t : ℝ}

open ProbabilityTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {Ω U : Type*} [mΩ : MeasurableSpace Ω] [mU : MeasurableSpace U]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {π : (X × ℝ) →L[ℝ] H} {r a : ℝ≥0} {m i : ℕ}
    {z : X × ℝ} {W : Frozen X} {P : Measure (Path X)} {B R δ ε c : ℝ}
variable {M J : X × ℝ → Measure (X × ℝ)} {du : Measure ℝ≥0}
variable {V : Type*} [MeasurableSpace V] {ν : Measure V}
    {n p : ℕ}
    {v : X × ℝ → X × ℝ} {σ : X × ℝ → Fin p → X × ℝ}
    {q : X × ℝ → V → X × ℝ}
variable {b : X × ℝ → X × ℝ} {N k : ℕ} {Y : Ω → Path X}

variable {K : X → Measure (X × ℝ)}

variable {ρ : Measure U} [IsProbabilityMeasure ρ]
    {k : X × ℝ → U → X × ℝ} {g : Phase X} {x y : X × ℝ}
    {u h : ℝ≥0} {D G : ℝ}
open scoped MeasureTheory

theorem split_mesh (r : ℝ≥0) (hm : 0 < m) : tick (r/m) m = r := by
  unfold tick
  field_simp

theorem RegularIncrements.freeze (hr : RegularIncrements U W π) (z : X × ℝ)
    (hg : Test2 g) (he : 0 < ε) :
    ∀ᶠ (r : ℝ≥0) in 𝓝 0, ∀ m : ℕ, 0 < m →
      |chainValue W (r/m) m g z - slideAvg (W.increment r z) g z| ≤
        (r:ℝ)*ε := by
  obtain ⟨D,hD,hd⟩ := hr.estimates z
  obtain ⟨G,hg⟩ := hg.probe_bound
  have hp : 0 < D := zero_lt_one.trans_le hD
  let δ := ε/(4*D)
  have hδ : 0 < δ := by unfold δ; positivity
  have heq : 4*δ*D = ε := by
    unfold δ
    field_simp
  let K := rollCost D G δ
  have ht : Tendsto (fun r : ℝ≥0 => (r:ℝ) * (5*D) * K) (𝓝 0) (𝓝 0) := by
    simpa using (((NNReal.continuous_coe.tendsto 0).mul_const (5*D)).mul_const K)
  filter_upwards [gt_mem_nhds (show (0:ℝ≥0) < 1 by positivity),
    ht.eventually_le_const (show 0 < 2*δ*D by positivity)] with r h1 hh m hm
  have hl : (r/m:ℝ≥0) ≤ 1 :=
    (div_le_self (by positivity) (by exact_mod_cast hm)).trans h1.le
  obtain ⟨ρ,hρ,k,hk⟩ := hd (r/m) (by exact_mod_cast hl)
  have hb := hk.global_change hr.dominates hp.le hg hδ m
    (by rw [split_mesh r hm]; exact hh) z
  simpa only [split_mesh r hm,sub_self,map_zero,norm_zero,zero_pow (by decide : 2≠0),
    mul_zero,add_zero,heq] using hb

def ChainControl (A : Action (Phase X)) (W : Frozen X) (a : ℝ≥0) (z : X × ℝ) : Prop :=
  ∀ r : ℝ≥0, ∀ g : Phase X, ∀ ε > 0, ∀ᶠ m : ℕ in atTop,
    |A.T r g z - ∫ y, g y ∂W.grid ((r:ℝ)/m) z m| ≤ ε+2*a*(r:ℝ)*‖g‖

/-- Only the following estimates for the frozen transitions enter the
semigroup comparison. They can be established locally. -/
structure Freezing (W : Frozen X) : Prop where
  freeze : ∀ {g : Phase X} {ε : ℝ} (z : X × ℝ), Test2 g → 0 < ε →
    ∀ᶠ (r : ℝ≥0) in 𝓝 0, ∀ m : ℕ, 0 < m →
      |chainValue W (r/m) m g z - slideAvg (W.increment r z) g z| ≤
        (r:ℝ)*ε
  local_osc : ∀ {g : Phase X} {ε : ℝ} (z : X × ℝ), Test2 g → 0 < ε →
    ∃ δ > 0, ∀ h : ℝ≥0, (h:ℝ) ≤ 1 → ∀ x y, dist x y < δ →
      |(slideAvg (W.increment h z) g x-g x) -
        (slideAvg (W.increment h z) g y-g y)| ≤ (h:ℝ)*ε
  far : ∀ {g : Phase X} {ε : ℝ} (z : X × ℝ), Test2 g → 0 < ε →
    ∃ R : ℝ, ∀ h : ℝ≥0, (h:ℝ) ≤ 1 → ∀ x : X × ℝ, R < ‖x‖ →
      |slideAvg (W.increment h z) g x| ≤ (h:ℝ)*ε

omit [BorelSpace X] [ProperSpace X] in
theorem Freezing.to_action (hr : Freezing W)
    (hp : ChainControl A W a z)
    (hg : Test2 g) (he : 0 < ε) :
    ∀ᶠ (r : ℝ≥0) in 𝓝 0,
      |A.T r g z - slideAvg (W.increment r z) g z| ≤ (r:ℝ)*(ε+2*a*‖g‖) := by
  filter_upwards [hr.freeze z hg he] with r h
  apply le_of_forall_pos_le_add
  intro η hη
  obtain ⟨m,hm,h₁⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (hp r g _ hη)).exists
  rw [← NNReal.coe_natCast,← NNReal.coe_div] at h₁
  refine (abs_sub_le _ (chainValue W (r/m) m g z) _).trans
    ((add_le_add h₁ (h m hm)).trans_eq ?_)
  ring

#print axioms split_mesh
#print axioms RegularIncrements.freeze
#print axioms Freezing.to_action

end NonLocalLib.Application.H5Path
