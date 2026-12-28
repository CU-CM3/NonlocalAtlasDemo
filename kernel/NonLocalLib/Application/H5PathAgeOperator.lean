module

public import NonLocalLib.Application.H5PathTransitionAge
public import NonLocalLib.Application.H5PathConnection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Measurability

/-!
# H5 · Bounded measurable age transitions

Meerschaert and Straka, Ann. Probab. 42 (2014), pp. 1702–1703 and 1709–1710.
DOI 10.1214/13-AOP905.
Evaluate the predictor at a fixed nonnegative age and recover the
printed transition. The moment bound (2.6) also gives a direct way
to obtain the positive tail estimates for a measurable kernel.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H5Path
open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

open H5 H5RoundTwo ProbabilityTheory

variable {X : Type*} [NormedAddCommGroup X] [ProperSpace X]
    [MeasurableSpace X] [BorelSpace X] {c t s r a v : ℝ} {x : X}
    {z : X × ℝ} {u w : ℝ≥0}

variable {P Q : Measure (Path X)} {A : Action (Phase X)} {L : Family X}
    {I : Finset ℝ≥0} {D : ℝ≥0 → Set (X × ℝ)}

variable {f : Payoff X} {C : ℝ}

variable {F : Flow X} {T : Path X → ℝ} {B : Set (Path X)}
    {p : Path X} {d : ℝ}


variable {J : X × ℝ → Flow X}

open Classical
variable {Z : Indicator X} {g : Probe X} {K : JumpLaw X} {du : Measure ℝ≥0}

omit [ProperSpace X] [BorelSpace X] in
theorem Marks.of_moment (J : Kernel (X × ℝ) (X × ℝ)) [IsSFiniteKernel J]
    (h : ∀ z, Integrable (fun q => min 1 (‖q.1‖^2 + |q.2|)) (J z)) :
    Marks (⇑J) :=
  Marks.of_kernel J (fun z => wait_tail _ (h z))

theorem Canonical.age_operator (hc : Canonical A L) (hl : Measurable L) (hm : Marks K)
    (hst : s ≤ t) (hf : Measurable (Function.uncurry f)) (hb : ∀ y, |Function.uncurry f y| ≤ C) :
    Measurable (fun y : X × ℝ≥0 => advance K L s t f y.1 y.2) ∧
      ∀ y : X × ℝ≥0, |advance K L s t f y.1 y.2| ≤ C := by
  let base := fun y : X × ℝ≥0 => (y.1,s-(y.2:ℝ))
  have he : (fun y : X × ℝ≥0 => advance K L s t f y.1 y.2) =
      inferMark K s (jumpPay L t f) ∘ base := by
    funext y
    have hz : (base y).2 ≤ s := sub_le_self _ y.2.coe_nonneg
    simpa only [Function.comp_apply,base,sub_sub_cancel] using
      (hc.mark_agrees hst hz K f).symm
  have hbase : Measurable base :=
    measurable_fst.prodMk (measurable_const.sub measurable_snd.coe_nnreal_real)
  refine ⟨he.symm ▸ (hm.meas_infer s (hc.jumpPay_meas hl hf t)).comp hbase,?_⟩
  intro y
  exact (congrArg abs (congrFun he y)).le.trans (hm.infer_bound (hc.jumpPay_bound hb t) _ _)

#print axioms Canonical.age_operator

end NonLocalLib.Application.H5Path
