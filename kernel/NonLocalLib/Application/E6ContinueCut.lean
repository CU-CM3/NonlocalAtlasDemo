module

public import NonLocalLib.Application.E6ContinueDyadic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · Decomposing L¹ data into localized pieces

It suffices to test a linear increment on bounded nonnegative inputs
supported in a ball of a prescribed radius. The centers range over a
countable dense set. Disjoint restrictions preserve the sum of L¹ norms,
and passage to general data uses contraction.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Linear

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {κ : Measure (X × X)}
    {J : Resolver μ} {T : Flow (bounded μ)} {s t h : ℝ}

def Good (T : Flow (bounded μ)) (s t : ℝ) (v : Lp ℝ 1 μ) : Prop :=
  ‖S T s v - S T t v‖ ≤ ‖v‖/4

theorem glue (hT : BoundedFlow κ 1 J T) (hs : 0 < s) (ht : 0 < t)
    {u v w : Lp ℝ 1 μ} (hu : Good T s t u) (hv : Good T s t v)
    (he : ∀ᵐ x ∂μ, w x = u x-v x ∧ |w x| = |u x|+|v x|) :
    Good T s t w := by
  have he' : w = u-v := by
    apply Lp.ext
    filter_upwards [he,Lp.coeFn_sub u v] with x hx hh
    exact hx.1.trans hh.symm
  have hn : ‖w‖ = ‖u‖+‖v‖ := by
    rw [L1.norm_eq_integral_norm,L1.norm_eq_integral_norm,L1.norm_eq_integral_norm,
      ← integral_add (L1.integrable_coeFn _).norm (L1.integrable_coeFn _).norm]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    simpa only [Real.norm_eq_abs] using hx.2
  unfold Good at *
  rw [hn,he',sub hT hs,sub hT ht,sub_sub_sub_comm,add_div]
  exact (norm_sub_le _ _).trans (add_le_add hu hv)

theorem negative (hT : BoundedFlow κ 1 J T) (hs : 0 < s) (ht : 0 < t)
    {v : Lp ℝ 1 μ} (hv : Good T s t v) : Good T s t (-v) := by
  have h₁ (r : ℝ) (hr : 0 < r) : S T r (-v) = -S T r v := by
    simpa only [zero_sub,zero hT hr] using sub hT hr 0 v
  unfold Good
  rw [h₁ _ hs,h₁ _ ht,neg_sub_neg,norm_sub_rev,norm_neg]
  exact hv

theorem stable (T : Flow (bounded μ))
    {u : ℕ → Lp ℝ 1 μ} {v : Lp ℝ 1 μ} (hl : Tendsto u atTop (𝓝 v))
    (h : ∀ n, Good T s t (u n)) : Good T s t v := by
  have hc (r : ℝ) : Continuous (S T r) := (T.lipschitz _).continuous
  exact le_of_tendsto_of_tendsto
    ((((hc s).tendsto _).comp hl).sub (((hc t).tendsto _).comp hl) |>.norm)
    (hl.norm.div_const 4) (Eventually.of_forall h)

def cut (u : bounded μ) {D : Set X} (hD : MeasurableSet D) : bounded μ :=
  let h := (Lp.memLp u.val).indicator hD.nullMeasurableSet
  ⟨h.toLp _,MemLp.ae_eq h.coeFn_toLp.symm
    ((show MemLp u.val ∞ μ from u.property).indicator hD.nullMeasurableSet)⟩

theorem cut_ae (u : bounded μ) {D : Set X} (hD : MeasurableSet D) :
    ∀ᵐ x ∂μ, (cut u hD).val x = D.indicator (u.val : X → ℝ) x :=
  ((Lp.memLp u.val).indicator hD.nullMeasurableSet).coeFn_toLp

theorem join (hT : BoundedFlow κ 1 J T) (hs : 0 < s) (ht : 0 < t)
    (u : bounded μ) {D : Set X} (hD : MeasurableSet D)
    (h : Good T s t (cut u hD).val) (h' : Good T s t (cut u hD.compl).val) :
    Good T s t u.val := by
  apply glue hT hs ht h (negative hT hs ht h')
  filter_upwards [cut_ae u hD,cut_ae u hD.compl,Lp.coeFn_neg (cut u hD.compl).val]
    with x hx hx' hn
  rw [hn,Pi.neg_apply,hx,hx']
  by_cases hh : x ∈ D <;> simp [hh]

theorem cut_limit (u : bounded μ) {D : ℕ → Set X} (hD : ∀ n, MeasurableSet (D n))
    (hmono : Monotone D) (hfull : ⋃ n, D n = univ) :
    Tendsto (fun n => (cut u (hD n)).val) atTop (𝓝 u.val) := by
  have hi := (L1.integrable_coeFn u.val).norm
  have hl := tendsto_setIntegral_of_monotone hD hmono (hi.integrableOn (s := ⋃ n, D n))
  rw [hfull,setIntegral_univ] at hl
  have h₀ := tendsto_const_nhds (x := ∫ x, ‖u.val x‖ ∂μ) |>.sub hl
  rw [sub_self] at h₀
  rw [tendsto_iff_dist_tendsto_zero]
  apply h₀.congr'
  refine Eventually.of_forall fun n => ?_
  simp only
  rw [← integral_indicator (hD n),← integral_sub hi (hi.indicator (hD n)),
    dist_eq_norm,L1.norm_eq_integral_norm]
  apply integral_congr_ae
  filter_upwards [cut_ae u (hD n),Lp.coeFn_sub (cut u (hD n)).val u.val] with x hx hd
  rw [hd,Pi.sub_apply,hx]
  by_cases hh : x ∈ D n <;> simp [hh]

#print axioms cut_limit

end Linear

end NonLocalLib.Application.E6Continue
