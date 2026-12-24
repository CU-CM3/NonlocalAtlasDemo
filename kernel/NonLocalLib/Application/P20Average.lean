module

public import NonLocalLib.Application.P20Hydro
public import NonLocalLib.Application.P12Semidiscrete
public import NonLocalLib.Application.P20Energy
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section
open Set MeasureTheory Filter Topology
open scoped ENNReal RealInnerProductSpace

namespace NonLocalLib.Application.P20.State

/-!
# P20 · L² estimates before reconstruction

An upper bound for the L² norm may be transferred through averaging
over a finite measure. The proof uses the norms of slices, never the
norm of a point-evaluation functional on L².
-/

def Budget {X : Type*} [MeasurableSpace X] {E : Type*} [NormedAddCommGroup E]
    (μ : Measure X) (f : X → E) (A : ℝ) :=
  ∃ g : Lp ℝ 2 μ, (∀ᵐ x ∂μ, ‖f x‖ ≤ g x) ∧ ‖g‖ ≤ A

end NonLocalLib.Application.P20.State

namespace NonLocalLib.Application.P20.State.Budget

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {A B : ℝ}
    {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    {f : X → E} {g : X → F} {h : X → G}

theorem of_lp (v : Lp E 2 μ) : Budget μ (⇑v) ‖v‖ := by
  have m := (Lp.memLp v).norm
  refine ⟨m.toLp _,?_,?_⟩
  · filter_upwards [m.coeFn_toLp] with x hx
    exact hx.symm.le
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [m.coeFn_toLp] with x hx
  simp only [hx,norm_norm,le_refl]

theorem norm_le {v : Lp E 2 μ} (a : Budget μ (⇑v) A) : ‖v‖ ≤ A := by
  obtain ⟨p,h,b⟩ := a
  refine le_trans (Lp.norm_le_norm_of_ae_le ?_) b
  filter_upwards [h] with x hx
  exact hx.trans (le_abs_self _)

theorem nonneg (a : Budget μ f A) : 0 ≤ A := by
  obtain ⟨p,_,h⟩ := a
  exact (norm_nonneg _).trans h

theorem mono (a : Budget μ f A) (e : ∀ᵐ x ∂μ, ‖g x‖ ≤ ‖f x‖) : Budget μ g A := by
  obtain ⟨p,h,b⟩ := a
  exact ⟨p,e.and h |>.mono fun _ z => z.1.trans z.2,b⟩

theorem add (a : Budget μ f A) (b : Budget μ g B)
    (e : ∀ᵐ x ∂μ, ‖h x‖ ≤ ‖f x‖ + ‖g x‖) : Budget μ h (A+B) := by
  obtain ⟨p,l,c⟩ := a
  obtain ⟨q,r,d⟩ := b
  refine ⟨p+q,?_,(norm_add_le _ _).trans (add_le_add c d)⟩
  filter_upwards [l,r,e,Lp.coeFn_add p q] with x hx hy hz he
  rw [he]
  exact hz.trans (add_le_add hx hy)

theorem scale (a : Budget μ f A) {c : ℝ} (hc : 0 ≤ c)
    (e : ∀ᵐ x ∂μ, ‖g x‖ ≤ c * ‖f x‖) : Budget μ g (c*A) := by
  obtain ⟨p,l,b⟩ := a
  refine ⟨c • p,?_,by rw [norm_smul_of_nonneg hc]; exact mul_le_mul_of_nonneg_left b hc⟩
  filter_upwards [l,e,Lp.coeFn_smul c p] with x hx hy he
  rw [he]
  exact hy.trans (mul_le_mul_of_nonneg_left hx hc)

theorem product (a : Budget μ f A) (b : Budget μ g B) {r : X → ℝ}
    (e : ∀ᵐ x ∂μ, ‖r x‖ ≤ ‖f x‖ * ‖g x‖) : |∫ x, r x ∂μ| ≤ A*B := by
  obtain ⟨p,l,c⟩ := a
  obtain ⟨q,m,d⟩ := b
  have i := (Lp.memLp p).integrable_mul (Lp.memLp q)
  rw [← Real.norm_eq_abs]
  have eq : (∫ x, p x * q x ∂μ) = ⟪p,q⟫ := by
    rw [L2.inner_def]
    simp only [Real.inner_apply]
  refine (norm_integral_le_of_norm_le i ?_).trans (eq.le.trans
    ((le_abs_self _).trans ((abs_real_inner_le_norm p q).trans
      (mul_le_mul c d (norm_nonneg _) ((norm_nonneg _).trans c)))))
  filter_upwards [l,m,e] with x hx hy hz
  exact hz.trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

theorem constant [IsFiniteMeasure μ] {c : ℝ} (hc : 0 ≤ c) :
    Budget μ (fun _ => c) (c*Real.sqrt (μ.real univ)) := by
  have i := memLp_const (μ := μ) (p := 2) (1:ℝ)
  let w := i.toLp _
  have h : ‖w‖ = Real.sqrt (μ.real univ) := by
    rw [← Real.sqrt_sq (norm_nonneg w), ← real_inner_self_eq_norm_sq w, L2.inner_def]
    congr 1
    rw [← show (∫ _ : X, (1:ℝ) ∂μ) = μ.real univ from by simp]
    apply integral_congr_ae
    filter_upwards [i.coeFn_toLp] with x hx
    change w x = 1 at hx
    simp [hx]
  rw [← h]
  apply (of_lp w).scale hc
  filter_upwards [i.coeFn_toLp] with x hx
  change w x = 1 at hx
  simp [hx,Real.norm_of_nonneg hc]

theorem square [MeasurableSpace E] [BorelSpace E] (a : Budget μ f A) (m : Measurable f) :
    Integrable (fun x => ‖f x‖^2) μ ∧ (∫ x, ‖f x‖^2 ∂μ) ≤ A^2 := by
  refine ⟨?_,(le_abs_self _).trans ((a.product a (r := fun x => ‖f x‖^2) ?_).trans_eq
    (sq _).symm)⟩
  · obtain ⟨p,l,b⟩ := a
    apply ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable p)).mp (Lp.memLp p)).mono'
      ((m.norm.pow_const 2).aestronglyMeasurable)
    filter_upwards [l] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx.trans (le_abs_self _)) 2
  exact .of_forall fun x => by simp only [sq,Real.norm_of_nonneg
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)),le_refl]

theorem of_square [MeasurableSpace E] [BorelSpace E] (m : Measurable f) (ha : 0 ≤ A)
    (i : Integrable (fun x => ‖f x‖^2) μ) (e : (∫ x, ‖f x‖^2 ∂μ) ≤ A^2) :
    Budget μ f A := by
  have n : MemLp (fun x => ‖f x‖) 2 μ := by
    apply (memLp_two_iff_integrable_sq_norm m.norm.aestronglyMeasurable).mpr
    simpa only [norm_norm] using i
  let w := n.toLp _
  have h : ‖w‖^2 = (∫ x, ‖f x‖^2 ∂μ) := by
    rw [← real_inner_self_eq_norm_sq w,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [n.coeFn_toLp] with x hx
    change w x = ‖f x‖ at hx
    simp only [hx,real_inner_self_eq_norm_sq,norm_norm]
  refine ⟨w,?_,(sq_le_sq₀ (norm_nonneg w) ha).mp (h.le.trans e)⟩
  filter_upwards [n.coeFn_toLp] with x hx
  exact hx.symm.le

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    [NormedSpace ℝ E] [IsFiniteMeasure ν]

omit [SecondCountableTopology E] in
theorem mean {p : Y → E} (m : Measurable p)
    (j : Integrable (fun y => ‖p y‖^2) ν) :
    ‖∫ y, p y ∂ν‖^2 ≤ ν.real univ * ∫ y, ‖p y‖^2 ∂ν := by
  have h : 0 ≤ ∫ y, ‖p y‖^2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have a := of_square m (Real.sqrt_nonneg _) j (Real.sq_sqrt h).ge
  have b := (constant (μ := ν) zero_le_one).product a (r := fun y => ‖p y‖)
    (.of_forall fun _ => by simp)
  refine (pow_le_pow_left₀ (norm_nonneg _) ((norm_integral_le_integral_norm _).trans
    ((le_abs_self _).trans b)) 2).trans_eq ?_
  rw [one_mul,mul_pow,Real.sq_sqrt measureReal_nonneg,Real.sq_sqrt h]

theorem average [SFinite μ] (p : X → Y → E)
    (m : Measurable (Function.uncurry p)) (ha : 0 ≤ A)
    (b : ∀ y, Budget μ (fun x => p x y) A) :
    Budget μ (fun x => ∫ y, p x y ∂ν) (ν.real univ * A) := by
  let g (z : X × Y) := ‖p z.1 z.2‖^2
  have mg : Measurable g := m.norm.pow_const 2
  have gn (z : X × Y) : ‖g z‖ = g z := Real.norm_of_nonneg (sq_nonneg _)
  have h (y : Y) : Integrable (fun x => g (x,y)) μ ∧ (∫ x, g (x,y) ∂μ) ≤ A^2 :=
    (b y).square (m.comp (measurable_id.prodMk measurable_const))
  have i : Integrable g (μ.prod ν) := by
    apply (integrable_prod_iff' mg.aestronglyMeasurable).mpr
    refine ⟨.of_forall fun y => (h y).1,?_⟩
    simp_rw [gn]
    exact (integrable_const (A^2)).mono'
      mg.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
      (.of_forall fun y => by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
        exact (h y).2)
  have e : (∫ z, g z ∂μ.prod ν) ≤ ν.real univ * A^2 := by
    rw [integral_prod_symm g i]
    exact (integral_mono i.integral_prod_right (integrable_const (A^2)) (fun y =>
      (h y).2)).trans_eq (by simp)
  have q : Measurable (fun x => ∫ y, p x y ∂ν) :=
    m.stronglyMeasurable.integral_prod_right.measurable
  have u : ∀ᵐ x ∂μ, ‖∫ y, p x y ∂ν‖^2 ≤ ν.real univ * ∫ y, g (x,y) ∂ν := by
    filter_upwards [i.prod_right_ae] with x hx
    exact mean (m.comp (measurable_const.prodMk measurable_id)) hx
  have j := i.integral_prod_left.const_mul (ν.real univ)
  have l : Integrable (fun x => ‖∫ y, p x y ∂ν‖^2) μ := by
    apply j.mono' (q.norm.pow_const 2).aestronglyMeasurable
    filter_upwards [u] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hx
  refine of_square q (mul_nonneg measureReal_nonneg ha) l
    ((integral_mono_ae l j u).trans ?_)
  rw [integral_const_mul,← integral_prod g i,mul_pow,sq (ν.real univ),mul_assoc]
  exact mul_le_mul_of_nonneg_left e measureReal_nonneg

#print axioms average

end NonLocalLib.Application.P20.State.Budget
end
