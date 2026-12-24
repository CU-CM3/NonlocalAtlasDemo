module

public import NonLocalLib.Kernel.Interaction
public import NonLocalLib.Kernel.Semigroup
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Gain and loss on a finite measure space

No topology on the state space is needed. The two rates may differ, so
the same construction applies to killed and mass-preserving jumps.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.Jump
open MeasureTheory Function Filter Set Interaction

structure Rate (X : Type*) [MeasurableSpace X] where
  k : X → X → ℝ
  measurable : Measurable (uncurry k)
  cap : ℝ
  bound : ∀ x y, ‖k x y‖ ≤ cap

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (a b : Rate X)

def zero (X : Type*) [MeasurableSpace X] : Rate X :=
  ⟨fun _ _ => 0, measurable_const, 0, fun _ _ => le_of_eq (norm_zero)⟩

def transfer (u : X → ℝ) (x y : X) := a.k x y * u y - b.k x y * u x

theorem prod (u : Lp ℝ 1 μ) :
    Integrable (uncurry (transfer a b (⇑u))) (μ.prod μ) := by
  have h := L1.integrable_coeFn u
  exact ((h.comp_snd μ).bdd_mul a.measurable.aestronglyMeasurable
    (Eventually.of_forall fun z => a.bound z.1 z.2)).sub
    ((h.comp_fst μ).bdd_mul b.measurable.aestronglyMeasurable
      (Eventually.of_forall fun z => b.bound z.1 z.2))

theorem row (u : Lp ℝ 1 μ) (x : X) : Integrable (transfer a b (⇑u) x) μ := by
  have ha : Measurable (a.k x) := a.measurable.comp (measurable_const.prodMk measurable_id)
  have hb : Measurable (b.k x) := b.measurable.comp (measurable_const.prodMk measurable_id)
  exact ((L1.integrable_coeFn u).bdd_mul ha.aestronglyMeasurable
    (Eventually.of_forall (a.bound x))).sub
    ((integrable_const (u x)).bdd_mul hb.aestronglyMeasurable
      (Eventually.of_forall (b.bound x)))

def act (u : Lp ℝ 1 μ) : Lp ℝ 1 μ :=
  (prod a b u).integral_prod_left.toL1 _

theorem act_ae (u : Lp ℝ 1 μ) : (⇑(act a b u)) =ᵐ[μ] net μ (transfer a b (⇑u)) :=
  Integrable.coeFn_toL1 _

theorem bound (u : Lp ℝ 1 μ) :
    ‖act a b u‖ ≤ ((a.cap + b.cap) * μ.real univ) * ‖u‖ := by
  rw [L1.norm_eq_integral_norm, L1.norm_eq_integral_norm]
  let f := uncurry (transfer a b (⇑u))
  have hf : Integrable f (μ.prod μ) := prod a b u
  have hu := (L1.integrable_coeFn u).norm
  have ha := (hu.comp_snd μ).const_mul a.cap
  have hb := (hu.comp_fst μ).const_mul b.cap
  calc
    _ ≤ ∫ x, ∫ y, ‖f (x,y)‖ ∂μ ∂μ := by
      apply integral_mono_ae (L1.integrable_coeFn _).norm hf.integral_norm_prod_left
      filter_upwards [act_ae a b u] with x hx
      change ‖act a b u x‖ ≤ _
      rw [hx]
      exact norm_integral_le_integral_norm _
    _ ≤ ∫ z : X × X, a.cap * ‖u z.2‖ + b.cap * ‖u z.1‖ ∂μ.prod μ := by
      rw [← integral_prod _ hf.norm]
      apply integral_mono hf.norm (ha.add hb)
      rintro ⟨x, y⟩
      change ‖a.k x y * u y - b.k x y * u x‖ ≤ a.cap * ‖u y‖ + b.cap * ‖u x‖
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right (a.bound _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (b.bound _ _) (norm_nonneg _))
    _ = _ := by
      rw [integral_add ha hb, integral_prod _ ha, integral_prod_symm _ hb]
      simp only [integral_const_mul, integral_const, smul_eq_mul]
      ring

def generator (μ : Measure X) [IsFiniteMeasure μ] : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ :=
  LinearMap.mkContinuous
    { toFun := act a b
      map_add' := by
        intro u v
        apply Lp.ext
        refine (act_ae a b _).trans (EventuallyEq.trans ?_ (Lp.coeFn_add _ _).symm)
        filter_upwards [act_ae a b u, act_ae a b v, Lp.coeFn_add u v] with x hu hv hx
        rw [Pi.add_apply, hu, hv, net, net, net, ← integral_add (row a b u x) (row a b v x)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add u v] with y hy
        simp only [transfer, hx, hy, Pi.add_apply]
        ring
      map_smul' := by
        intro c u
        change act a b (c • u) = c • act a b u
        apply Lp.ext
        refine (act_ae a b _).trans (EventuallyEq.trans ?_ (Lp.coeFn_smul _ _).symm)
        filter_upwards [act_ae a b u, Lp.coeFn_smul c u] with x hu hx
        rw [Pi.smul_apply, hu, net, net, ← integral_smul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul c u] with y hy
        simp only [transfer, hx, hy, Pi.smul_apply, smul_eq_mul]
        ring }
    ((a.cap + b.cap) * μ.real univ) (bound a b)

/-- The loss rate reverses the gain rate. Fubini swaps endpoints. -/
theorem zero_total (h : ∀ x y, b.k x y = a.k y x) (u : Lp ℝ 1 μ) :
    L1.integralCLM (generator a b μ u) = 0 := by
  rw [← L1.integral_eq]
  change L1.integral (act a b u) = 0
  rw [L1.integral_eq_integral, integral_congr_ae (act_ae a b u)]
  refine net_zero ?_ (prod a b u)
  intro x y
  simp only [transfer, h, neg_sub]

theorem mass (h : ∀ x y, b.k x y = a.k y x) (u : Lp ℝ 1 μ) {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, Semigroup.evolve (generator a b μ) u t x ∂μ) = ∫ x, u x ∂μ := by
  rw [← L1.integral_eq_integral, ← L1.integral_eq_integral, L1.integral_eq, L1.integral_eq]
  exact Semigroup.conserved _ L1.integralCLM (zero_total a b h) u ht

end NonLocalLib.Kernel.Jump
