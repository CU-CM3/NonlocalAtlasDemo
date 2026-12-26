module

public import NonLocalLib.Application.H9ContinueVolterraAssemble
import all NonLocalLib.Application.H9Generating
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H9 · Original Volterra equation for the inverse Laplace solution
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H9Continue
open Complex Finset
open scoped Real

open Set Filter Topology MeasureTheory
open NonLocalLib.Kernel.SectorIntegral

variable {k m n j : ℕ} {α β ρ τ δ R θ φ r t q a C : ℝ} {z d : ℂ} {cfl : Prop}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {F G : ℂ → E}

variable {M : Submodule ℂ (E × E)} {p T y s : ℝ}

variable [CompleteSpace E] {Y : ℕ → ℝ → E} {v Av b Ab : E}

omit [CompleteSpace E] in
theorem frac_int_on {u : ℝ → E} (ha : 0 < α) (ht : 0 < t)
    (hu : ContinuousOn u (Icc 0 t)) :
    IntegrableOn (fun s => gammaWeight α s • u (t-s)) (Ioo 0 t) := by
  have hc : ContinuousOn (fun s => u (t-s)) (Icc 0 t) :=
    hu.comp (continuous_const.sub continuous_id).continuousOn
      (fun _ hs => ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩)
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hi := gamma_integrable ha ht
  apply (hi.norm.mul_const C).mono' (hi.aestronglyMeasurable.smul
    ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo))
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
  change ‖gammaWeight α s • u (t-s)‖ ≤ ‖gammaWeight α s‖ * C
  rw [norm_smul]
  exact mul_le_mul_of_nonneg_left (hC s (Ioo_subset_Icc_self hs)) (norm_nonneg _)

/-- The inverse transform satisfies A Iᵅu = u−v−tb−Iᵅf in the operator graph.
The domain requirement concerns the time integral, without applying an
unbounded operator directly to an arbitrary point of a trajectory. -/
theorem evolution_identity (h : Stable k α cfl β θ) (hm : sectorial M)
    (hn : 1 ≤ m) (ht : 0 < t) (hY : WeakTimeDerivatives Y m t)
    (hD : IntegrableOn (Y m) (Ioo 0 t)) (hv : graph M v Av) (hb : graph M b Ab) :
    graph M (fracI α (fun r => v + (r:ℂ) • b + forced M m α Av Ab Y r) t)
      (forced M m α Av Ab Y t - fracI α (Y 0) t) := by
  have hl := PulseLaw.forcing h hm hn ht hY hD Av Ab
  have hc (x y : E) : Continuous (fun r : ℝ => x + (r:ℂ) • y) := by fun_prop
  have hi := frac_int h.pos ht (hc v b)
  have hj := frac_int h.pos ht (hc Av Ab)
  have hf := frac_int_on h.pos ht (hY.cont 0 hn)
  have hg : graph M (fracI α (fun r => v + (r:ℂ) • b) t)
      (fracI α (fun r => Av + (r:ℂ) • Ab) t) := by
    apply graph.integral hm hi hj
    filter_upwards with s
    exact (hv.add (hb.smul (↑(t-s):ℂ))).smul _
  have he := hg.add hl.equation
  rw [frac_add hj hf] at he
  rw [frac_add hi hl.trajectory]
  convert he using 1
  abel

/-- The same identity for the contour formula used in the error bounds. -/
theorem mild_identity (h : Stable k α cfl β θ) (hm : sectorial M)
    (hn : 1 ≤ m) (ht : 0 < t) (hY : WeakTimeDerivatives Y m t)
    (hD : IntegrableOn (Y m) (Ioo 0 t)) (hv : graph M v Av) (hb : graph M b Ab) :
    graph M (fracI α (mild M m α θ v Av b Ab Y) t)
      (mild M m α θ v Av b Ab Y t - (v + (t:ℂ) • b) - fracI α (Y 0) t) := by
  have hx := evolution_identity h hm hn ht hY hD hv hb
  rw [← forced_exact h hm hn ht,add_sub_cancel_left]
  refine Eq.mp (congrArg (fun x => graph M x _) ?_) hx
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [forced_exact h hm hn (sub_pos.mpr hs.2)]

#print axioms mild_identity

end NonLocalLib.Application.H9Continue
