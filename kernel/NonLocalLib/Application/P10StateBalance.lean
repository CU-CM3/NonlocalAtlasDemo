module

public import NonLocalLib.Application.P10StatePhaseTests
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integrated balance laws and classical motion
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P10.Periodic.State
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace

open NonLocalLib.Kernel.LinearEvolution NonLocalLib.Kernel.SecondOrder
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] {A : V →L[ℝ] V} {x : V} {t : ℝ} {b w : ℝ → V}

variable {y : V} {v : ℝ → V} {p : ℝ≥0∞} [Fact (1 ≤ p)]
local notation "τ" => Measure.restrict (volume : Measure ℝ) (Icc 0 t)


omit [CompleteSpace V] in
theorem primitive_congr {b c : ℝ → V} (h : b =ᵐ[τ] c) {s : ℝ} (hs : s ∈ Icc 0 t) :
    primitive b s = primitive c s := by
  rw [primitive,primitive,intervalIntegral.integral_of_le hs.1,intervalIntegral.integral_of_le hs.1]
  exact integral_congr_ae (h.filter_mono (ae_mono
    (Measure.restrict_mono_set volume (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)))))

theorem map_primitive {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (B : V →L[ℝ] W) (hb : IntegrableOn b (Icc 0 t) volume) {s : ℝ} (hs : s ∈ Icc 0 t) :
    primitive (B ∘ b) s = B (primitive b s) := by
  have hi : IntervalIntegrable b volume 0 s :=
    IntegrableOn.intervalIntegrable (by
      rw [uIcc_of_le hs.1]
      exact hb.mono_set (Icc_subset_Icc_right hs.2))
  exact B.intervalIntegral_comp_comm hi

/-- A continuous displacement-velocity pair satisfying the equation
integrated in time. Both initial traces are part of these identities. -/
def Motion (A : V →L[ℝ] V) (f : Lp V p τ) (x y : V) (w v : ℝ → V) :=
  IntegralMotion (block A) ((inject V).compLpL p τ f) (x,y) t (fun r => (w r,v r))

variable {f : Lp V p (volume.restrict (Icc 0 t))}

theorem Motion.balances (h : Motion A f x y w v) {s : ℝ} (hs : s ∈ Icc 0 t) :
    w s = x + primitive v s ∧ v s = y + primitive f s + A (primitive w s) := by
  have hb : IntegrableOn (⇑f) (Icc 0 t) volume :=
    (Lp.memLp f).integrable (Fact.out : 1 ≤ p)
  have hi : IntegrableOn (fun r => (w r,v r)) (Icc 0 t) volume := h.cont.integrableOn_compact isCompact_Icc
  have hf : primitive ((inject V).compLpL p τ f) s = inject V (primitive f s) :=
    (primitive_congr ((inject V).coeFn_compLpL f) hs).trans (map_primitive _ hb hs)
  have he : primitive (fun r => (w r,v r)) s = (primitive w s,primitive v s) :=
    Prod.ext (map_primitive (ContinuousLinearMap.fst ℝ V V) hi hs).symm
      (map_primitive (ContinuousLinearMap.snd ℝ V V) hi hs).symm
  have hw := h.law s hs
  rw [hf,he] at hw
  change (w s,v s) = ((x+0)+primitive v s,y+primitive f s+A (primitive w s)) at hw
  rw [add_zero] at hw
  exact Prod.mk.inj hw

theorem Motion.classical (h : Motion A f x y w v) (ht : 0 ≤ t)
    (hb : ContinuousOn b (Icc 0 t)) (he : ⇑f =ᵐ[τ] b) : System A 0 b x y t w v := by
  have h₀ := h.balances (left_mem_Icc.mpr ht)
  simp only [primitive_zero,map_zero,add_zero] at h₀
  have hw := h.cont.fst
  have hv := h.cont.snd
  refine ⟨h₀.1,h₀.2,fun s hs => ?_,fun s hs => ?_⟩
  · rw [Pi.zero_apply,add_zero]
    exact ((primitive_deriv hv s hs).const_add x).congr
      (fun r hr => (h.balances hr).1) (h.balances hs).1
  · have hl := ((primitive_deriv hb s hs).const_add y).add
      (A.hasFDerivAt.comp_hasDerivWithinAt s (primitive_deriv hw s hs))
    rw [add_comm]
    have hh (r) (hr : r ∈ Icc 0 t) : v r = y + primitive b r + A (primitive w r) :=
      by rw [(h.balances hr).2,primitive_congr he hr]
    exact hl.congr hh (hh s hs)

theorem motion_of_classical (h : System A 0 b x y t w v)
    (hb : ContinuousOn b (Icc 0 t)) (he : ⇑f =ᵐ[τ] b) : Motion A f x y w v := by
  have hk := integral_of_classical h.pair (continuousOn_const.prodMk hb)
  refine ⟨hk.cont,fun s hs => ?_⟩
  have hh : ⇑((inject V).compLpL p τ f) =ᵐ[τ] fun s => ((0:V),b s) := by
    filter_upwards [(inject V).coeFn_compLpL f,he] with r hr hr'
    rw [hr,hr']
    rfl
  rw [primitive_congr hh hs]
  exact hk.law s hs

end NonLocalLib.Application.P10.Periodic.State
