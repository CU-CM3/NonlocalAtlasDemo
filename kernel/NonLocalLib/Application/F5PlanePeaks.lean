module

public import NonLocalLib.Application.F5PlanePenalty
public import NonLocalLib.Application.F5PlaneDoubling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The upper test pins both maximizers to its point of contact
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Planar
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {s α b r t R C A : ℝ} {x y z h v : H} {f g : H → ℝ}

variable [FiniteDimensional ℝ H]

theorem peaks (hf : Continuous f) (hg : Continuous g) (hA : 0 < A)
    (ht : Above (f+g) 0 v A) :
    ∃ r > (0:ℝ), ∃ p : ℕ → H × H, Tendsto p atTop (𝓝 (0,0)) ∧
      ∀ᶠ i in atTop, ∃ k > (0:ℝ), Peak f g v A k r (p i).1 (p i).2 := by
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp ht
  let K := closedBall (0:H) (δ/2)
  have hc : IsCompact K := isCompact_closedBall _ _
  have hz : (0:H) ∈ K := mem_closedBall_self (by positivity)
  let U (a : H × H) := score f g v A a.1 a.2
  let V (a : H × H) := ‖a.1-a.2‖^2
  have hu : Continuous U := by unfold U score; fun_prop
  have hv : Continuous V := by unfold V; fun_prop
  have huq (w : H × H) (hw : w ∈ K ×ˢ K) (hwv : V w = 0)
      (hwu : U (0,0) ≤ U w) : w = (0,0) := by
    rcases w with ⟨y,z⟩
    have e : y = z := by simpa [V,sub_eq_zero] using hwv
    subst z
    have hy : ‖y‖ ≤ δ/2 := by simpa [K] using hw.1
    have u := h (y:=y) (by rw [dist_zero_right]; linarith)
    simp only [Pi.add_apply,zero_add] at u
    simp [U,score] at hwu
    have : ‖y‖ = 0 := by
      by_contra err
      linarith [mul_pos hA (sq_pos_of_ne_zero err)]
    simp [norm_eq_zero.mp this]
  obtain ⟨p,hp,mp⟩ := penalized (hc.prod hc)
    (show ((0:H),(0:H)) ∈ K ×ˢ K from ⟨hz,hz⟩) hu hv (by simp [V])
    (fun _ => sq_nonneg _) huq
  refine ⟨δ/4,by positivity,p,hp,?_⟩
  filter_upwards [(continuous_fst.continuousAt.tendsto.comp hp).eventually (ball_mem_nhds _ (by positivity : 0 < δ/4)),
    (continuous_snd.continuousAt.tendsto.comp hp).eventually (ball_mem_nhds _ (by positivity : 0 < δ/4))] with i hi hj
  have shift {x w : H} (hx : x ∈ ball (0:H) (δ/4)) (hw : ‖w‖ < δ/4) :
      x+w ∈ K := by
    rw [mem_ball,dist_zero_right] at hx
    rw [show K = closedBall (0:H) (δ/2) from rfl,mem_closedBall,dist_zero_right]
    linarith [norm_add_le x w]
  obtain ⟨k,hk,m⟩ := (mp i).2
  exact ⟨k,hk,fun a b ha hb => m ((p i).1+a,(p i).2+b) ⟨shift hi ha,shift hj hb⟩⟩

end NonLocalLib.Application.F5.Planar
