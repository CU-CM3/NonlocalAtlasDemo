module
public import NonLocalLib.Kernel.SliceCrossing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing cross-boundary cost under a spatial envelope
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open scoped RealInnerProductSpace
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal

variable {d : ℕ} {q : Body d} {U O : Set (Body d)}
variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V]
variable {w : Body d → V} {z : ℕ → Body d → V}
variable {f J : ℝ → ℝ} {a b M C K ε : ℝ} {δ : ℕ → ℝ}
variable (P : Projection (Body d) V)

variable {G : Body d → ℝ}

/-- A boundary decay condition allowing fields supported up to the
boundary. For example take constant G for a Lipschitz zero extension. -/
def ExitControl (U : Set (Body d)) (w : Body d → V) (G : Body d → ℝ) :=
  ∀ᵐ x ∂volume.restrict U, ∀ y ∉ U, ‖w y-w x‖^2 ≤ G x * dist y x ^ 2

theorem Projection.exit_density (ht : ∀ t ≥ 0, f t ≤ a*t) (ha : 0 < a) (he : 0 < ε)
    (hC : 0 ≤ C) (hj : ∀ t ∈ Ico (0:ℝ) 1, J t ∈ Icc 0 K)
    {ξ x : Body d} (hξ : ξ ∈ ball (0:Body d) 1)
    (hg : 0 ≤ G x) (hex : ∀ y ∉ U, ‖w y-w x‖^2 ≤ G x * dist y x ^ 2) :
    P.cross U C J f ε w (ξ,x) ≤ ENNReal.ofReal (C*K*a*G x) := by
  by_cases h : x+ε • ξ ∈ U
  · rw [cross,indicator_of_notMem (show (ξ,x) ∉ exits U ε from fun hn => hn h)]
    exact bot_le
  rw [cross,indicator_of_mem (show (ξ,x) ∈ exits U ε from h)]
  have hu := hex _ h
  rw [dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg he.le] at hu
  have hr := mem_ball_zero_iff.mp hξ
  have hl := hj ‖ξ‖ ⟨norm_nonneg _,hr⟩
  let v := P.read (ξ,w (x+ε • ξ)) - P.read (ξ,w x)
  have hq : v^2 ≤ G x * (ε * ‖ξ‖) ^ 2 := by
    have hd := pow_le_pow_left₀ (norm_nonneg _) (P.lipschitz ξ (w (x+ε • ξ)) (w x)) 2
    rw [Real.norm_eq_abs,sq_abs] at hd
    exact hd.trans hu
  have hi : v^2 / (ε * ‖ξ‖) ≤ G x * ε := by
    by_cases hz : ξ = 0
    · simp [hz,mul_nonneg hg he.le]
    rw [div_le_iff₀ (mul_pos he (norm_pos_iff.mpr hz))]
    refine hq.trans ?_
    calc
      _ = (G x * ε * (ε * ‖ξ‖)) * ‖ξ‖ := by ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) hr.le
  apply ENNReal.ofReal_le_ofReal
  change C * J ‖ξ‖ / ε * f (v^2 / (ε*‖ξ‖)) ≤ _
  refine (mul_le_mul_of_nonneg_left
    ((ht _ (by positivity)).trans (mul_le_mul_of_nonneg_left hi ha.le))
    (div_nonneg (mul_nonneg hC hl.1) he.le)).trans ?_
  rw [div_mul_eq_mul_div,div_le_iff₀ he]
  calc
    _ = C * J ‖ξ‖ * (a * (G x * ε)) := by ring
    _ ≤ C * K * (a * (G x * ε)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl.2 hC) (by positivity)
    _ = _ := by ring

theorem Projection.exit_limit (ht : ∀ t ≥ 0, f t ≤ a*t) (ha : 0 < a)
    (hC : 0 ≤ C) (hK : 0 ≤ K) (hj : ∀ t ∈ Ico (0:ℝ) 1, J t ∈ Icc 0 K)
    (hJ : Measurable J) (hf : Measurable f) (hU : IsOpen U) (hw : Measurable w)
    (hd : ∀ n, 0 < δ n) (hdl : Tendsto δ atTop (𝓝 0))
    (hG : IntegrableOn G U) (hg : ∀ᵐ x ∂volume.restrict U, 0 ≤ G x)
    (hex : ExitControl U w G) :
    Tendsto (fun n => P.exiting U C J f (δ n) w) atTop (𝓝 0) := by
  let B := ball (0:Body d) 1
  let μ := (volume.restrict B).prod (volume.restrict U)
  let F := fun n => P.cross U C J f (δ n) w
  let A := fun p : Body d × Body d => ENNReal.ofReal (C*K*a*G p.2)
  have hF (n) : Measurable (F n) :=
    (P.meas_density hJ hf hw C (δ n)).indicator (exits_meas hU.measurableSet _)
  have hξ : ∀ᵐ p ∂μ, p.1 ∈ B := Measure.quasiMeasurePreserving_fst.ae
    (ae_restrict_mem measurableSet_ball)
  have hx : ∀ᵐ p ∂μ, p.2 ∈ U ∧ 0 ≤ G p.2 ∧
      ∀ y ∉ U, ‖w y-w p.2‖^2 ≤ G p.2 * dist y p.2 ^ 2 :=
    Measure.quasiMeasurePreserving_snd.ae ((ae_restrict_mem hU.measurableSet).and (hg.and hex))
  have h₁ (n) : F n ≤ᵐ[μ] A := by
    filter_upwards [hξ,hx] with p hp h
    exact P.exit_density ht ha (hd n) hC hj hp h.2.1 h.2.2
  have h₂ : (∫⁻ p, A p ∂μ) ≠ ∞ := by
    have hfi : IsFiniteMeasure (volume.restrict B) :=
      isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    have h' : Integrable (fun p : Body d × Body d => C*K*a*G p.2) μ :=
      (hG.const_mul (C*K*a)).comp_snd _
    unfold A
    rw [← ofReal_integral_eq_lintegral_ofReal h' (hx.mono fun p h =>
      mul_nonneg (by positivity) h.2.1)]
    exact ENNReal.ofReal_ne_top
  have h₃ : ∀ᵐ p ∂μ, Tendsto (fun n => F n p) atTop (𝓝 0) := by
    filter_upwards [hx] with p hp
    have H : Tendsto (fun n => p.2 + δ n • p.1) atTop (𝓝 p.2) := by
      simpa using (tendsto_const_nhds (x := p.2)).add (hdl.smul_const p.1)
    apply tendsto_const_nhds.congr'
    filter_upwards [H.eventually (hU.mem_nhds hp.1)] with n hn
    exact (indicator_of_notMem (show p ∉ exits U (δ n) from fun h => h hn) _).symm
  have h := tendsto_lintegral_of_dominated_convergence (μ := μ) (f := fun _ => 0) A hF h₁ h₂ h₃
  rw [lintegral_zero] at h
  exact h

#print axioms Projection.exit_density
#print axioms Projection.exit_limit

end NonLocalLib.Kernel.SliceLimit
