module

public import NonLocalLib.Kernel.VelocityContinuity
public import NonLocalLib.Kernel.VelocityRepresentative
import Mathlib.Tactic.Linarith

/-!
# Work inequality at every time, including the two endpoints

The spatial estimates enter separately at the initial state and at the limit.
Only an asymptotic upper bound is used at the initial state.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Trajectory
open Filter Set Topology MeasureTheory
open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {ρ T C t : ℝ} {b u : ℝ → H} {p : ℕ → H → ℝ}
    {x w a g : ℕ → ℝ → H} {S : Set H}

variable {db : ℝ → H} {x₀ w₀ : H} {L : ℝ}

theorem workAt (hρ : 0 < ρ)
    (hb : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (db t) (Icc 0 T) t)
    (hd : ContinuousOn db (Icc 0 T))
    (hm : ∀ n, Motion ρ T b (p n) (x n) (w n) (a n) (g n))
    (he : ∀ n, ∀ t ∈ Icc 0 T, total ρ (p n) (x n) (w n) t ≤ C)
    (h₀ : ∀ n, x n 0 = x₀) (hv : ∀ n, w n 0 = w₀)
    (hi : ∀ c > L, ∀ᶠ n in atTop, p n x₀ < c)
    (hx : ∀ t ∈ Icc 0 T, Tendsto (fun n => x n t) atTop (𝓝 (u t)))
    (G : H → ℝ)
    (hl : ∀ t ∈ Icc 0 T, ∀ c < G (u t), ∀ᶠ n in atTop, c < p n (x n t))
    {z : ℝ → H} (ht : t ∈ Icc 0 T)
    (hw : ∀ q : H, Tendsto (fun n => ⟪w n t,q⟫) atTop (𝓝 ⟪z t,q⟫)) :
    G (u t) + ρ / 2 * ‖z t‖ ^ 2 - ⟪b t,u t⟫ ≤
      L + ρ / 2 * ‖w₀‖ ^ 2 - ⟪b 0,x₀⟫ - ∫ s in (0 : ℝ)..t, ⟪db s,u s⟫ := by
  let A := ρ / 2 * ‖w₀‖ ^ 2 - ⟪b 0,x₀⟫
  let B := ∫ s in (0 : ℝ)..t, ⟪db s,u s⟫
  let e : ℕ → ℝ := fun n => (∫ s in (0 : ℝ)..t, ⟪db s,x n s⟫) - ⟪b t,x n t⟫
  have D : Tendsto e atTop (𝓝 (B - ⟪b t,u t⟫)) :=
    (work_integral_limit hρ hd hm he h₀ hx ht).sub
      ((tendsto_const_nhds (x := b t)).inner (𝕜 := ℝ) (hx t ht))
  by_contra! bad
  let ε := (G (u t) + ρ / 2 * ‖z t‖^2 + (B - ⟪b t,u t⟫) - (L + A))/(4 + ρ/2)
  have ep : 0 < ε := by
    apply div_pos _ (by linarith)
    unfold B A
    linarith
  have hp := hl t ht (G (u t) - ε) (by linarith)
  have hk := weakKineticLower hw (‖z t‖^2 - ε) (by linarith)
  have ha := hi (L + ε) (by linarith)
  have hf := D.eventually (lt_mem_nhds (show B - ⟪b t,u t⟫ - ε < B - ⟪b t,u t⟫ by linarith))
  obtain ⟨n,hn,hn',hn'',hn'''⟩ := (hp.and (hk.and (ha.and hf))).exists
  have eq : p n (x n t) + ρ / 2 * ‖w n t‖^2 + e n = p n x₀ + A := by
    have h := (hm n).work_balance hb hd ht
    rw [total,total,h₀,hv] at h
    unfold e A
    linarith
  change B - ⟪b t,u t⟫ - ε < e n at hn'''
  have de : ε * (4 + ρ/2) =
      G (u t) + ρ / 2 * ‖z t‖^2 + (B - ⟪b t,u t⟫) - (L + A) :=
    div_mul_cancel₀ _ (by linarith)
  linarith only [hn,mul_lt_mul_of_pos_left hn' (half_pos hρ),hn'',hn''',de,eq,ep]

variable [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

theorem continuousWork (hT : 0 < T) (hs : Dense S) (ha : TestedBound T a S)
    (hρ : 0 < ρ)
    (hb : ∀ t ∈ Icc 0 T, HasDerivWithinAt b (db t) (Icc 0 T) t)
    (hd : ContinuousOn db (Icc 0 T))
    (hm : ∀ n, Motion ρ T b (p n) (x n) (w n) (a n) (g n))
    (he : ∀ n, ∀ t ∈ Icc 0 T, total ρ (p n) (x n) (w n) t ≤ C)
    (h₀ : ∀ n, x n 0 = x₀) (hv : ∀ n, w n 0 = w₀)
    (hi : ∀ c > L, ∀ᶠ n in atTop, p n x₀ < c)
    (hx : ∀ t ∈ Icc 0 T, Tendsto (fun n => x n t) atTop (𝓝 (u t)))
    (G : H → ℝ)
    (hl : ∀ t ∈ Icc 0 T, ∀ c < G (u t), ∀ᶠ n in atTop, c < p n (x n t)) :
    ∃ z : ℝ → H, z 0 = w₀ ∧
      (∀ q : H, ContinuousOn (fun r => ⟪z r,q⟫) (Icc 0 T)) ∧
      (∀ ψ dψ : ℝ → H, ContinuousOn dψ (Icc 0 T) →
        (∀ t ∈ Icc 0 T, HasDerivWithinAt ψ (dψ t) (Icc 0 T) t) → ψ 0 = 0 → ψ T = 0 →
        (∫ t in Icc (0 : ℝ) T, ⟪z t,ψ t⟫) = -(∫ t in Icc (0 : ℝ) T, ⟪u t,dψ t⟫)) ∧
      ∀ t ∈ Icc 0 T,
        (∀ c < ‖z t‖^2, ∀ᶠ n in atTop, c < ‖w n t‖^2) ∧
        G (u t) + ρ / 2 * ‖z t‖ ^ 2 - ⟪b t,u t⟫ ≤
      L + ρ / 2 * ‖w₀‖ ^ 2 - ⟪b 0,x₀⟫ - ∫ s in (0 : ℝ)..t, ⟪db s,u s⟫ := by
  let M := Real.sqrt (2*C/ρ)
  have bd (s : ℝ) (hst : s ∈ Icc 0 T) (n : ℕ) : ‖w n s‖ ≤ M := by
    apply Real.le_sqrt_of_sq_le
    rw [le_div_iff₀ hρ]
    have f := he n s hst
    unfold total at f
    linarith [(hm n).nonneg s hst]
  have Hs := fun s (hst : s ∈ Icc 0 T) => pointwiseVelocity hT hst hm hs ha hx (bd s hst)
  let z : ℝ → H := fun s => if hst : s ∈ Icc 0 T then (Hs s hst).choose else 0
  have bz (s : ℝ) (hst : s ∈ Icc 0 T) : ‖z s‖ ≤ M := by
    simp only [z,dite_eq_left hst]
    exact (Hs s hst).choose_spec.1
  have wz (s : ℝ) (hst : s ∈ Icc 0 T) (q : H) :
      Tendsto (fun n => ⟪w n s,q⟫) atTop (𝓝 ⟪z s,q⟫) := by
    simp only [z,dite_eq_left hst]
    exact (Hs s hst).choose_spec.2.2 _
  refine ⟨z,?_,continuousVelocity hs (Real.sqrt_nonneg _) bz (fun _ hq => continuousTest hm ha wz hq),
    pointwiseParts hρ hT.le hm he h₀ hx wz,fun s hst =>
    ⟨weakKineticLower (wz s hst),workAt hρ hb hd hm he h₀ hv hi hx G hl hst (wz s hst)⟩⟩
  have h := wz 0 ⟨le_rfl,hT.le⟩ (z 0 - w₀)
  simp only [hv] at h
  have e := tendsto_nhds_unique h tendsto_const_nhds
  exact sub_eq_zero.mp (inner_self_eq_zero (𝕜 := ℝ) |>.mp (by rw [inner_sub_left,e,sub_self]))

#print axioms workAt
#print axioms continuousWork
end NonLocalLib.Kernel.Trajectory
