module

public import NonLocalLib.Application.P19LipschitzTests
public import NonLocalLib.Application.P19InitialMotion
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace ENNReal NNReal

namespace NonLocalLib.Application.P19.Steps

open NonLocalLib.Kernel.Trajectory
open NonLocalLib.Application.P19Recovery (bounded bounded_closed)

/-!
# P19 · Uniform displacement convergence with the velocity trace

The potential counts both orientations across the boundary, consistently
with the force. The initial displacement is prepared for this potential.
The initial velocity is approximable by ordinary Lipschitz tests but
need not itself have any uniform strain bound.
-/

variable {d : ℕ} {D : Set (Space d)} {σ : Measure (Pair d)}
    {ρ T K R L : ℝ} {p : Law} {S : Set (Field D)}
    {b : ℝ → Field D} {x w y q : ℕ → ℝ → Field D} {x₀ w₀ : Field D}

structure Setting (D : Set (Space d)) (σ : Measure (Pair d)) (p : Law) (K : ℝ) where
  average : Averages D σ
  tangent : ∀ t : ℝ, 0 ≤ t → p.f t ≤ K*t
  kp : 0 ≤ K
  domain : Integrable (supported D) σ
  finite : ∀ r : ℝ, 0 < r → ∀ u : Field D, Integrable (cost p r u) σ
  restricted : ∀ r : ℝ, 0 < r → ∀ u : Field D, Integrable (body p r u) σ
  meas : ∀ r : ℝ, 0 < r → ∀ u : Field D, AEStronglyMeasurable (quadratic r u) σ
  dense : ∀ u : Field D, ∀ ε : ℝ, 0 < ε → ∃ v : Field D, ‖u-v‖ ≤ ε ∧
    ∃ l : ℝ≥0, Test σ v l

variable (G : Setting D σ p K)

include G

theorem body_bound {r : ℝ} (rp : 0 < r) (u : Field D) :
    potential σ p r u ≤ fullEnergy σ p r u := by
  apply div_le_div_of_nonneg_right _ rp.le
  apply integral_mono (G.restricted _ rp u) (G.finite _ rp u)
  intro z
  by_cases h : z.2 ∈ D
  · rw [body,indicator_of_mem h]
  rw [body,indicator_of_notMem h]
  exact positive _ rp _ _

theorem compact_evolution [IsFiniteMeasure (volume.restrict D)]
    (hp : 0 < ρ) (ht : 0 ≤ T) (hb : ContinuousOn b (Icc 0 T))
    (cl : IsClosed S) (rp : 0 ≤ R)
    (m : ∀ n, Motion ρ T b (fullEnergy σ p (step n)) (x n) (w n) (y n) (q n))
    (hx : ∀ n, x n 0 = x₀) (hw : ∀ n, w n 0 = w₀)
    (hl : ∀ n, fullEnergy σ p (step n) x₀ ≤ L)
    (reg : Prepared (fun n => fullEnergy σ p (step n)) x₀)
    (bound : ∀ n, ∀ t ∈ Icc 0 T, x n t ∈ bounded S R) :
    ∃ (u : ℝ → Field D) (φ : ℕ → ℕ), StrictMono φ ∧
      ContinuousOn u (Icc 0 T) ∧ TendstoUniformlyOn (x ∘ φ) u atTop (Icc 0 T) ∧
      u 0 = x₀ ∧ HasDerivWithinAt u w₀ (Icc 0 T) 0 ∧
      ∀ t ∈ Icc 0 T, u t ∈ bounded S R := by
  have start (n : ℕ) :
      total ρ (fullEnergy σ p (step n)) (x n) (w n) 0 ≤ L + ρ/2 * ‖w₀‖^2 := by
    rw [total,hx,hw]
    exact add_le_add (hl n) le_rfl
  obtain ⟨M,_,he⟩ := uniform_energy hp hb m start
  have current (n : ℕ) (t : ℝ) (h : t ∈ Icc 0 T) :
      fullEnergy σ p (step n) (x n t) ≤ M :=
    (le_add_of_nonneg_right (mul_nonneg (half_pos hp).le (sq_nonneg _))).trans (he n t h)
  have compact (t : ℝ) (h : t ∈ Icc 0 T) :
      IsCompact (closure (range fun n => x n t)) :=
    G.average.compactAll p rp (fun n => bound n t h) (C := M)
      (fun _ r hr => G.finite r hr _) (fun n => G.restricted _ (step_pos n) _)
      (fun n => (body_bound G (step_pos n) _).trans (current n t h))
  obtain ⟨u,φ,mono,c,lim,init,bnd,_⟩ :=
    compact_data hp ht m he compact hx (bounded_closed cl R) bound
  refine ⟨u,φ,mono,c,lim,init,initial_derivative m lim ?_,bnd⟩
  apply initial_modulus hp ht hb m hx hw he _ reg
  intro ε ep
  obtain ⟨d,close,l,j⟩ := G.dense w₀ ε ep
  exact ⟨d,close,_,fun n t h => test_force G.average G.kp G.tangent j G.domain
    (step_pos n) (G.finite _ (step_pos n)) (G.meas _ (step_pos n) _) (x n t) (q n t)
    (current n t h) ((m n).gradient t h)⟩

-- claim: P19-t5-1@2
/-- Theorem 5.1, (5.1). With prepared initial displacement and the
two-orientation potential, obtain the strong right derivative as well as
uniform displacement convergence along reciprocal horizons. The proof
does not assume any common time modulus for the velocities. -/
theorem convergence [IsFiniteMeasure (volume.restrict D)]
    (hp : 0 < ρ) (ht : 0 < T) (hb : ContinuousOn b (Icc 0 T))
    (cl : IsClosed S) (rp : 0 ≤ R)
    (m : ∀ k, 0 < k →
      Motion ρ T b (fullEnergy σ p (reciprocal k)) (x k) (w k) (y k) (q k))
    (hx : ∀ k, 0 < k → x k 0 = x₀) (hw : ∀ k, 0 < k → w k 0 = w₀)
    (hl : ∀ k, 0 < k → fullEnergy σ p (reciprocal k) x₀ ≤ L)
    (reg : Prepared (fun k => fullEnergy σ p (reciprocal k)) x₀)
    (bound : ∀ k, 0 < k → ∀ t ∈ Icc 0 T, x k t ∈ bounded S R) :
    ∃ (u : ℝ → Field D) (φ : ℕ → ℕ), StrictMono φ ∧ (∀ n, 0 < φ n) ∧
      Tendsto (fun n => reciprocal (φ n)) atTop (𝓝 0) ∧
      ContinuousOn u (Icc 0 T) ∧ TendstoUniformlyOn (x ∘ φ) u atTop (Icc 0 T) ∧
      u 0 = x₀ ∧ HasDerivWithinAt u w₀ (Icc 0 T) 0 ∧
      ∀ t ∈ Icc 0 T, u t ∈ bounded S R := by
  have ip (n : ℕ) : 0 < index n := Nat.factorial_pos _
  have a : Prepared (fun n => fullEnergy σ p (step n)) x₀ := by
    intro η h
    obtain ⟨r,rpos,q⟩ := reg η h
    exact ⟨r,rpos,fun n => q (index n)⟩
  obtain ⟨u,φ,mono,c,lim,init,der,bnd⟩ := compact_evolution G
    (x := x ∘ index) (w := w ∘ index) (y := y ∘ index) (q := q ∘ index)
    hp ht.le hb cl rp (fun n => m _ (ip n)) (fun n => hx _ (ip n))
    (fun n => hw _ (ip n)) (fun n => hl _ (ip n)) a (fun n => bound _ (ip n))
  exact ⟨u,index ∘ φ,index_mono.comp mono,fun n => ip (φ n),step_zero.comp mono.tendsto_atTop,
    c,lim,init,der,bnd⟩

#print axioms compact_evolution
#print axioms convergence

end NonLocalLib.Application.P19.Steps
end
