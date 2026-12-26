module

public import NonLocalLib.Application.I6
public import NonLocalLib.Kernel.CellBox
import Mathlib.Tactic.Linarith

/-!
# Optimal pairs for a weak state equation

Keep the primal variable in its own space. The cost is the original half
quadratic, and minimization is over every feasible state-control pair.
The adjoint and the state are constrained by the same weak equation.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.I6

open NonLocalLib.Kernel.Optimality
open scoped RealInnerProductSpace

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

def objective (t : H) (μ : ℝ) (x z : H) : ℝ :=
  ‖x - t‖ ^ 2 / 2 + μ / 2 * ‖z‖ ^ 2

def Optimal (state : H → E → Prop) (J : E →L[ℝ] H) (K : Set H) (t : H)
    (μ : ℝ) (u : E) (z : H) : Prop :=
  z ∈ K ∧ state z u ∧ ∀ w ∈ K, ∀ v, state w v →
    objective t μ (J u) z ≤ objective t μ (J v) w

def System (state : H → E → Prop) (J : E →L[ℝ] H) (K : Set H) (t : H) (μ : ℝ) : Prop :=
  (∃! pair : E × H, Optimal state J K t μ pair.1 pair.2) ∧
  ∀ u z, Optimal state J K t μ u z ↔
    z ∈ K ∧ state z u ∧ ∃ p, state (J u - t) p ∧
      ∀ w ∈ K, 0 ≤ ⟪J p + μ • z, w - z⟫

theorem optimal_iff_reduced (state : H → E → Prop) (J : E →L[ℝ] H)
    (U : H →L[ℝ] E) (solves : ∀ z u, state z u ↔ u = U z) (K : Set H) (t : H)
    (μ : ℝ) (u : E) (z : H) :
    Optimal state J K t μ u z ↔
      z ∈ K ∧ u = U z ∧ IsMinOn (cost (J.comp U) t μ) K z := by
  have scale (w : H) :
      cost (J.comp U) t μ w = 2 * objective t μ (J (U w)) w := by
    unfold cost objective
    rw [ContinuousLinearMap.comp_apply]
    ring
  constructor
  · rintro ⟨hz, hu, h⟩
    obtain rfl := (solves z u).mp hu
    refine ⟨hz, rfl, ?_⟩
    intro w hw
    change cost _ _ _ z ≤ cost _ _ _ w
    rw [scale, scale]
    exact mul_le_mul_of_nonneg_left (h w hw _ ((solves w _).mpr rfl)) (by norm_num)
  · rintro ⟨hz, rfl, h⟩
    refine ⟨hz, (solves z _).mpr rfl, ?_⟩
    intro w hw v hv
    rw [(solves w v).mp hv]
    have aux : cost (J.comp U) t μ z ≤ cost (J.comp U) t μ w := h hw
    rwa [scale, scale, mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)] at aux

variable [CompleteSpace H]

theorem pair_system (state : H → E → Prop) (J : E →L[ℝ] H)
    (U : H →L[ℝ] E) (solves : ∀ z u, state z u ↔ u = U z)
    (symm : (J.comp U).IsSymmetric)
    {K : Set H} (ne : K.Nonempty) (closed : IsClosed K) (cv : Convex ℝ K)
    (t : H) {μ : ℝ} (pos : 0 < μ) : System state J K t μ := by
  obtain ⟨⟨q, ⟨hq, minq⟩, one⟩, test⟩ :=
    fractionalControl (J.comp U) symm t pos ne closed cv
  have eq := optimal_iff_reduced state J U solves K t μ
  constructor
  · refine ⟨(U q, q), (eq _ _).mpr ⟨hq, rfl, minq⟩, ?_⟩
    rintro ⟨v,w⟩ hv
    obtain ⟨hw, heq, hm⟩ := (eq v w).mp hv
    have e : w = q := one w ⟨hw, hm⟩
    exact Prod.ext (heq.trans (congrArg U e)) e
  · intro u z
    rw [eq, solves]
    constructor
    · rintro ⟨hz, rfl, hm⟩
      refine ⟨hz, rfl, U (J (U z) - t), (solves _ _).mpr rfl, ?_⟩
      intro w hw
      rw [add_comm]
      exact (test _ hz).mp hm w hw
    · rintro ⟨hz, rfl, p, hp, h⟩
      rw [(solves _ p).mp hp] at h
      refine ⟨hz, rfl, (test _ hz).mpr ?_⟩
      intro w hw
      rw [add_comm]
      exact h w hw

end NonLocalLib.Application.I6
