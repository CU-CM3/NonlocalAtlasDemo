module

public import NonLocalLib.Kernel.Gamma

/-!
# Diverging penalties and hard constraints

A nonnegative lower semicontinuous penalty multiplied by a coefficient
tending to infinity enforces its zero set in the sequential Γ-limit.
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ENNReal

namespace NonLocalLib.Kernel.Gamma

variable {X : Type*}

def penalized (K P : X → ℝ≥0∞) (a : ℕ → ℝ≥0∞) (n : ℕ) (x : X) : ℝ≥0∞ :=
  K x + a n * P x

def constrained (K P : X → ℝ≥0∞) (x : X) : ℝ≥0∞ :=
  if P x = 0 then K x else ∞

variable {K P : X → ℝ≥0∞} {a : ℕ → ℝ≥0∞} {v : ℕ → X} {x : X}

/-- The lower bound includes limits with a strictly positive or infinite penalty. -/
theorem penalty_lower (ha : Tendsto a atTop (𝓝 ∞))
    (hk : K x ≤ liminf (fun n => K (v n)) atTop)
    (hp : P x ≤ liminf (fun n => P (v n)) atTop) :
    constrained K P x ≤ liminf (fun n => penalized K P a n (v n)) atTop := by
  unfold constrained penalized
  split_ifs with h
  · exact hk.trans (liminf_le_liminf (Eventually.of_forall fun _ => le_self_add))
  · obtain ⟨c, hc, hc'⟩ := exists_between (pos_of_ne_zero h)
    have ht : Tendsto (fun n => a n * c) atTop (𝓝 ∞) := by
      simpa only [ENNReal.top_mul hc.ne'] using ENNReal.Tendsto.mul_const
        (b := c) ha (Or.inl ENNReal.top_ne_zero)
    refine ht.liminf_eq.symm.trans_le (liminf_le_liminf ?_)
    filter_upwards [eventually_lt_of_lt_liminf (hc'.trans_le hp)] with n hn
    exact (mul_le_mul_right hn.le _).trans le_add_self

/-- Constant sequences are exact recovery sequences on the constraint set. -/
theorem penalty_upper (K P : X → ℝ≥0∞) (a : ℕ → ℝ≥0∞) (x : X) :
    limsup (fun n => penalized K P a n x) atTop ≤ constrained K P x := by
  by_cases h : P x = 0
  · simp [constrained, penalized, h]
  · simp [constrained, h]

theorem penalty_limit [TopologicalSpace X] (ha : Tendsto a atTop (𝓝 ∞))
    (hk : ∀ (v : ℕ → X) (x : X), Tendsto v atTop (𝓝 x) →
      K x ≤ liminf (fun n => K (v n)) atTop)
    (hp : ∀ (v : ℕ → X) (x : X), Tendsto v atTop (𝓝 x) →
      P x ≤ liminf (fun n => P (v n)) atTop) :
    Limit (penalized K P a) (constrained K P) := by
  apply of_sequences
  · intro v x hv
    exact penalty_lower ha (hk v x hv) (hp v x hv)
  · intro x
    exact ⟨fun _ => x, tendsto_const_nhds, penalty_upper K P a x⟩

/-- For a convergent subsequence, a uniform finite energy bound identifies
the hard constraint even without minimality. -/
theorem zero_of_bounded [TopologicalSpace X]
    (h : Limit (penalized K P a) (constrained K P)) {M : ℝ≥0∞} (hm : M < ∞)
    (hb : ∀ n, penalized K P a n (v n) ≤ M) (hc : Cluster v x) : P x = 0 := by
  obtain ⟨φ, hφ, ht⟩ := hc
  have hl := h.lower φ hφ _ _ ht
  have hl' : constrained K P x ≤ M :=
    hl.trans ((liminf_le_liminf (u := fun _ => M)
      (Eventually.of_forall (fun i => hb (φ i)))).trans_eq tendsto_const_nhds.liminf_eq)
  by_contra hn
  rw [constrained, ite_eq_right hn] at hl'
  exact hm.not_ge hl'

end NonLocalLib.Kernel.Gamma
