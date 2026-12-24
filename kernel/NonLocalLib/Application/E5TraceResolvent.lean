module

public import NonLocalLib.Application.E6Elliptic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# E5 · The nonlinear boundary resolvent with homogeneous jump energy

De Pablo, Quirós, Rodríguez and Vázquez, arXiv:1001.2383v1 (2010).
PDF pp. 9–11, (3.6)–(3.11), Theorem 3.1.
SHA256 1733ffa92765e8e14fa16b15eb498521d99b8c19c5647881eb47924b8d5b27aa.

The corrected statement concerns the trace in the order-one jump form.
It requires the natural trace integral and homogeneous energy, and
makes no global bulk L² assertion about a harmonic representative.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E5TraceResolvent
open MeasureTheory Real Filter Topology E6Mild E6MildTests E6Elliptic
open E6StepMoment NonLocalLib.Kernel ImplicitFlow ContractiveExtension OrderGap
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {κ : Measure (X × X)} {m h B c : ℝ} {J : Resolver μ}

theorem cap (hm : 0 < m) (hh : 0 < h) (hJ : Stationary μ κ m J)
    (f : bounded μ) (hB : 0 ≤ B) (hf : Cap μ f.val B) :
    Cap μ (J h f).val B := by
  obtain ⟨G,hG⟩ := hJ h hh f
  have ha (n : ℕ) : Cap μ (J h f).val (B+E6Dissipation.ε n) :=
    maximum hm hh (add_pos_of_nonneg_of_pos hB (E6Dissipation.ε_pos n)) hG
      (Lp.stronglyMeasurable _).measurable (L1.integrable_coeFn _)
      (hf.mono fun _ hx => hx.trans (le_add_of_nonneg_right (E6Dissipation.ε_pos n).le))
  have ht := E6Dissipation.ε_lim.const_add B
  rw [add_zero] at ht
  filter_upwards [ae_all_iff.mpr ha] with x hx
  exact ge_of_tendsto ht (Eventually.of_forall hx)

theorem pair (hm : 0 < m) (hh : 0 < h) (hJ : Stationary μ κ m J) (f g : bounded μ) :
    gap μ (J h f).val (J h g).val ≤ gap μ f.val g.val := by
  obtain ⟨G,hG⟩ := hJ h hh f
  obtain ⟨F,hF⟩ := hJ h hh g
  exact hG.gap hF hm hh (L1.integrable_coeFn _) (L1.integrable_coeFn _)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

theorem jump_solver (μ : Measure E) (σ c : ℝ) (hm : 0 < m) :
    ∃ J : Resolver μ, Stationary μ (jumps μ σ c) m J :=
  stationary (withDensity_absolutelyContinuous _ _) hm

-- claim: E5-t3-1@2
/-- For the trace form at order one, a unique solution for each
bounded integrable datum, positive-part contraction, preservation of
nonnegativity and every essential upper bound on the absolute value.
Although (3.6) has unit time step, this holds simultaneously for every
positive step h. The pressure is uniquely determined by the trace. -/
theorem resolvent (μ : Measure E) (hm : 0 < m) (_hc : 0 < c) :
    ∃ J : Resolver μ, Stationary μ (jumps μ 1 c) m J ∧
      ∀ h > (0:ℝ), ∀ f : bounded μ,
      (∀ u G, E6Jump.Step μ (jumps μ 1 c) m h u f.val G → u =ᵐ[μ] (J h f).val) ∧
      (∀ g : bounded μ, gap μ (J h f).val (J h g).val ≤ gap μ f.val g.val) ∧
      (0 ≤ᵐ[μ] (f.val : E → ℝ) → 0 ≤ᵐ[μ] ((J h f).val : E → ℝ)) ∧
      (∀ B ≥ (0:ℝ), Cap μ f.val B → Cap μ (J h f).val B) := by
  obtain ⟨J,hJ⟩ := jump_solver μ 1 c hm
  refine ⟨J,hJ,?_⟩
  intro h hh f
  obtain ⟨G,hG⟩ := hJ h hh f
  exact ⟨fun _ _ hu => E6Elliptic.unique hm hh (L1.integrable_coeFn _) hu hG,
    pair hm hh hJ f,E6Elliptic.nonnegative hm hh (L1.integrable_coeFn _) hG,
    fun _ hB => cap hm hh hJ f hB⟩

#print axioms resolvent

end NonLocalLib.Application.E5TraceResolvent
