module

public import NonLocalLib.Application.E6ContinueForm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · From the compact test identity to a uniform time derivative

This applies to a given weak trajectory, not merely to the solutions
already built from Euler data. Only the pressure gradient at almost
every time is needed. Neither a Radon derivative nor the extra p-moment
from the existence theorem is used.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E6Continue
open MeasureTheory Filter Topology Real Set
open E6Mild E6MildTests E6StepMoment E5Tests
open NonLocalLib.Kernel ImplicitFlow ContractiveExtension
open scoped NNReal ENNReal RealInnerProductSpace


namespace Distribution
open E6TimePairing Density Module
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} {κ : Measure (E × E)} {m a b : ℝ}
    {U : ℝ≥0 → Lp ℝ 1 μ} {f : Lp ℝ 1 μ} {G : ℝ → Energy κ}
    {η : ℝ → ℝ} {ψ : E → ℝ} {P : Energy κ}

omit [BorelSpace E] in
theorem Form.input (h : Form μ κ m f U) :
    ∃ G : ℝ → Energy κ, Entropy.Input μ κ m (fun t => U t.toNNReal) G := by
  obtain ⟨G,hG,hi⟩ := h.energy
  have hU : Continuous (fun t : ℝ => U t.toNNReal) := h.time.comp continuous_real_toNNReal
  refine ⟨G,hU,hG,fun a b ha hb => (hi a b ha hb).1,?_⟩
  intro a b ha hb ψ hd hk P hP
  obtain ⟨hg,ht⟩ := hi a b ha hb
  have hψ : Test κ ψ P := ⟨hP,hk.exists_bound_of_continuous hd.continuous⟩
  have hc : Continuous (fun t : ℝ => lin μ ψ (U t.toNNReal)) := (lin_cts hψ).comp hU
  have hgi := hg.integrable (by norm_num)
  have he := integrate hc hb (Integrable.const_inner (𝕜 := ℝ) P hgi)
    (fun _ hη => separated ht hd hk hP hη)
  rw [integral_inner hgi,real_inner_comm] at he
  rw [← hψ.subtract (L1.integrable_coeFn _) (L1.integrable_coeFn _)]
  exact he

omit [BorelSpace E] in
theorem from_weak (h : Weak μ κ m f U) : Form μ κ m f U := by
  obtain ⟨G,hG,h'⟩ := h.pressure_energy
  refine ⟨h.initial,h.time,G,Eventually.of_forall hG,?_⟩
  intro a b ha hb
  obtain ⟨hg,hi⟩ := h' a b ha hb
  refine ⟨hg,?_⟩
  intro φ hd hk hz
  obtain ⟨W,hW,_,_,he⟩ := hi φ hd hk
  refine ⟨W,fun t => (hW t).toLift,sub_eq_zero.mp ?_⟩
  have zero (t : ℝ) (ht : t ∉ Ioo a b) : lin μ (slice φ t) (U t.toNNReal) = 0 := by
    unfold lin
    apply integral_eq_zero_of_ae
    exact Eventually.of_forall fun x => by simp only [slice,hz t ht,mul_zero,Pi.zero_apply]
  rw [he,zero b (by simp),zero a (by simp),sub_zero]

variable [FiniteDimensional ℝ E] [Nontrivial E] [μ.IsAddHaarMeasure] {σ c : ℝ}

theorem Form.regular (h : Form μ (jumps μ σ c) m f U) (hσ : σ ∈ Ioo (0:ℝ) 2)
    (hc : 0 < c) (hm : 0 < m) (ha : 0 < a) :
    ∃ L, Regular μ a L (fun t => U t.toNNReal) := by
  obtain ⟨_,h'⟩ := h.input
  exact h'.regular hσ hc hm ha

theorem upgrade (hσ : σ ∈ Ioo (0:ℝ) 2) (hc : 0 < c) (hm : 0 < m)
    (h : Weak μ (jumps μ σ c) m f U) :
    Strong μ (jumps μ σ c) m f U :=
  ⟨h,fun _ ha => (from_weak h).regular hσ hc hm ha⟩

#print axioms Form.regular
#print axioms upgrade

end Distribution

end NonLocalLib.Application.E6Continue
