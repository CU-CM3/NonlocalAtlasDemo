module

public import NonLocalLib.Kernel.MultiplierLimit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Degree normalization of the lower bound and of every recovery sequence -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.RadialGraph
open MeasureTheory Filter Topology Set CellAverage

open scoped ENNReal

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [SecondCountableTopology X] {μ : Measure X} [IsProbabilityMeasure μ]
    {ν : ℕ → Measure X} [∀ n, IsProbabilityMeasure (ν n)]
    {η : ℝ → ℝ} {d p : ℕ} {ε : ℕ → ℝ}

variable {q : ℕ → X → ℝ} {Q : X → ℝ} {F : ℕ → (X → ℝ) → ℝ}
    {G : (X → ℝ) → ℝ≥0∞} {S : Sampling μ ν ε}

def down (q u : X → ℝ) := fun x => (Real.sqrt (q x))⁻¹ * u x
def up (q u : X → ℝ) := fun x => Real.sqrt (q x) * u x

omit [IsProbabilityMeasure μ] [SecondCountableTopology X] in
theorem Sampling.finite_mem (S : Sampling μ ν ε) (n : ℕ) (v : X → ℝ) :
    MemLp v 2 (ν n) := by
  classical
  have hs : ∀ᵐ x ∂ν n, x ∈ S.points n := by
    rw [← (S.push n).map_eq,ae_map_iff (p := fun x => x ∈ S.points n)
      (S.push n).measurable.aemeasurable (S.points n).measurableSet]
    exact Eventually.of_forall (S.finite n)
  have hi : MemLp (fun x => ∑ b ∈ S.points n, ({b} : Set X).indicator
      (fun _ => v b) x) 2 (ν n) := by
    exact memLp_finsetSum _ fun b _ =>
      (memLp_const _).indicator (measurableSet_singleton b).nullMeasurableSet
  apply hi.ae_eq
  filter_upwards [hs] with x hx
  simp [indicator,hx]

omit [IsProbabilityMeasure μ] [∀ n, IsProbabilityMeasure (ν n)] [SecondCountableTopology X] [BorelSpace X] in
theorem Sampling.positive (S : Sampling μ ν ε)
    (D : DegreeLimit μ (fun n => q n ∘ S.move n) Q) (hq : ∀ n, Measurable (q n)) :
    ∀ᶠ n in atTop, ∀ᵐ x ∂ν n, 0 < q n x := by
  obtain ⟨b,B,hb,_,ht⟩ := D.bounds
  filter_upwards [ht] with n hn
  rw [← (S.push n).map_eq,ae_map_iff (S.push n).measurable.aemeasurable
    (measurableSet_lt measurable_const (hq n))]
  exact hn.mono fun _ hx => hb.trans_le hx.1

omit [SecondCountableTopology X] in
theorem SampleLimit.normalized (H : SampleLimit 2 S F G)
    (D : DegreeLimit μ (fun n => q n ∘ S.move n) Q) (hq : ∀ n, Measurable (q n))
    (hf : ∀ n (u v : X → ℝ), u =ᵐ[ν n] v → F n u = F n v) :
    SampleLimit 2 S (fun n u => F n (down (q n) u)) (fun u => G (down Q u)) := by
  have hm {u : X → ℝ} (hu : MemLp u (↑(2:ℕ)) μ) : MemLp (down Q u) (↑(2:ℕ)) μ := by
    unfold down
    simpa only [Nat.cast_ofNat] using D.invRoot.limit_mem (u := u) (by simpa using hu)
  constructor
  · intro φ hφ u v hu hv he
    refine H.below φ hφ _ (fun n => down (q (φ n)) (v n)) (hm hu)
      (fun n => by simpa using S.finite_mem (φ n) (down (q (φ n)) (v n))) ?_
    exact (D.invRoot.pick hφ).strong (u := u) (v := fun n => v n ∘ S.move (φ n))
      (by simpa using hu) (fun n => by simpa using (hv n).comp_measurePreserving (S.push _)) he
  intro u hu
  obtain ⟨v,hv,ht,hF⟩ := H.recover _ (hm hu)
  refine ⟨fun n => up (q n) (v n),fun n => by simpa using S.finite_mem n (up (q n) (v n)),?_,?_⟩
  · have hv' (n : ℕ) : MemLp (v n ∘ S.move n) 2 μ := by
      simpa using (hv n).comp_measurePreserving (S.push _)
    have h := D.root.strong (u := down Q u) (by simpa using hm hu) hv' ht
    obtain ⟨b,B,hb,hl,_⟩ := D.inRange
    refine h.congr fun n => integral_congr_ae ?_
    filter_upwards [hl] with x hx
    have hh : 0 < Real.sqrt (Q x) := Real.sqrt_pos.mpr (hb.trans_le hx.1)
    simp only [up,down,Function.comp_apply,mul_inv_cancel_left₀ hh.ne']
  · refine (limsup_le_limsup ?_).trans hF
    filter_upwards [S.positive D hq] with n hn
    apply le_of_eq
    apply congrArg ENNReal.ofReal
    apply hf
    filter_upwards [hn] with x hx
    exact inv_mul_cancel_left₀ (Real.sqrt_pos.mpr hx).ne' _

omit [BorelSpace X] [SecondCountableTopology X] in
theorem energy_respects (η : ℝ → ℝ) (d p : ℕ) (r : ℝ) (u v : X → ℝ)
    (h : u =ᵐ[μ] v) : energy η μ d p r u = energy η μ d p r v := by
  have hf : MeasurePreserving Prod.fst (μ.prod μ) μ := measurePreserving_fst
  have hg : MeasurePreserving Prod.snd (μ.prod μ) μ := measurePreserving_snd
  unfold energy
  congr 1
  apply integral_congr_ae
  filter_upwards [hf.quasiMeasurePreserving.ae h,hg.quasiMeasurePreserving.ae h] with x hx hy
  simp only [pair,hx,hy]

#print axioms SampleLimit.normalized
#print axioms energy_respects
end NonLocalLib.Kernel.RadialGraph
