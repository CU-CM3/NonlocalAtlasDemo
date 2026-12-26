module

public import NonLocalLib.Application.E6ContinueDistribution
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E6 · The compact C¹ spacetime formulation with almost-everywhere energy

Only the original zero-boundary-term identity is required here.
In particular no pressure energy at a prescribed endpoint, time
integration by parts with nonvanishing boundary values, or equation
with nonsmooth tests is assumed.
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

/-- A compact test supported in the slab, written as a function on
all times and vanishing at and beyond its two boundary slices. -/
def CompactIdentity (μ : Measure E) (κ : Measure (E × E)) (a b : ℝ)
    (U : ℝ≥0 → Lp ℝ 1 μ) (G : ℝ → Energy κ) :=
  ∀ φ : ℝ × E → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    (∀ t, t ∉ Ioo a b → ∀ x, φ (t,x) = 0) →
    ∃ W : ℝ → Energy κ, (∀ t, Lift κ (slice φ t) (W t)) ∧
      (∫ t in Ioc a b, lin μ (dt φ t) (U t.toNNReal)) =
      (∫ t in Ioc a b, ⟪G t,W t⟫)

/-- The hypotheses of Definition 3.1 in the symmetric jump form.
The pressure gradient is required only at almost every positive time. -/
structure Form (μ : Measure E) (κ : Measure (E × E)) (m : ℝ)
    (f : Lp ℝ 1 μ) (U : ℝ≥0 → Lp ℝ 1 μ) : Prop where
  initial : U 0 = f
  time : Continuous U
  energy : ∃ G : ℝ → Energy κ,
    (∀ᵐ t : ℝ, 0 < t → Power κ m (U t.toNNReal) (G t)) ∧
    ∀ a b : ℝ, 0 < a → a ≤ b → MemLp G 2 (volume.restrict (Ioc a b)) ∧
      CompactIdentity μ κ a b U G

def tensor (η : ℝ → ℝ) (ψ : E → ℝ) (z : ℝ × E) := η z.1*ψ z.2

omit [MeasurableSpace E] [BorelSpace E] in
theorem tensor_test (ht : TimeTest a b η) (hd : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) :
    ContDiff ℝ 1 (tensor η ψ) ∧ HasCompactSupport (tensor η ψ) ∧
    (∀ t, t ∉ Ioo a b → ∀ x, tensor η ψ (t,x) = 0) := by
  have hz (t : ℝ) (h : t ∉ Ioo a b) (x : E) : tensor η ψ (t,x) = 0 := by
    rw [tensor,ht.2 t h,zero_mul]
  refine ⟨(ht.1.comp contDiff_fst).mul ((hd.of_le (by norm_num)).comp contDiff_snd),?_,hz⟩
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_Icc.prod hk)
  intro z hz'
  exact ⟨Ioo_subset_Icc_self (Classical.byContradiction fun hn => hz' (hz z.1 hn z.2)),
    subset_tsupport ψ (show ψ z.2 ≠ 0 from fun h => hz' (by rw [tensor,h,mul_zero]))⟩

omit [MeasurableSpace E] [BorelSpace E] in
theorem tensor_dt (ht : TimeTest a b η) (hd : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (t : ℝ) (x : E) :
    dt (tensor η ψ) t x = deriv η t * ψ x := by
  have h := (tensor_test ht hd hk).1
  have hi : HasDerivAt (fun s : ℝ => (s,x)) (1,0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t x)
  have hh := ((h.differentiable (by norm_num)) (t,x)).hasFDerivAt.comp_hasDerivAt t hi
  change HasDerivAt (fun s => η s*ψ x) (dt (tensor η ψ) t x) t at hh
  exact hh.unique (((ht.1.differentiable (by norm_num)) t).hasDerivAt.mul_const (ψ x))

omit [BorelSpace E] [NormedSpace ℝ E] [NormedAddCommGroup E] in
theorem tensor_lift (hP : Lift κ ψ P) {W : Energy κ} (t : ℝ)
    (hW : Lift κ (slice (tensor η ψ) t) W) :
    W = η t • P := by
  apply Lp.ext
  filter_upwards [hW.rep,Lp.coeFn_smul (η t) P,hP.rep] with z hz he hp
  rw [hz,he,Pi.smul_apply,hp,smul_eq_mul,inc,inc,mul_sub]
  rfl

omit [BorelSpace E] in
theorem separated (h : CompactIdentity μ κ a b U G)
    (hd : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ) (hP : Lift κ ψ P)
    (ht : TimeTest a b η) :
    (∫ t in Ioc a b, lin μ ψ (U t.toNNReal) * deriv η t) =
      ∫ t in Ioc a b, ⟪P,G t⟫ * η t := by
  obtain ⟨hc,hs,hz⟩ := tensor_test ht hd hk
  obtain ⟨W,hW,he⟩ := h _ hc hs hz
  refine Eq.trans ?_ (he.trans ?_)
  · apply integral_congr_ae
    refine Eventually.of_forall fun t => ?_
    simp only
    rw [lin,lin,← integral_mul_const]
    apply integral_congr_ae
    refine Eventually.of_forall fun x => ?_
    simp only
    rw [tensor_dt ht hd hk]
    ring
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  simp only
  rw [tensor_lift hP t (hW t),real_inner_smul_right,real_inner_comm,mul_comm]

#print axioms separated

end Distribution

end NonLocalLib.Application.E6Continue
