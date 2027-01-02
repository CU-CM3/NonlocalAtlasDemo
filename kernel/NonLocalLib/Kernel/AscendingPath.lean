module

public import NonLocalLib.Kernel.BochnerPath
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Translated increments of a Hilbert space primitive
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Ascending

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u v : ℝ → H} {T a b h : ℝ}

/-- The continuous representative and its integrable velocity.
The square integrability normally required of an H¹ path is unnecessary. -/
structure Path (T : ℝ) (u v : ℝ → H) : Prop where
  speed : IntervalIntegrable v volume 0 T
  start : ∀ t ∈ Icc 0 T, u t = u 0 + ∫ s in (0:ℝ)..t, v s

omit [CompleteSpace H] in
theorem Path.integral (hu : Path T u v) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    IntervalIntegrable v volume a b :=
  hu.speed.mono_set (uIcc_subset_uIcc (Icc_subset_uIcc ha) (Icc_subset_uIcc hb))

omit [CompleteSpace H] in
theorem Path.difference (hu : Path T u v) (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    u a - u b = ∫ t in b..a, v t := by
  have h0 : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,ha.1.trans ha.2⟩
  rw [hu.start a ha,hu.start b hb,add_sub_add_left_eq_sub,
    intervalIntegral.integral_interval_sub_left (hu.integral h0 ha) (hu.integral h0 hb)]

omit [CompleteSpace H] in
theorem Path.translate (hu : Path T u v) (ha : a ≤ b) (h0 : 0 ≤ a+h) (hT : b+h ≤ T) :
    AbsolutelyContinuousOnInterval (fun t => u (t+h)) a b := by
  have hi : IntervalIntegrable (fun t => v (t+h)) volume a b := by
    have he := hu.integral (a := a+h) (b := b+h)
      ⟨h0,by linarith⟩ ⟨by linarith,hT⟩
    simpa using he.comp_add_right h
  have hc : AbsolutelyContinuousOnInterval (fun _ : ℝ => u (a+h)) a b :=
    (LipschitzWith.const _).lipschitzOnWith.absolutelyContinuousOnInterval
  apply (hc.add (Primitive.primitive_ac hi left_mem_uIcc)).congr
  intro t ht
  rw [uIcc_of_le ha] at ht
  dsimp only [Pi.add_apply]
  rw [intervalIntegral.integral_comp_add_right,← hu.difference
    (show t+h ∈ Icc 0 T from ⟨by linarith [ht.1],by linarith [ht.2]⟩)
    (show a+h ∈ Icc 0 T from ⟨h0,by linarith⟩)]
  abel

theorem Path.derivative (hu : Path T u v) :
    ∀ᵐ t : ℝ, t ∈ Ioo 0 T → HasDerivAt u (v t) t := by
  filter_upwards [hu.speed.ae_hasDerivAt_integral] with t ht
  intro h
  have hd := (ht (Icc_subset_uIcc (Ioo_subset_Icc_self h)) 0 left_mem_uIcc).const_add (u 0)
  apply hd.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds h] with s hs
  exact hu.start s (Ioo_subset_Icc_self hs)

end NonLocalLib.Kernel.Ascending
