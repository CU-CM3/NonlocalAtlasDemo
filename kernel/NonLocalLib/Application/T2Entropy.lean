module

public import NonLocalLib.Kernel.WeakTimeOrder
import Mathlib.Tactic.Linarith

/-!
# T2 · entropy distance, comparison, and spatial translates

The weak time inequality is the output of the doubling and spatial
cutoff argument on p. 6. Here time traces are continuous, with the
observation extended continuously outside the time interval.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.T2.Entropy
open NonLocalLib.Kernel.WeakTimeOrder MeasureTheory Set Filter

abbrev Field := ℝ → ℝ → ℝ

def error (U V : Field) (t : ℝ) := ∫ x, |U t x - V t x|

variable {U V : Field} {t T : ℝ}

structure TimeTest (T : ℝ) (U V : Field) : Prop where
  left : ∀ t ∈ Icc 0 T, Integrable (U t)
  right : ∀ t ∈ Icc 0 T, Integrable (V t)
  trace : Continuous (error U V)
  weakTest : Dissipative T (error U V)

theorem zero_error (hu : Integrable (U t)) (hv : Integrable (V t)) :
    error U V t = 0 ↔ U t =ᵐ[volume] V t := by
  have z := integral_eq_zero_iff_of_nonneg
    (f := fun x => |U t x - V t x|) (fun _ => abs_nonneg _) (hu.sub hv).abs
  unfold error
  rw [z]
  exact ⟨fun h => h.mono (fun _ e => sub_eq_zero.mp (abs_eq_zero.mp e)),
    fun h => h.mono (fun _ e => abs_eq_zero.mpr (sub_eq_zero.mpr e))⟩

-- claim: T2-result-2@2
/-- Time-test step of Theorem 2.3. Nonnegative smooth time tests
give contraction (2.11) and uniqueness of each time slice up to
null sets, including the traces. The passage from the two entropy
inequalities to the spatially integrated inequality is an input. -/
theorem contraction (p : TimeTest T U V) (ht : t ∈ Icc 0 T) :
    error U V t ≤ error U V 0 ∧
    (U 0 =ᵐ[volume] V 0 → U t =ᵐ[volume] V t) := by
  have h₀ : 0 ∈ Icc (0:ℝ) T := ⟨le_rfl, ht.1.trans ht.2⟩
  have h := antitone p.trace p.weakTest h₀ ht ht.1
  refine ⟨h,fun he => (zero_error (p.left t ht) (p.right t ht)).mp ?_⟩
  rw [(zero_error (p.left 0 h₀) (p.right 0 h₀)).mpr he] at h
  exact le_antisymm h (integral_nonneg fun _ => abs_nonneg _)

/-- A signed integral equal to the absolute integral forces
a nonnegative representative almost everywhere. -/
theorem signed (f : ℝ → ℝ) (hf : Integrable f)
    (le : (∫ x, |f x|) ≤ ∫ x, f x) : ∀ᵐ x, 0 ≤ f x := by
  have hp : 0 ≤ fun x => |f x| - f x := fun x => sub_nonneg.mpr (le_abs_self _)
  have h : (∫ x, |f x| - f x) = 0 := by
    rw [integral_sub hf.abs hf]
    exact sub_eq_zero.mpr (le_antisymm le (integral_mono hf hf.abs (fun _ => le_abs_self _)))
  filter_upwards [(integral_eq_zero_iff_of_nonneg hp (hf.abs.sub hf)).mp h] with x hx
  exact abs_eq_self.mp (sub_eq_zero.mp hx)

theorem comparison (p : TimeTest T U V) (ht : t ∈ Icc 0 T)
    (mass : (∫ x, V t x - U t x) = ∫ x, V 0 x - U 0 x)
    (ordered : U 0 ≤ᵐ[volume] V 0) :
    U t ≤ᵐ[volume] V t := by
  have e : error U V 0 = ∫ x, V 0 x - U 0 x := by
    apply integral_congr_ae
    filter_upwards [ordered] with x hx
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hx)]
  have le : (∫ x, |V t x - U t x|) ≤ ∫ x, V t x - U t x := by
    rw [mass,←e]
    simp_rw [abs_sub_comm (V t _) (U t _)]
    exact (contraction p ht).1
  filter_upwards [signed _ ((p.right t ht).sub (p.left t ht)) le] with x hx
  exact sub_nonneg.mp hx

def translate (U : Field) (h : ℝ) : Field := fun t x => U t (x+h)

def variationBound (U : Field) (t C : ℝ) :=
  ∀ h : ℝ, (∫ x, |U t x - U t (x+h)|) ≤ C * |h|

-- claim: T2-result-6@2
/-- Order preservation follows from contraction and conservation.
Using the same entropy comparison with each spatial translate
also propagates the L¹ translation bound for BV data. This step
requires the weak time inequality for the translated pairs and
does not infer the independent time Lipschitz estimate. -/
theorem order_and_translation (p : TimeTest T U V) (ht : t ∈ Icc 0 T)
    (mass : (∫ x, V t x - U t x) = ∫ x, V 0 x - U 0 x)
    (shift : ∀ h, TimeTest T U (translate U h)) (C : ℝ) :
    (U 0 ≤ᵐ[volume] V 0 → U t ≤ᵐ[volume] V t) ∧
    (variationBound U 0 C → variationBound U t C) :=
  ⟨comparison p ht mass, fun hv h => (contraction (shift h) ht).1.trans (hv h)⟩

#print axioms contraction
#print axioms order_and_translation
end NonLocalLib.Application.T2.Entropy
