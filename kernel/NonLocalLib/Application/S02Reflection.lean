module

public import NonLocalLib.Application.S02PowerKernel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# S02, Proposition 7 · reflecting a pair of translated integration windows

Reflection around the midpoint of two evaluation points compares the two
samples by monotonicity only between those points. In the rest of the
window the two samples straddle the zero interface.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.S02.Interface
open MeasureTheory Set Real Filter Topology NonLocalLib.Kernel.Smoothing

variable {α δ a B : ℝ} {u : ℝ → ℝ}

structure Crossing (u : ℝ → ℝ) (a δ : ℝ) : Prop where
  left : ∀ x ∈ Ioo (a - 2*δ) a, u x < 0
  right : ∀ x ∈ Ioo a (a + 2*δ), 0 < u x
  localInc : MonotoneOn u (Ioo (a-δ) (a+δ))

def sample (k u : ℝ → ℝ) (x y : ℝ) := k (y-x) * u y

theorem reflect_pair (ha : 0 ≤ α) (ha' : α < 1) (hd : 0 < δ)
    (h : Crossing u a δ) {m r t : ℝ}
    (hl : m - r ≤ a) (hr : a ≤ m + r) (hδ : 2*r < δ)
    (ht : 0 ≤ t) (hne : t ≠ r) :
    sample (density α δ) u (m-r) (m+t) + sample (density α δ) u (m-r) (m-t) ≤
    sample (density α δ) u (m+r) (m+t) + sample (density α δ) u (m+r) (m-t) := by
  have h0 : 0 ≤ r := by linarith
  have even (s : ℝ) : density α δ (-s) = density α δ s := by simp [density]
  unfold sample
  rw [show m+t-(m-r) = t+r by ring, show m-t-(m-r) = -(t-r) by ring,
      show m+t-(m+r) = t-r by ring, show m-t-(m+r) = -(t+r) by ring, even, even]
  by_cases far : δ + r < t
  · have h1 : δ < |t-r| := lt_of_lt_of_le (by linarith) (le_abs_self _)
    have h2 : δ < |t+r| := lt_of_lt_of_le (by linarith) (le_abs_self _)
    simp [density, not_le.mpr h1, not_le.mpr h2]
  have le : |t-r| ≤ |t+r| := by
    rw [abs_of_nonneg (add_nonneg ht h0)]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have key := decreasing ha ha' hd (sub_ne_zero.mpr hne) le
  have order : u (m-t) ≤ u (m+t) := by
    rcases le_or_gt t r with sm | sm
    · apply h.localInc <;> first | constructor <;> linarith | linarith
    · exact (h.left _ ⟨by linarith,by linarith⟩).le.trans
        (h.right _ ⟨by linarith,by linarith⟩).le
  linarith only [mul_nonneg (sub_nonneg.mpr key) (sub_nonneg.mpr order)]

theorem average_sign (ha : 0 ≤ α) (ha' : α < 1) (hd : 0 < δ) (h : Crossing u a δ)
    (hu : AEStronglyMeasurable u volume) (hb : ∀ᵐ x ∂volume, |u x| ≤ B) {x y : ℝ}
    (hx : x ≤ a) (hy : a ≤ y) (hw : y-x < δ) :
    average (density α δ) u x ≤ average (density α δ) u y := by
  let k := density α δ
  let m := (x+y)/2
  let r := (y-x)/2
  let f := sample k u
  have hi (z : ℝ) : Integrable (f z) :=
    ((density_integrable ha' hd).comp_sub_right z).mul_bdd hu
      (c := B) (by simpa only [Real.norm_eq_abs] using hb)
  have replace (z : ℝ) :
      (∫ t, f z (m+t) + f z (m-t)) = 2 * average k u z := by
    rw [integral_add ((hi z).comp_add_left m) ((hi z).comp_sub_left m),
      integral_add_left_eq_self, integral_sub_left_eq_self, ← two_mul]
    rw [← integral_add_left_eq_self (f z) z]
    simp [f, sample, NonLocalLib.Kernel.Smoothing.average]
  have pair (t : ℝ) (ht : 0 ≤ t) (hne : t ≠ r) :
      f x (m+t) + f x (m-t) ≤ f y (m+t) + f y (m-t) := by
    have hm : m-r=x := by unfold m r; ring
    have hp : m+r=y := by unfold m r; ring
    have a' := reflect_pair ha ha' hd h (m := m) (r := r) (t := t)
      (by rw [hm]; exact hx) (by rw [hp]; exact hy) (by unfold r; linarith) ht hne
    rw [hm, hp] at a'
    exact a'
  apply le_of_mul_le_mul_left (a := (2:ℝ)) _ (by norm_num)
  change 2 * average k u x ≤ 2 * average k u y
  rw [← replace, ← replace]
  apply integral_mono_ae (((hi x).comp_add_left m).add ((hi x).comp_sub_left m))
    (((hi y).comp_add_left m).add ((hi y).comp_sub_left m))
  filter_upwards [away r, away (-r)] with t h1 h2
  rcases le_total 0 t with pos | neg
  · exact pair t pos h1
  · have p := pair (-t) (neg_nonneg.mpr neg) (by intro eq; apply h2; linarith)
    change f x (m+t) + f x (m-t) ≤ f y (m+t) + f y (m-t)
    rw [sub_neg_eq_add, ← sub_eq_add_neg, add_comm, add_comm (f y (m-t))] at p
    exact p

end NonLocalLib.Application.S02.Interface
