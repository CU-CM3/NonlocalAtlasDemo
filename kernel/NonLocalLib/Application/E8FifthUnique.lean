module

public import NonLocalLib.Application.E8FifthUniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# E8 · Uniqueness without comparing singular initial values

Bonforte, Sire and Vázquez, journal version (2015), pp. 4–19.
Take the maximum D of two profiles. Positivity of the Green kernel
gives (m−1)D^m ≤ G[D]. Test with the second profile and use
symmetry. A strictly positive integral gap wherever D exceeds the
second profile would contradict (31).
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.E8Fifth
open MeasureTheory Filter Topology Set Metric Module Real
open scoped NNReal ENNReal RealInnerProductSpace

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {G : X → X → ℝ} {u : ℝ → X → ℝ} {f g S T : X → ℝ}
    {m a b c h t τ K M B A δ ε p q r x y z : ℝ}

structure PositiveProfile (μ : Measure X) (G : X → X → ℝ) (m : ℝ)
    (S : X → ℝ) : Prop where
  bound : ∃ M, Box S M
  pos : ∀ x, 0 < S x
  identity : Steady μ G m S

theorem strict_gap (hm : 1 < m) (hx : 0 < x) (hy : x < y) :
    y*((m-1)*x^m) < x*((m-1)*y^m) := by
  have hy' := hx.trans hy
  have hp := sub_pos.mpr hm
  have h := mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx.le hy hp)
    (by positivity : 0 < (m-1)*x*y)
  have he (x : ℝ) (hx : 0 < x) : x^m = x^(m-1)*x := by
    rw [Real.rpow_sub_one hx.ne',div_mul_cancel₀ _ hx.ne']
  rw [he x hx,he y hy']
  linarith only [h]

theorem Green.test_int (h : Green μ G K) (hf : Box f M) (hg : Box g B) :
    Integrable (fun x => f x * potential μ G g x) μ :=
  (h.joint (hg.integrable μ) hg.meas (fun x => (hg.val x).1)).integral_prod_left.bdd_mul
    hf.meas.aestronglyMeasurable (Eventually.of_forall hf.norm)

theorem PositiveProfile.le (h : PositiveProfile μ G m S)
    (h' : PositiveProfile μ G m T) (hm : 1 < m) (hk : Green μ G K) : S ≤ T := by
  obtain ⟨M,hS⟩ := h.bound
  obtain ⟨B,hT⟩ := h'.bound
  let d := fun x => max (S x) (T x)
  have hd : Box d (max M B) := ⟨hS.meas.max hT.meas,
    fun x => ⟨(h.pos x).le.trans (le_max_left _ _),max_le_max (hS.val x).2 (hT.val x).2⟩⟩
  have hup (x : X) : (m-1)*d x^m ≤ potential μ G d x := by
    rcases le_total (S x) (T x) with hx|hx
    · rw [show d x = T x from max_eq_right hx,← h'.identity]
      exact hk.up hT hd (fun _ => le_max_right _ _) x
    rw [show d x = S x from max_eq_left hx,← h.identity]
    exact hk.up hS hd (fun _ => le_max_left _ _) x
  let Z := fun x => T x * potential μ G d x - d x * potential μ G T x
  have hZ (x : X) (hx : T x < d x) : 0 < Z x := by
    apply sub_pos.mpr
    rw [h'.identity]
    exact (strict_gap hm (h'.pos x) hx).trans_le
      (mul_le_mul_of_nonneg_left (hup x) (h'.pos x).le)
  have hn : 0 ≤ Z := by
    intro x
    rcases (show T x ≤ d x from le_max_right _ _).eq_or_lt with hx|hx
    · change 0 ≤ T x * potential μ G d x - d x * potential μ G T x
      rw [← hx]
      exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
        (hk.up hT hd (fun _ => le_max_right _ _) x) (h'.pos x).le)
    exact (hZ x hx).le
  have hi := hk.test_int hT hd
  have hj := hk.test_int hd hT
  have hz : (∫ x, Z x ∂μ) = 0 := by
    unfold Z
    rw [integral_sub hi hj,hk.symmetric hT hd,sub_self]
  have ha : S ≤ᵐ[μ] T := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg hn (hi.sub hj)).mp hz] with x hx
    by_contra! hs
    exact (hZ x (hs.trans_le (le_max_left _ _))).ne' hx
  intro x
  have he : potential μ G S x ≤ potential μ G T x := by
    refine integral_mono_ae (hk.pair hS x) (hk.pair hT x) ?_
    filter_upwards [ha] with y hy
    exact mul_le_mul_of_nonneg_left hy (hk.nonneg x y)
  rw [h.identity,h'.identity] at he
  exact (Real.rpow_le_rpow_iff (h.pos _).le (h'.pos _).le (zero_lt_one.trans hm)).mp
    (le_of_mul_le_mul_left he (sub_pos.mpr hm))

theorem PositiveProfile.unique (h : PositiveProfile μ G m S)
    (h' : PositiveProfile μ G m T) (hm : 1 < m) (hk : Green μ G K) :
    S = T := le_antisymm (h.le h' hm hk) (h'.le h hm hk)

#print axioms PositiveProfile.unique

end NonLocalLib.Application.E8Fifth
