module

public import NonLocalLib.Application.F5LimitBounds
public import NonLocalLib.Application.F5LimitLocalizationTest
public import NonLocalLib.Application.F5LimitAnnulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Passing both curvature bounds to a test on the limiting graph
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Passage
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →ₗᵢ[ℝ] Space n} {u : Space n → ℝ}
variable [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H]
local notation "μH" => (volume : Measure H)
local notation "prodV" => (Measure.prod (volume : Measure H) (volume : Measure ℝ))
variable {A : ℕ → Set (Space n)} {v : ℕ → Space n} {k : ℕ → ℕ}
variable {G : ℕ → Set (Space n)} {P Q Z : ℕ → Space n}
variable [NeZero n] [Nontrivial H]

theorem Family.estimate (h : Family s α A v k e u) (m : Frame e L)
    (hu : ∀ z, u z = u (Blowup.shadow e z)) {p b : H}
    (hb : 0 < B) (ha : Planar.Above (u ∘ L) p b B) :
    ∃ r > (0:ℝ), ∃ K T : ℝ, ∀ t, 0 < t → t < r → ∀ R, 1 ≤ R → t < R →
      -(K*t^(1-s) + T*R^(α-s)) ≤
        Planar.tail s t (u ∘ L) p - Planar.tail s R (u ∘ L) p := by
  obtain ⟨δ,hδ,hδ',sep⟩ := separation (n:=n) h.positive h.below
  obtain ⟨κ,hκ,eq⟩ := m.integral
  obtain ⟨r,hr,test⟩ := m.test hb hu ha
  obtain ⟨Q,hp,hq,hh⟩ := h.contact_points (m.perp p) hb hr test
  refine ⟨r/4,by positivity,κ*nearC n s B,κ*outerC n s α δ (‖L p‖+1),
    fun t ht ht' R hR htR => ?_⟩
  let D := ‖L p‖ + r + R + 2
  have hD : 0 < D := by unfold D; linarith [norm_nonneg (L p)]
  obtain ⟨C,_,G,hg⟩ := h.orient hD
  have hl := h.annulus_limit m hg (hp.mono fun _ hj => hj.1.1)
    hq hh (by unfold D; linarith) ht htR
  have hc := h.bounds sep hδ hδ' hg hq hp hb hr (by unfold D; linarith) ht ht'.le hR
  rw [mul_assoc,mul_assoc κ (outerC _ _ _ _ _),← mul_add,← mul_neg]
  apply transmit (m.axial h.axes) hl
  filter_upwards [hc,hg,(m.axial h.axes).eventually (eventually_gt_nhds zero_lt_one)]
    with j hj hm hw
  rw [eq _ _ _ _ _ _ _ hw (amp_pos _ _) h.positive ht (ht.trans htR) hm.measurable]
  apply le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hj (by norm_num : (0:ℝ) ≤ 2))
      hκ.le) hw.le)
  exact le_of_eq (by ring)

end NonLocalLib.Application.F5.Passage
