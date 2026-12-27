module

public import NonLocalLib.Application.F5LimitIntegrand
public import NonLocalLib.Application.F5LimitBox
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The annular curvature converges to the truncated planar operator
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

omit [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] in
theorem graph_grows (h : Growth α u) (L : H →ₗᵢ[ℝ] X) : Planar.Grows α (u ∘ L) := by
  obtain ⟨K,hK,b⟩ := h
  exact ⟨K,hK,fun y => by simpa only [Planar.gauge,Function.comp_apply,L.norm_map] using b (L y)⟩

variable [Nontrivial H]

theorem Family.annulus_limit (h : Family s α A v k e u) (m : Frame e L) {p : H}
    (hg : ∀ᶠ j in atTop, Oriented (A j) (G j) (v j) s D (C*amplitude α (k j)) (k j))
    (he : ∀ᶠ j in atTop, Q j ∈ edge (A j))
    (hq : Tendsto Q atTop (𝓝 (L p))) (hh : Tendsto (fun j => height (v j) α (k j) (Q j))
      atTop (𝓝 (u (L p))))
    (hd : ‖L p‖+R+1 < D) (ht : 0 < t) (hr : t < R) :
    Tendsto (fun j => slice L e (v j) (amplitude α (k j)) s t R (G j) (Q j))
      atTop (𝓝 (2*(Planar.tail s t (u ∘ L) p - Planar.tail s R (u ∘ L) p))) := by
  have eq : 2*(Planar.tail s t (u ∘ L) p - Planar.tail s R (u ∘ L) p) =
      ∫ y, ∫ l, layer s t R (u ∘ L) p y l := by
    have hi := fun {b : ℝ} (h' : 0 < b) =>
      Planar.int_second h.positive h.below h.exp_pos.le h.exp_lt
        (h.cont.comp L.continuous) (graph_grows h.growth L) h' p
    simp_rw [layer_integral]
    unfold Planar.tail
    rw [integral_const_mul,integral_sub (hi ht) (hi (ht.trans hr))]
  rw [eq]
  unfold slice
  apply box_limit (C:=2*t^Curvature.power n s) (R:=R) (B:=2*C) _ _
    (h.line m hg hq hh hd ht hr)
  · filter_upwards [hg] with j hj
    exact pair_measurable hj.measurable _ _ _ _ _ _ _
  have hv := (m.axial h.axes).eventually (eventually_gt_nhds zero_lt_one)
  have hs := (hq.norm.add_const R).eventually
    (eventually_lt_nhds (by linarith : ‖L p‖+R < D))
  filter_upwards [hg,hv,he,hs] with j hj h₁ h₂ h₃
  exact hj.box m h₁ (amp_pos _ _) h₂ h₃ h.positive ht hr

#print axioms Family.annulus_limit

end NonLocalLib.Application.F5.Passage
