module

public import NonLocalLib.Application.F5ChartHolder
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A single graph, with a Hölder derivative, on the whole half-ball
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.F5.Chart
open MeasureTheory Filter Topology Set Metric
open NonLocalLib.Application.F5Density Blowup Curvature FlatScale Passage
open scoped ENNReal NNReal RealInnerProductSpace Pointwise Classical

variable {n : ℕ} {s α r R a b c d t l ρ δ D M C B : ℝ} {E Ω F : Set (Space n)}
    {e x y z p q w : Space n} {i j : ℕ}
local notation "X" => Space n
local notation "vol" => (volume : Measure (Space n))
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {L : H →ₗᵢ[ℝ] Space n} {u : Space n → ℝ}
variable {y' z' : H} {f : H → ℝ} {A : H → H →L[ℝ] ℝ}

/-- In coordinates perpendicular to e the surface agrees exactly with the
graph inside the ambient ball. The derivative is a Fréchet derivative on
the open base disk and its Hölder bound uses the operator norm. -/
def GraphIn (S : Set X) (e : X) (L : H →ₗᵢ[ℝ] X) (r α : ℝ) :=
  ∃ f : H → ℝ, ∃ A : H → H →L[ℝ] ℝ, ∃ K > (0:ℝ),
    (∀ y, ‖y‖ < r → HasFDerivAt f (A y) y) ∧
    (∀ y, ‖y‖ < r → ∀ z, ‖z‖ < r → ‖A z - A y‖ ≤ K * ‖z-y‖^α) ∧
    (∀ y t, ‖point L e y t‖ < r → (point L e y t ∈ S ↔ t = f y))

theorem empty_graph (hl : Frame e L) (h : ¬∃ p ∈ edge E, ‖p‖ < 1/2) :
    GraphIn (edge E) e L (1/2) α := by
  refine ⟨fun _ => 1,fun _ => 0,1,one_pos,fun y _ => hasFDerivAt_const 1 y,?_,?_⟩
  · intro y hy z hz
    simp
    positivity
  intro y t ht
  refine ⟨fun hp => (h ⟨_,hp,ht⟩).elim,fun he => ?_⟩
  have h₁ := abs_real_inner_le_norm e (point L e y t)
  rw [vertical hl,hl.unit,one_mul] at h₁
  change t = 1 at he
  rw [he] at ht
  rw [he,abs_one] at h₁
  linarith

theorem chart (hl : Frame e L) (ha : 0 < α) (hg : Good E e α C) (hC : 0 < C)
    (hc : CrossesCaps E e 1 d) (hd : d < 1/8) : GraphIn (edge E) e L (1/2) α := by
  obtain ⟨f,hf⟩ := lift_disk hl hc hd
  obtain ⟨A,ha',ht⟩ := from_geometry hl ha hC hg hf
  obtain ⟨K,hK,hb⟩ := ht.holder ha (by positivity) ha'
  refine ⟨f,A,K,hK,fun y hy => ht.derivative ha (by linarith),hb,?_⟩
  intro y t hp
  have hy : ‖y‖ < 9/16 := by
    have hh := shadow_bound hl.unit (point L e y t)
    rw [horizontal hl,L.norm_map] at hh
    linarith
  have ⟨he,hn⟩ := hf y hy
  exact ⟨fun h => fibre_eq hl hg h (by linarith) he hn,fun h => by rw [h]; exact he⟩

theorem graph_measurable [NeZero n] (hs : 0 < s) (hs' : s < 1) (ha : 0 < α)
    (ha' : α < s) :
    ∃ δ > (0:ℝ), ∀ E : Set X, MeasurableSet E → Minimal s (ball 0 1) E →
      ∀ e, slab E e 1 δ → GraphIn (edge E) e (plane e).subtypeₗᵢ (1/2) α := by
  obtain ⟨b,hb,h⟩ := caps_in_ball (n:=n) hs hs'
  obtain ⟨a,ha₀,C,hC,hi⟩ := interior (n:=n) hs hs' ha ha'
  let d := min a (min (b/2) (1/16))
  refine ⟨d,by unfold d; positivity,fun E he hm e hf => ?_⟩
  by_cases hx : ∃ p ∈ edge E, ‖p‖ < 1/2
  · have h₁ : d ≤ b/2 := (min_le_right _ _).trans (min_le_left _ _)
    have h₂ : d ≤ 1/16 := (min_le_right _ _).trans (min_le_right _ _)
    have hg := hi _ he hm e ⟨hf.1,fun x hx hr => (hf.2 _ hx hr).trans (min_le_left _ _)⟩
    exact chart (canonical hf.1) ha hg hC (h E he hm hx _ d (by linarith) hf) (by linarith)
  exact empty_graph (canonical hf.1) hx

#print axioms graph_measurable

end NonLocalLib.Application.F5.Chart
