module

public import NonLocalLib.Application.P18SectionsEvents
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Borel measurability of the length of a moving SBV jump set
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P18.Sections
open MeasureTheory Filter Topology Set Metric
open Real
open scoped ENNReal NNReal Classical BigOperators

open scoped RealInnerProductSpace
variable {D : Set Plane} {T t r : ℝ} {x : Plane}

variable {u : ℝ → State} {f : State} {d v z w : Plane} {a b : ℝ}

/-- The two trace properties on p. 27, equations (2.2)–(2.3). A change
of the exceptional set on a set of zero length is immaterial. -/
def Crack (D : Set Plane) (f : State) (S : Set Plane) : Prop :=
  ∀ᵐ x ∂μH[1], (x ∈ S → x ∈ D ∧ jump f x) ∧
    (x ∈ D → x ∉ S → regular f x)

theorem detects_jump (hx : x ∈ D) (hj : jump (u t) x) : (t,x) ∈ detects u D := by
  obtain ⟨i,a,ha,h⟩ := hj.visible
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt (abs_pos.mpr ha)
  refine detected_iff.mpr ⟨hx,i,k,?_⟩
  filter_upwards [((h.comp shrinking).abs).eventually (lt_mem_nhds hk)]
    with n hn using le_of_lt hn

theorem excludes_regular (h : regular (u t) x) : (t,x) ∉ detects u D := by
  intro hx
  obtain ⟨_,i,k,he⟩ := detected_iff.mp hx
  have ht := ((h.delta_zero (axes.orthonormal.1 i)).comp shrinking).abs
  rw [abs_zero] at ht
  obtain ⟨n,h₁,h₂⟩ := (he.and (ht.eventually (gt_mem_nhds (radius_pos k)))).exists
  exact (lt_irrefl _ (lt_of_le_of_lt h₁ h₂))

theorem Crack.length {S : Set Plane} (h : Crack D (u t) S) :
    μH[1] S = μH[1] (fiber (detects u D) t) := by
  apply measure_congr
  filter_upwards [h] with x hx
  constructor
  · intro he
    exact detects_jump (hx.1 he).1 (hx.1 he).2
  intro he
  by_contra hn
  exact excludes_regular (hx.2 (detected_iff.mp he).1 hn) he

theorem measurable_length (hu : ContinuousOn u (Icc 0 T)) (ht : 0 ≤ T) (hd : IsOpen D)
    {S : ℝ → Set Plane} (hs : ∀ t ∈ Icc 0 T, Crack D (u t) (S t)) :
    Measurable ((Icc 0 T).indicator (fun t => μH[1] (S t))) := by
  have he : (Icc 0 T).indicator (fun t => μH[1] (S t)) = (Icc 0 T).indicator
      (fun t => μH[1] (fiber (detects (freeze u T) D) t)) := by
    apply indicator_congr
    intro t hx
    exact Crack.length (u := freeze u T) (t := t) (by rw [freeze_eq u hx]; exact hs t hx)
  rw [he]
  exact (sigma_length (detected_sigma (frozen hu ht) hd)).indicator measurableSet_Icc

#print axioms measurable_length

end NonLocalLib.Application.P18.Sections
