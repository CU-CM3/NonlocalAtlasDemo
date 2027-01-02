module

public import NonLocalLib.Application.G8DebiasStatement
public import NonLocalLib.Application.G8PowerBarrierResult
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# G8 · from a geometric cover to connected neighbor cuts
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G8.PowerBarrier

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open NonLocalLib.Application.G7Moments NonLocalLib.Application.G7Taylor
open NonLocalLib.Application.G7Radial

variable {d : ℕ} {o x y : Vec d} {r h β α p s : ℝ}

open Voids

variable {ι : Type*} {L : ι → Vec d} {i : ι} {g : ι → ℝ}
    {η : ℝ → ℝ} {γ f u : Vec d → ℝ} {R b B F D K δ : ℝ} {ζ : ℝ≥0∞}
    {n : ℕ} {z : ℕ → Vec d}

variable {Ω : Set (Vec d)} {M a : ℝ} {μ : Measure (Vec d)}

def Covered (Ω : Set (Vec d)) (z : ℕ → Vec d) (n : ℕ) (h : ℝ) :=
  (∀ i : Fin n, z i ∈ Ω) ∧ ∀ x ∈ Ω, ∃ i : Fin n, dist x (z i) < h/2

def Connected {J : Type*} (V : J → Vec d) (h : ℝ) :=
  ∀ A : Set J, A.Nonempty → Aᶜ.Nonempty →
    ∃ i ∈ A, ∃ j ∈ Aᶜ, dist (V j) (V i) < h

theorem bridge {J : Type*} {V : J → Vec d} (ho : IsPreconnected Ω) (hh : 0 < h)
    (hx : ∀ i, V i ∈ Ω) (hc : ∀ x ∈ Ω, ∃ i, dist x (V i) < h/2) : Connected V h := by
  intro A ha hb
  let U := fun A : Set J => ⋃ i ∈ A, ball (V i) (h/2)
  have hu (A : Set J) : IsOpen (U A) := isOpen_biUnion fun _ _ => isOpen_ball
  have hcov : Ω ⊆ U A ∪ U Aᶜ := by
    intro x ho'
    obtain ⟨j,hj⟩ := hc x ho'
    by_cases h : j ∈ A
    · exact .inl (mem_iUnion₂.mpr ⟨j,h,hj⟩)
    · exact .inr (mem_iUnion₂.mpr ⟨j,h,hj⟩)
  have hne (S : Set J) (hs : S.Nonempty) : (Ω ∩ U S).Nonempty := by
    obtain ⟨j,hj⟩ := hs
    exact ⟨V j,hx j,mem_iUnion₂.mpr ⟨j,hj,mem_ball_self (by positivity)⟩⟩
  obtain ⟨x,_,hxu,hxv⟩ := ho (U A) (U Aᶜ) (hu A) (hu Aᶜ) hcov (hne A ha) (hne Aᶜ hb)
  obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp hxu
  obtain ⟨j,hj,hj'⟩ := mem_iUnion₂.mp hxv
  refine ⟨i,hi,j,hj,?_⟩
  linarith only [mem_ball.mp hi',mem_ball.mp hj',dist_triangle (V j) x (V i),dist_comm x (V j)]

theorem Covered.connected (hv : Covered Ω z n h) (ho : IsPreconnected Ω)
    (hh : 0 < h) (hl : ∀ i, L i ∈ Ω) : Connected (node z L n) h := by
  apply bridge (Ω := Ω) ho hh
  · rintro (i|i)
    · exact hv.1 i
    · exact hl i
  · intro x hx
    obtain ⟨j,hj⟩ := hv.2 x hx
    exact ⟨.inl j,hj⟩

end NonLocalLib.Application.G8.PowerBarrier
