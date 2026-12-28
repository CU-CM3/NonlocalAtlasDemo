module

public import NonLocalLib.Application.I6FifthTransition
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Restricting an interior cutoff by zero extension
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Fifth
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open H7Continue Reference
variable {d N : ℕ} {h C A ρ : ℝ}
    {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    {T : Board d h C N ι σ}

def flatAt (f : Field d) (T : Board d h C N ι σ) :=
  ∀ x ∈ frontier (body T), ∀ᶠ y in 𝓝 x, f.u y = 0 ∧ f.grad y = 0 ∧ f.Hess y = 0

theorem near_zero (f : Field d) (hf : flatAt f T) {x : Plane d}
    (hx : x ∉ interior (body T)) :
    ∀ᶠ y in 𝓝 x, (body T).indicator f.u y = 0 ∧ (body T).indicator f.grad y = 0 ∧
      (body T).indicator f.Hess y = 0 := by
  by_cases he : x ∈ body T
  · filter_upwards [hf x ⟨subset_closure he,hx⟩] with y hy
    by_cases hy' : y ∈ body T
    · simpa only [indicator_of_mem hy'] using hy
    simp only [indicator_of_notMem hy',and_self]
  filter_upwards [(compact_body T).isClosed.isOpen_compl.mem_nhds he] with y hy
  simp only [indicator_of_notMem (show y ∉ body T from hy),and_self]

theorem near_inside {Z : Type} [Zero Z] (f : Plane d → Z) {x : Plane d}
    (hx : x ∈ interior (body T)) : (body T).indicator f =ᶠ[𝓝 x] f :=
  by filter_upwards [mem_interior_iff_mem_nhds.mp hx] with _ hy; exact indicator_of_mem hy f

def extend (f : Field d) (hf : flatAt f T) : Field d where
  u := (body T).indicator f.u
  grad := (body T).indicator f.grad
  Hess := (body T).indicator f.Hess
  first x := by
    by_cases hx : x ∈ interior (body T)
    · rw [indicator_of_mem (interior_subset hx)]
      exact (f.first x).congr_of_eventuallyEq (near_inside _ hx)
    have hz := near_zero f hf hx
    rw [hz.self_of_nhds.2.1,map_zero]
    exact (hasFDerivAt_const (0:ℝ) x).congr_of_eventuallyEq (hz.mono fun _ h => h.1)
  second x := by
    by_cases hx : x ∈ interior (body T)
    · rw [indicator_of_mem (interior_subset hx)]
      exact (f.second x).congr_of_eventuallyEq (near_inside _ hx)
    have hz := near_zero f hf hx
    rw [hz.self_of_nhds.2.2]
    exact (hasFDerivAt_const (0:Plane d) x).congr_of_eventuallyEq (hz.mono fun _ h => h.2.1)
  smooth := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x ∈ interior (body T)
    · exact f.smooth.continuousAt.congr (near_inside _ hx).symm
    exact continuousAt_const.congr (near_zero f hf hx |>.mono fun _ h => h.2.2.symm)

theorem extend_support (f : Field d) (hf : flatAt f T) :
    tsupport (extend f hf).u ⊆ interior (body T) := by
  intro x hx
  by_contra he
  obtain ⟨y,hy,hs⟩ := mem_closure_iff_nhds.mp hx _ (near_zero f hf he)
  exact hs hy.1

theorem cutoff_flat {f : Field d} (hf : ∀ x ∈ frontier (body T), f.u x = 0) (r : ℝ) :
    flatAt (cutoff r f) T := by
  intro x hx
  have hp : rampArg r f x < 0 := by simp [rampArg,hf x hx]
  filter_upwards [(ramp_cont r f).continuousAt.eventually (gt_mem_nhds hp)] with y hy
  obtain ⟨h₁,h₂,h₃⟩ := cutoff_zero hy
  simp [cutoff,h₁,h₂,h₃]
  apply ContinuousLinearMap.ext
  intro z
  change (0:ℝ) • ((r • f.Hess y) z) = 0
  rw [zero_smul]

#print axioms extend_support
#print axioms cutoff_flat

end NonLocalLib.Application.I6.Graded.Fifth
