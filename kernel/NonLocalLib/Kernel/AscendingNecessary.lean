module

public import NonLocalLib.Kernel.BochnerPath
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import NonLocalLib.Kernel.AscendingSpeed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# A necessary initial energy inequality for backward diffusion
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.Ascending

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {u v : ℝ → H} {T a b h : ℝ}

/-- The sign is that of a subgradient of E/2. -/
def Supports (D : Set H) (E : H → ℝ) (x p : H) :=
  x ∈ D ∧ ∀ y ∈ D, E x ≤ E y + 2*⟪x-y,p⟫

def Lower (D : Set H) (E : H → ℝ) :=
  ∀ x ∈ D, ∀ u : ℕ → H, Tendsto u atTop (𝓝 x) →
    ∀ b : ℕ → ℝ, ∀ B : ℝ, Tendsto b atTop (𝓝 B) →
    (∀ n, u n ∈ D ∧ E (u n) ≤ b n) → E x ≤ B

variable {D : Set H} {E : H → ℝ}

omit [CompleteSpace H] in
theorem Supports.pair {x y p q : H} (hx : Supports D E x p) (hy : Supports D E y q) :
    0 ≤ ⟪x-y,p-q⟫ := by
  have h1 := hx.2 _ hy.1
  have h2 := hy.2 _ hx.1
  rw [inner_sub_right,inner_sub_left,inner_sub_left]
  rw [inner_sub_left] at h1 h2
  linarith only [h1,h2]

theorem necessary (ht : 0 < T) (hu : Path T u v) (hx : u 0 ∈ D) (hl : Lower D E)
    (hs : ∀ᵐ t : ℝ, t ∈ Ioo 0 T → Supports D E (u t) (v t)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ y ∈ D, E (u 0) ≤ E y+K*‖u 0-y‖ := by
  let S := {t | Supports D E (u t) (v t)}
  have ho : Ordered S u v := fun _ h1 _ h2 => Supports.pair h1 h2
  obtain ⟨M,hM,τ,hτ,hg⟩ := speed ht hu hs ho
  refine ⟨2*M,by positivity,?_⟩
  intro y hy
  apply hl _ hx _ hτ (fun i => E y+(2*M)*‖u (τ i)-y‖) _
    (tendsto_const_nhds.add (tendsto_const_nhds.mul (hτ.sub_const y).norm))
  intro i
  have hi : Supports D E (u (τ i)) (v (τ i)) := (hg i).1
  refine ⟨hi.1,(hi.2 _ hy).trans ?_⟩
  have hb := (real_inner_le_norm (u (τ i)-y) (v (τ i))).trans
    (mul_le_mul_of_nonneg_left (hg i).2 (norm_nonneg _))
  linarith only [hb]

#print axioms necessary

end NonLocalLib.Kernel.Ascending
