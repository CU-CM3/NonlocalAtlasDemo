module

public import NonLocalLib.Kernel.RegionNeumann
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The H¹ dual norm of a volume load

The supremum runs over the actual unit ball of the weak derivative
graph. Both components use the unnormalized spatial volume. In
particular an integration-by-parts representation through the gradient
can give a much smaller norm than the L² norm.
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Kernel.RegionField

open MeasureTheory Filter Topology Metric Set
open scoped ENNReal NNReal RealInnerProductSpace Classical

open Function

open NonLocalLib.Kernel ConservedPhase RadialMass

variable {d : ℕ}

variable (D : Region d)

def unit : Set (Field D) :=
  {u | ∃ p, (grad D).test u p ∧ ‖u‖^2 + ‖p‖^2 ≤ 1}

def values (f : Field D) := (fun u => |⟪f,u⟫|) '' unit D
def dual (f : Field D) := sSup (values D f)

theorem zero_unit : (0 : Field D) ∈ unit D := by
  have he := grad_const D 0
  rw [const_smul,zero_smul] at he
  exact ⟨0,he,by simp⟩

theorem zero_value (f : Field D) : (0 : ℝ) ∈ values D f :=
  ⟨0,zero_unit D,by simp⟩

theorem unit_parts {u : Field D} {p : Vector D} (h : ‖u‖^2 + ‖p‖^2 ≤ 1) :
    ‖u‖ ≤ 1 ∧ ‖p‖ ≤ 1 := by
  constructor <;> nlinarith [sq_nonneg ‖p‖,sq_nonneg ‖u‖]

theorem estimate (f : Field D) {u : Field D} (hu : u ∈ unit D) : |⟪f,u⟫| ≤ ‖f‖ := by
  obtain ⟨_,_,h⟩ := hu
  exact (abs_real_inner_le_norm f u).trans
    (mul_le_of_le_one_right (norm_nonneg _) (unit_parts D h).1)

theorem upper_set (f : Field D) : BddAbove (values D f) := by
  refine ⟨‖f‖,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact estimate D f hu

theorem lower (f : Field D) {u : Field D} (hu : u ∈ unit D) : |⟪f,u⟫| ≤ dual D f :=
  le_csSup (upper_set D f) ⟨u,hu,rfl⟩

theorem upper (f : Field D) {a : ℝ} (h : ∀ u p, (grad D).test u p →
    ‖u‖^2 + ‖p‖^2 ≤ 1 → |⟪f,u⟫| ≤ a) : dual D f ≤ a := by
  apply csSup_le ⟨0,zero_value D f⟩
  rintro _ ⟨u,⟨p,hp,hn⟩,rfl⟩
  exact h _ _ hp hn

theorem dual_nonneg (f : Field D) : 0 ≤ dual D f :=
  le_csSup (upper_set D f) (zero_value D f)

theorem dual_le (f : Field D) : dual D f ≤ ‖f‖ :=
  upper D f fun _ p hp hn => estimate D f ⟨p,hp,hn⟩

theorem dual_diff (f g : Field D) : dual D f ≤ ‖f-g‖ + dual D g := by
  apply upper
  intro u p hp hn
  have hu : u ∈ unit D := ⟨p,hp,hn⟩
  have he : ⟪f,u⟫ = ⟪f-g,u⟫ + ⟪g,u⟫ := by rw [inner_sub_left,sub_add_cancel]
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add (estimate D _ hu) (lower D g hu))

theorem dual_cont : Continuous (dual D) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_one,one_mul,abs_le]
  have hh := dual_diff D g f
  rw [norm_sub_rev] at hh
  constructor <;> linarith [dual_diff D f g]

end NonLocalLib.Kernel.RegionField
