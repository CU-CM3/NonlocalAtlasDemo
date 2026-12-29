module
public import NonLocalLib.Application.I6PhysicalPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · positivity eliminates compatible orthogonal modes
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6.Graded.Cylinder
open scoped RealInnerProductSpace
open MeasureTheory Filter Set Topology
open scoped ENNReal NNReal
open NonLocalLib.Kernel.Energy NonLocalLib.Kernel.Extension
variable {H F E : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {B : Base H F} {s Y h K L γ R : ℝ} {M : ℕ}

variable {t r : ℝ}

theorem mode_density (B : Base H F) (S : Scale s Y) (z : Space F H Y) (i : ℕ)
    (ht : 0 < t) :
    heightDensity z s (B.mode i) t * ⟪B.basis i,B.inc (slice s z t)⟫ +
      fluxDensity z s (B.basis i) t * ⟪B.basis i,velocity s z t⟫ =
      B.e i * ⟪B.basis i,B.inc (z t).fst⟫ ^ 2 + ⟪B.basis i,(z t).snd⟫ ^ 2 := by
  rw [heightDensity,fluxDensity,B.weak,slice,map_smul,real_inner_smul_right,
    velocity,real_inner_smul_right]
  conv_rhs => rw [← one_mul (B.e i * _ + _),← cancellation S.order ht]
  ring

theorem mode_vanish [CompleteSpace H] (B : Base H F) (S : Scale s Y) {z : Space F H Y}
    (hz : Compatible B s z) (ho : z ∈ (energy B S)ᗮ) (i : ℕ) :
    ∀ᵐ y ∂measure Y, ⟪B.basis i,B.inc (z y).fst⟫ = 0 ∧ ⟪B.basis i,(z y).snd⟫ = 0 := by
  have ho' (r : ℝ) (hr : r ∈ Icc (0:ℝ) Y) :
      (∫ t in (0:ℝ)..r, heightDensity z s (B.mode i) t * (t-r) +
        fluxDensity z s (B.basis i) t) = 0 := by
    have hm : atom B S r (B.mode i) ∈ energy B S :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨r,hr,i,rfl⟩)
    have h := ((energy B S).mem_orthogonal z).mp ho _ hm
    rwa [pair_ramp B S _ _ hr,B.image] at h
  have h := NonLocalLib.Kernel.Primitive.ramp_annihilator S.height.le
    (heightDensity_int S z (B.mode i)) (fluxDensity_int S z (B.basis i)) ho'
    (pair_velocity_int S z (B.basis i)) (pair_primitive S hz (B.basis i))
  have hi := B.e_pos i
  have he := h (by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [mode_density B S z i ht.1]
    positivity)
  filter_upwards [he,ae_restrict_mem measurableSet_Ioc] with t h0 ht
  rw [mode_density B S z i ht.1] at h0
  have heq := (add_eq_zero_iff_of_nonneg
    (mul_nonneg hi.le (sq_nonneg _)) (sq_nonneg _)).mp h0
  exact ⟨sq_eq_zero_iff.mp ((mul_eq_zero.mp heq.1).resolve_left hi.ne'),
    sq_eq_zero_iff.mp heq.2⟩

#print axioms mode_density
#print axioms mode_vanish

end NonLocalLib.Application.I6.Graded.Cylinder
