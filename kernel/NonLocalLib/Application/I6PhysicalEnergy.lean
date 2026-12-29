module
public import NonLocalLib.Application.I6PhysicalModes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# I6 · the weighted energy completion is the graph of the physical section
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

variable [CompleteSpace H] [CompleteSpace F]

omit [CompleteSpace F] in
theorem compatible_orthogonal (B : Base H F) (S : Scale s Y) (hinj : Function.Injective B.inc)
    {z : Space F H Y} (hz : Compatible B s z) (ho : z ∈ (energy B S)ᗮ) : z = 0 := by
  have hh (x : H) (hx : ∀ i : ℕ, ⟪B.basis i,x⟫ = 0) : x = 0 := by
    apply B.basis.repr.injective
    rw [map_zero]
    apply lp.ext
    funext i
    rw [B.basis.repr_apply_apply,FunLike.coe_zero]
    exact hx i
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (mode_vanish B S hz ho),
    Lp.coeFn_zero (Pair F H) 2 (measure Y)] with y hy h0
  rw [h0]
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change (z y).fst = (0:F)
    apply hinj
    rw [map_zero]
    exact hh _ (fun i => (hy i).1)
  · exact hh (z y).snd (fun i => (hy i).2)

theorem energy_iff (B : Base H F) (S : Scale s Y) (hinj : Function.Injective B.inc)
    (z : Space F H Y) : z ∈ energy B S ↔ Compatible B s z := by
  refine ⟨energy_compatible B S,fun hz => ?_⟩
  have hm := (energy B S).starProjection_apply_mem z
  have he := compatible_orthogonal B S hinj (hz.sub (energy_compatible B S hm) S)
    (Submodule.sub_starProjection_mem_orthogonal z)
  exact (sub_eq_zero.mp he).symm ▸ hm

theorem graph_eq_energy (B : Base H F) (S : Scale s Y) (hinj : Function.Injective B.inc) :
    graph B S = energy B S := by
  ext z
  exact (energy_iff B S hinj z).symm

#print axioms compatible_orthogonal
#print axioms energy_iff
#print axioms graph_eq_energy

end NonLocalLib.Application.I6.Graded.Cylinder
