module
public import NonLocalLib.Application.P19Unbounded
public import NonLocalLib.Application.P19JumpLanding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Recovering all singular components of an L¹ displacement from a finite basis
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit NonLocalLib.Application.BoundedTest
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}
variable {h : BD U w}
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide jumps)
variable {k : ℕ}

variable {g : Screen e → ℝ} {a b c s t M K L : ℝ} {y z : Screen e}


/-- Countably many Lipschitz graphs suffice, even when the displacement is
unbounded. The horizontal averages are approximated up to an affine term
that can depend on the center and scale. -/
theorem BD.section_graphs (h : BD U w) (ho : IsOpen U) (he : ‖e‖ = 1)
    (F : SectionsFor U w e) :
    ∃ (G : ℕ → Screen e → ℝ) (C : ℕ → ℝ≥0), (∀ i, LipschitzWith (C i) (G i)) ∧
      ∀ᵐ y : Screen e ∂volume,
      ∀ t ∈ jumps (chord U e y) (fun s => ⟪w (point e y s),e⟫), ∃ i, G i y = t := by
  obtain ⟨G,C,hG,hg⟩ := level_graphs (readLine e (cutValue U w e))
  refine ⟨G,C,hG,?_⟩
  filter_upwards [h.unbounded_levels ho he F,F.law] with y hy hf t ht
  have heq : ∀ᵐ s ∂volume, s ∈ chord U e y →
      ⟪w (point e y s),e⟫ = readLine e (cutValue U w e) y s :=
    Eventually.of_forall fun s hs => (indicator_of_mem (show point e y s ∈ U from hs) (fun x => ⟪w x,e⟫)).symm
  exact hg _ _ (hy t ht.1) ((hf.1.detect heq ht.1).mpr ht)

theorem full_direction (hd : d = k+1) (he : ‖e‖ = 1)
    (ho : IsOpen U) (hi : IntegrableOn w U) (hs : BasisData U w B)
    (F : SectionsFor U w e) :
    LandsIn U (fun x => ⟪w x,e⟫) e (jumpSet U w) := by
  obtain ⟨G,C,hg,hc⟩ := (bd_of_basis ho hi B hs).section_graphs ho he F
  have hh := ae_all_iff.mpr fun i => graph_landing _ hd he (hg i) ho hi hs
  filter_upwards [hc,hh] with z hz hp
  intro t ht
  obtain ⟨i,rfl⟩ := hz t ht
  exact hp i ht

theorem basis_lifting (hd : d = k+1) (ho : IsOpen U) (hi : IntegrableOn w U)
    (hs : BasisData U w B) : Carries U w B (jumpSet U w) := by
  intro i j hn
  obtain ⟨F⟩ := (hs i j hn).fields hn
  exact full_direction hd (normalized_norm hn) ho hi hs F


-- claim: P19-t6-8@1
/-- The converse for the literal (not renormalized) directions of Theorem 6.8.
No essential bound, rectifiability or prior membership in BD is required. -/
theorem special_of_sections (hd : d = k+1) (ho : IsOpen U) (hi : IntegrableOn w U)
    (hs : BasisData U w B) : SBD k U w :=
  sbd_of_landing hd ho hi hs (basis_lifting hd ho hi hs)

#print axioms BD.section_graphs
#print axioms full_direction
#print axioms basis_lifting
#print axioms special_of_sections

end NonLocalLib.Application.P19.BoundedDeformation
