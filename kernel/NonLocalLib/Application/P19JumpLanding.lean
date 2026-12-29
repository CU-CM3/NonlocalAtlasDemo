module
public import NonLocalLib.Application.P19VectorLift
public import NonLocalLib.Application.P19Landing
public import NonLocalLib.Application.P19HeightGraphs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# P19 · Lifting sectional jumps on Lipschitz graphs without a bound on the displacement
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.P19.BoundedDeformation
open MeasureTheory Filter Topology Set Metric
open scoped ENNReal NNReal RealInnerProductSpace
open NonLocalLib.Kernel.SliceLimit (Body)
variable {d : ℕ} {U : Set (Body d)} {w : Body d → Body d} {p q : Body d}
  {φ ψ : Body d → ℝ}
open NonLocalLib.Kernel.Slicing NonLocalLib.Application.P19.IntegralGeometry
variable {e ξ : Body d} {r : ℝ}
variable {J A : Set (Body d)} {B : Module.Basis (Fin d) ℝ (Body d)}
variable {h : BD U w}
open NonLocalLib.Kernel.SliceLimit (leftSide rightSide jumps)
variable {k : ℕ}

variable {g : Screen e → ℝ} {a b c s t M K L : ℝ} {y z : Screen e}

-- claim: P19-t6-8@1
/-- In the L¹ setting all scalar jumps on any prescribed Lipschitz graph
lift to ambient jumps, up to a null set of base points. No uniform bound
on the displacement or on the traces is used. -/
theorem graph_landing (g : Screen e → ℝ) (hd : d = k+1) (he : ‖e‖ = 1)
    {C : ℝ≥0} (hg : LipschitzWith C g)
    (ho : IsOpen U) (hi : IntegrableOn w U) (hs : BasisData U w B) :
    ∀ᵐ z : Screen e ∂volume, g z ∈ jumps (chord U e z) (fun s => ⟪w (point e z s),e⟫) →
      point e z (g z) ∈ jumpSet U w := by
  have hL : ∀ a b : Body d, |⟪a,e⟫-⟪b,e⟫| ≤ ‖a-b‖ := by
    intro a b
    rw [← inner_sub_left]
    exact (abs_real_inner_le_norm _ _).trans_eq (by rw [he,mul_one])
  have hp := graph_agreement he (level_control he hg) (by positivity)
    (Or.inl rfl) (fun a => ⟪a,e⟫) hL ho hi
  have hm := graph_agreement he (level_control he hg) (by positivity)
    (Or.inr rfl) (fun a => ⟪a,e⟫) hL ho hi
  filter_upwards [graph_values g hd he hg ho hi hs,hp,hm] with z hv hp' hm' ht
  obtain ⟨hx,l,b,hleft,hright,hne⟩ := ht
  obtain ⟨n,p,m,hn,hq,h1,h2⟩ := hv hx
  have hJ : point e z (g z) ∈ levelGraph e g := ⟨z,rfl⟩
  have hv' := hp' _ hJ hx n hn (by simpa using hq) p b h1 (by
    rw [sideAt,ite_eq_left rfl]; exact hright)
  have hu' := hm' _ hJ hx (-n) (by rw [norm_neg,hn])
    (by rw [inner_neg_left]; linarith) m l h2 (by
      rw [sideAt,ite_eq_right (by norm_num : (-1:ℝ) ≠ 1)]; exact hleft)
  exact ⟨hx,n,p,m,hn,fun heq => hne (by rw [hv',hu',heq]),h1,h2⟩

theorem landing_direction (hd : d = k+1) (he : ‖e‖ = 1)
    (ho : IsOpen U) (hi : IntegrableOn w U) (hs : BasisData U w B)
    (hM : 0 ≤ M) (hb : ∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M)
    (F : SectionsFor U w e) :
    LandsIn U (fun x => ⟪w x,e⟫) e (jumpSet U w) := by
  obtain ⟨G,C,hg,hc⟩ := (bd_of_basis ho hi B hs).jump_graphs ho he hM hb F
  have hh := ae_all_iff.mpr fun i => graph_landing _ hd he (hg i) ho hi hs
  filter_upwards [hc,hh] with z hz hp
  intro t ht
  obtain ⟨i,rfl⟩ := hz t ht
  exact hp i ht

theorem bounded_lifting (hd : d = k+1) (ho : IsOpen U) (hi : IntegrableOn w U)
    (hs : BasisData U w B) (hM : 0 ≤ M)
    (hb : ∀ᵐ x ∂volume.restrict U, ‖w x‖ ≤ M) : Carries U w B (jumpSet U w) := by
  intro i j hn
  obtain ⟨F⟩ := (hs i j hn).fields hn
  exact landing_direction hd (normalized_norm hn) ho hi hs hM hb F

#print axioms graph_landing
#print axioms landing_direction
#print axioms bounded_lifting

end NonLocalLib.Application.P19.BoundedDeformation
