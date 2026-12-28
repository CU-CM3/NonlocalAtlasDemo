module

public import NonLocalLib.Application.I6FifthJet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Smooth second-order graph as a linear subspace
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
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {B : Base (Lp ℝ 2 (baseVol T)) F}

theorem jet_blank (T : Board d h C N ι σ) : jet T (blank d) = 0 :=
  Prod.ext (Prod.ext (read_zero T (blank d).cont (fun _ => rfl))
    (read_zero T (blank d).cgrad (fun _ => rfl))) (read_zero T (blank d).smooth (fun _ => rfl))

theorem jet_plus (T : Board d h C N ι σ) (f g : Field d) :
    jet T (plus f g) = jet T f + jet T g :=
  Prod.ext (Prod.ext (read_add T f.cont g.cont) (read_add T f.cgrad g.cgrad))
    (read_add T f.smooth g.smooth)

theorem jet_times (T : Board d h C N ι σ) (r : ℝ) (f : Field d) :
    jet T (times r f) = r • jet T f :=
  Prod.ext (Prod.ext (read_smul T r f.cont) (read_smul T r f.cgrad))
    (read_smul T r f.smooth)

def smoothGraph (T : Board d h C N ι σ) : Submodule ℝ (PairSpace T × MatrixSpace T) where
  carrier := Set.range (jet T)
  zero_mem' := ⟨blank d,jet_blank T⟩
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    exact ⟨plus f g,jet_plus T f g⟩
  smul_mem' := by
    rintro r _ ⟨f,rfl⟩
    exact ⟨times r f,jet_times T r f⟩

/-- The H² graph uses no boundary constraints on the approximating
functions. The zero boundary condition will be imposed on its first
two components by the form domain. -/
def secondGraph (T : Board d h C N ι σ) := (smoothGraph T).topologicalClosure

namespace Form
variable (D : Form T B A)

def strong : Submodule ℝ F where
  carrier := {u | ∃ q, (D.pair u,q) ∈ secondGraph T}
  zero_mem' := by
    refine ⟨0,?_⟩
    rw [pair,map_zero,map_zero]
    exact (secondGraph T).zero_mem
  add_mem' := by
    rintro u v ⟨p,hp⟩ ⟨q,hq⟩
    refine ⟨p+q,?_⟩
    rw [pair,map_add,map_add]
    exact (secondGraph T).add_mem hp hq
  smul_mem' := by
    rintro r u ⟨p,hp⟩
    refine ⟨r • p,?_⟩
    rw [pair,map_smul,map_smul]
    exact (secondGraph T).smul_mem r hp

#print axioms strong

end Form

end NonLocalLib.Application.I6.Graded.Fifth
