module

public import NonLocalLib.Application.I6FifthJet
public import NonLocalLib.Application.I6FifthOrdinary
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The ordinary H¹ graph on the physical volume measure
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

abbrev Ambient (T : Board d h C N ι σ) := WithLp 2 (PairSpace T)

def vector (T : Board d h C N ι σ) (f : Field d) : Ambient T :=
  WithLp.toLp 2 (smoothPair T f)

def firstGraph (T : Board d h C N ι σ) : Submodule ℝ (Ambient T) where
  carrier := Set.range (vector T)
  zero_mem' := by
    refine ⟨blank d,?_⟩
    apply WithLp.ofLp_injective 2
    exact Prod.ext (read_zero T (blank d).cont (fun _ => rfl))
      (read_zero T (blank d).cgrad (fun _ => rfl))
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    refine ⟨plus f g,?_⟩
    apply WithLp.ofLp_injective 2
    exact Prod.ext (read_add T f.cont g.cont) (read_add T f.cgrad g.cgrad)
  smul_mem' := by
    rintro r _ ⟨f,rfl⟩
    refine ⟨times r f,?_⟩
    apply WithLp.ofLp_injective 2
    exact Prod.ext (read_smul T r f.cont) (read_smul T r f.cgrad)

def ordinarySpace (T : Board d h C N ι σ) := (firstGraph T).topologicalClosure

abbrev HOne (T : Board d h C N ι σ) := ↥(ordinarySpace T)

instance hOne_complete (T : Board d h C N ι σ) : CompleteSpace (HOne T) :=
  (firstGraph T).isClosed_topologicalClosure.completeSpace_coe

def values (T : Board d h C N ι σ) : HOne T →L[ℝ] Lp ℝ 2 (baseVol T) :=
  (WithLp.fstL 2 ℝ _ _).comp (ordinarySpace T).subtypeL

def gradients (T : Board d h C N ι σ) : HOne T →L[ℝ] Lp (Plane d) 2 (baseVol T) :=
  (WithLp.sndL 2 ℝ _ _).comp (ordinarySpace T).subtypeL

theorem ordinary_norm (w : HOne T) :
    ‖w‖^2 = ‖values T w‖^2 + ‖gradients T w‖^2 :=
  WithLp.prod_norm_sq_eq_of_L2 w.val

def joined (T : Board d h C N ι σ) (f : Field d) : HOne T :=
  ⟨vector T f,(firstGraph T).le_topologicalClosure ⟨f,rfl⟩⟩

theorem joined_dense (T : Board d h C N ι σ) : DenseRange (joined T) := by
  intro w
  obtain ⟨z,hz,ht⟩ := mem_closure_iff_seq_limit.mp w.property
  choose f hf using hz
  have hh : Tendsto (fun n => joined T (f n)) atTop (𝓝 w) := by
    rw [tendsto_subtype_rng]
    change Tendsto (fun n => vector T (f n)) atTop (𝓝 w.val)
    simp_rw [hf]
    exact ht
  exact mem_closure_of_tendsto hh (Eventually.of_forall fun n => ⟨f n,rfl⟩)

#print axioms ordinary_norm
#print axioms joined_dense

end NonLocalLib.Application.I6.Graded.Fifth
