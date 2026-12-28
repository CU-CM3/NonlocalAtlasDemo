module

public import NonLocalLib.Application.I6FifthClosed
public import NonLocalLib.Application.I6FifthRead
public import NonLocalLib.Application.I6FifthDiagonal
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shifted sine loads generate a dense range on rectangular domains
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
namespace Form
variable (D : Form T B A)

theorem smooth_strong (f : Field d) (hf : smoothPair T f ∈ zeroSpace T) :
    ∃ v ∈ D.strong, B.inc v = readField T f.cont ∧ D.grad v = readField T f.cgrad := by
  rw [← D.domain] at hf
  obtain ⟨v,hv⟩ := hf
  refine ⟨v,⟨readField T f.smooth,?_⟩,congrArg Prod.fst hv,congrArg Prod.snd hv⟩
  change D.pair v = smoothPair T f at hv
  rw [hv]
  exact (smoothGraph T).le_topologicalClosure ⟨f,rfl⟩

theorem shifted_eigen (ha : 1 ≤ A) (f : Field d) (hf : smoothPair T f ∈ zeroSpace T)
    {m : ℝ} (hp : 0 ≤ m) (he : ∀ x, lap f x = -m * f.u x) :
    readField T f.cont ∈ D.shifted := by
  obtain ⟨v,hv,hb,hg⟩ := D.smooth_strong f hf
  have h₀ : readField T (lap_cont f) = -m • B.inc v := by
    apply Lp.ext
    rw [hb]
    filter_upwards [read_ae T (lap_cont f),read_ae T f.cont,
      Lp.coeFn_smul (-m) (readField T f.cont)] with x hx hy hz
    rw [hx,hz,Pi.smul_apply,hy,smul_eq_mul,he]
  have hs : (A + m) • B.inc v ∈ D.shifted := by
    refine ⟨v,hv,fun w => ?_⟩
    rw [real_inner_smul_left,hg,real_inner_comm (D.grad w),D.green,h₀,
      real_inner_smul_right,real_inner_comm (B.inc v)]
    ring
  have hn : 0 < A + m := by linarith
  have ht := D.shifted.smul_mem (A+m)⁻¹ hs
  rw [smul_smul,inv_mul_cancel₀ hn.ne',one_smul,hb] at ht
  exact ht

include D in
theorem test_density (V : Submodule ℝ (Lp ℝ 2 (baseVol T)))
    (hv : ∀ f : Field d, tsupport f.u ⊆ interior (body T) →
      readField T f.cont ∈ V.topologicalClosure) :
    Dense (V : Set (Lp ℝ 2 (baseVol T))) := by
  have hm (u : F) : B.inc u ∈ V.topologicalClosure := by
    have hz : D.pair u ∈ zeroSpace T := by rw [← D.domain]; exact ⟨u,rfl⟩
    have hc : IsClosed {z : PairSpace T | z.1 ∈ V.topologicalClosure} :=
      V.isClosed_topologicalClosure.preimage continuous_fst
    refine closure_minimal ?_ hc hz
    rintro _ ⟨f,hf,rfl⟩
    exact hv f hf
  intro x
  apply V.isClosed_topologicalClosure.mem_of_tendsto (B.load_limit x)
  apply Eventually.of_forall
  intro S
  rw [← B.image_series]
  exact hm _

end Form

namespace Axes
variable (E : Axes d) (D : Form T B A)

theorem shifted_dense (hx : E.region T) (ha : 1 ≤ A)
    (hzero : ∀ k, ∀ f : Field d, f.u = E.atom k → smoothPair T f ∈ zeroSpace T) :
    Dense (D.shifted : Set (Lp ℝ 2 (baseVol T))) := by
  have h (k : Fin d → ℤ) : readField T (E.atom_cont k) ∈ D.shifted := by
    obtain ⟨f,hf,he⟩ := E.diagonal k
    have hv := D.shifted_eigen ha f (hzero k f hf) (E.eigen_nn k) he
    exact (show readField T f.cont = readField T (E.atom_cont k) by
      apply Lp.ext
      filter_upwards [read_ae T f.cont,read_ae T (E.atom_cont k)] with x hg hg'
      rw [hg,hg',hf]) ▸ hv
  exact D.test_density D.shifted (fun f hf => E.reads hx h f.cont hf)

#print axioms shifted_dense

end Axes

end NonLocalLib.Application.I6.Graded.Fifth
