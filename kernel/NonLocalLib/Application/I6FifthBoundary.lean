module

public import NonLocalLib.Application.I6FifthMoment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vanishing boundary moments by closure of compactly supported tests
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

/-- A boundary pick uses a boundary face. In particular it vanishes
on every test supported away from the boundary. No bounds on
interpolation errors or Sobolev traces enter this condition. -/
def BoundaryPicks (T : Board d h C N ι σ) : Prop :=
  ∀ j, T.boundary j → (∃ i, j ∈ (T.S i).nodes) ∧
    ∀ f : Field d, tsupport f.u ⊆ interior (body T) → T.pick j f = 0

theorem route_end {P : Finset ι} {v : Plane d} {l : Field d → ℝ} {i : ι} {n : ℕ}
    (r : Route T.K P C v l n i) : ∃ k, ∃ M : Moment (T.K k) C v, ∀ f, l f = M.eval f := by
  induction r with
  | start _ m h => exact ⟨_,m,h⟩
  | next _ _ _ _ _ _ ih => exact ih

theorem Physical.boundary_eval (P : Physical T A ρ) (D : Form T B A)
    (hb : BoundaryPicks T) (j : σ) (hj : T.boundary j) :
    ∃ q : PairSpace T → ℝ, Continuous q ∧ (∀ f, q (smoothPair T f) = T.pick j f) ∧
      ∀ u, q (D.pair u) = 0 := by
  obtain ⟨⟨i,hi⟩,hz⟩ := hb j hj
  obtain ⟨_,_,r⟩ := T.reach i j hi
  obtain ⟨k,M,hM⟩ := route_end r
  have he (f) : functional T k M (smoothPair T f) = T.pick j f :=
    (P.functional_eval k M f).trans (hM f).symm
  refine ⟨_,functional_cont T k M,he,fun u => ?_⟩
  have hu : D.pair u ∈ zeroSpace T := by rw [← D.domain]; exact ⟨u,rfl⟩
  have hc : IsClosed {w : PairSpace T | functional T k M w = 0} :=
    isClosed_eq (functional_cont T k M) continuous_const
  refine closure_minimal ?_ hc hu
  rintro _ ⟨f,hf,rfl⟩
  exact (he f).trans (hz f hf)

theorem Physical.edge_near [Fintype σ] (P : Physical T A ρ) (D : Form T B A)
    (hb : BoundaryPicks T) (u : F) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ z in 𝓝 (D.pair u), ∀ f, smoothPair T f = z → T.edgeSize f δ := by
  have hx (j : σ) :
      ∀ᶠ z in 𝓝 (D.pair u), ∀ f, smoothPair T f = z → T.boundary j →
        (T.pick j f)^2 ≤ h^4 * δ := by
    by_cases hj : T.boundary j
    · obtain ⟨q,hq,he,hzero⟩ := P.boundary_eval D hb j hj
      have hp : q (D.pair u)^2 < h^4 * δ := by
        rw [hzero]
        have := T.positive
        simpa using (show 0 < h^4*δ by positivity)
      filter_upwards [(hq.pow 2).continuousAt.eventually (gt_mem_nhds hp)] with z hz
      rintro f rfl _
      rw [← he]
      exact hz.le
    exact Eventually.of_forall fun _ _ _ h' => (hj h').elim
  filter_upwards [eventually_all.mpr hx] with z hz
  exact fun f hf j hj => hz j f hf hj

#print axioms Physical.edge_near

end NonLocalLib.Application.I6.Graded.Fifth
