module

public import NonLocalLib.Application.I6Truncation
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Discrete state spaces and controls

The conforming trial space may be any finite-dimensional subspace in
the truncated region. A discrete control is constrained pointwise and
is constant a.e. on each base cell. Neither a preconstructed projection
nor closedness of the discrete control set is assumed.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.I6

open NonLocalLib.Kernel.Variational NonLocalLib.Kernel.Optimality
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

variable {Z X E G ι : Type*} [MeasurableSpace Z] [MeasurableSpace X]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ρ : Measure Z} {ν : Measure X} {s : ℝ}

def cellwise (ν : Measure X) (A : ι → Set X) : Set (Lp ℝ 2 ν) :=
  {w | ∀ i, ∃ c : ℝ, ∀ᵐ x ∂ν.restrict (A i), w x = c}

theorem cellwise_closed (ν : Measure X) (A : ι → Set X) :
    IsClosed (cellwise ν A) := by
  apply isSeqClosed_iff_isClosed.mp
  intro u z hu lim
  obtain ⟨ψ, _, conv⟩ := (tendstoInMeasure_of_tendsto_Lp lim).exists_seq_tendsto_ae
  intro i
  by_cases h : ν.restrict (A i) = 0
  · exact ⟨0, by simp [h]⟩
  have := ae_neBot.2 h
  choose c hc using fun n => hu n i
  have point : ∀ᵐ x ∂ν.restrict (A i), Tendsto (c ∘ ψ) atTop (𝓝 (z x)) := by
    filter_upwards [conv.filter_mono (ae_mono Measure.restrict_le_self),
      ae_all_iff.mpr hc] with x hx hxc
    exact hx.congr (fun n => hxc (ψ n))
  obtain ⟨y, hy⟩ := point.exists
  exact ⟨z y, point.mono fun _ hx => tendsto_nhds_unique hx hy⟩

theorem cellwise_convex (ν : Measure X) (A : ι → Set X) : Convex ℝ (cellwise ν A) := by
  intro u hu v hv a b _ _ _ i
  obtain ⟨c,hc⟩ := hu i
  obtain ⟨d,hd⟩ := hv i
  have res := ae_mono (Measure.restrict_le_self (μ := ν) (s := A i))
  refine ⟨a*c + b*d, ?_⟩
  filter_upwards [hc, hd, (Lp.coeFn_add (a • u) (b • v)).filter_mono res,
    (Lp.coeFn_smul a u).filter_mono res, (Lp.coeFn_smul b v).filter_mono res]
    with x h₁ h₂ h₃ h₄ h₅
  simp only [h₃, Pi.add_apply, h₄, h₅, Pi.smul_apply, smul_eq_mul, h₁, h₂]

theorem feasible_discrete [IsFiniteMeasure ν] (A : ι → Set X) {a b : ℝ} (hab : a ≤ b) :
    (box ν a b ∩ cellwise ν A).Nonempty := by
  have m : MemLp (fun _ : X => a) 2 ν := memLp_const a
  refine ⟨m.toLp _, ?_, ?_⟩
  · filter_upwards [m.coeFn_toLp] with x hx
    rw [hx]
    exact ⟨le_rfl, hab⟩
  · exact fun i => ⟨a, m.coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self)⟩

namespace Cylinder

variable (D : Cylinder ρ ν E G) (T : Set Z) (V : Submodule ℝ E)
    [FiniteDimensional ℝ V]

def onGrid (s : ℝ) (q : Lp ℝ 2 ν) (u : V) :=
  ∀ v : V, D.bilinear T s u v = ⟪q, D.trace v⟫

theorem grid_system (conforming : V ≤ D.slab T) (hs : s ∈ Ioo (0 : ℝ) 1)
    {K : Set (Lp ℝ 2 ν)} (ne : K.Nonempty) (closed : IsClosed K) (cv : Convex ℝ K)
    (t : Lp ℝ 2 ν) {μ : ℝ} (pos : 0 < μ) :
    System (D.onGrid T V s) (D.trace.comp V.subtypeL) K t μ := by
  let : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have eq (u v : V) : D.bilinear T s u v = D.form s u v :=
    D.restrict_form T s ⟨u, conforming u.property⟩ v
  have grid : D.onGrid T V s = (fun q (u : V) => ∀ v : V, D.form s u v = ⟪q, D.trace v⟫) := by
    funext q u
    simp_rw [onGrid, eq]
  rw [grid]
  exact weak_system _ (coerciveOn _ (D.coercive hs) V)
    (fun u v => D.symmetric s u v) (D.trace.comp V.subtypeL) ne closed cv t pos

-- claim: I6-t5-8@1
/-- Theorem 5.8, p. 15. Apply the weighted integral equation on any
conforming finite-dimensional trial space, with the full variable L²
control bounds. The state and adjoint are tested on all trial functions.
The pair minimizing (1.1) is unique and is characterized by (5.13).
No mesh regularity beyond conformity is needed for this result. -/
theorem semidiscrete_system (conforming : V ≤ D.slab T) (hs : s ∈ Ioo (0 : ℝ) 1)
    {lo hi : Lp ℝ 2 ν} (hab : ∀ᵐ x ∂ν, lo x ≤ hi x) (t : Lp ℝ 2 ν)
    {μ : ℝ} (pos : 0 < μ) :
    System (D.onGrid T V s) (D.trace.comp V.subtypeL) (boxOf ν lo hi) t μ :=
  D.grid_system T V conforming hs (boxOf_nonempty hab)
    (boxOf_closed ν lo hi) (boxOf_convex ν lo hi) t pos

#print axioms semidiscrete_system

-- claim: I6-t5-15@1
/-- Theorem 5.15, p. 18. Use the same conforming space for (5.20)
and (5.22), now with constant bounds and a.e. cellwise constant
controls. Construct feasibility and prove closedness and convexity
directly. Obtain the unique optimal pair and both directions of
(5.23) with the restricted test controls. -/
theorem fully_discrete_system [IsFiniteMeasure ν] (A : ι → Set X)
    (conforming : V ≤ D.slab T) (hs : s ∈ Ioo (0 : ℝ) 1)
    {a b : ℝ} (hab : a ≤ b) (t : Lp ℝ 2 ν) {μ : ℝ} (pos : 0 < μ) :
    System (D.onGrid T V s) (D.trace.comp V.subtypeL) (box ν a b ∩ cellwise ν A) t μ :=
  D.grid_system T V conforming hs (feasible_discrete A hab)
    ((box_closed ν a b).inter (cellwise_closed ν A))
    ((box_convex ν a b).inter (cellwise_convex ν A)) t pos

#print axioms fully_discrete_system

end Cylinder

end NonLocalLib.Application.I6
