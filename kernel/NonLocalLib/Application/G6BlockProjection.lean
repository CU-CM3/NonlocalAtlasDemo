module

public import NonLocalLib.Application.G6ContinuumLevels
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Convergence of eigenspace projections with multiplicities
-/

@[expose] public section
noncomputable section

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
variable {z : ℕ → E} {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E}
open Module SamplingLimit
attribute [local instance] pointsLaw_prob

open NonLocalLib.Kernel.VariationalSpectrum NonLocalLib.Kernel.GraphOperator
open scoped RealInnerProductSpace

open Neumann
open scoped ContDiff
variable {m : Bool} {u v : E → ℝ} {g j : E → E}

variable {S : Sampling μ (pointsLaw z) (stepSize ε)}
    {C : Cloud S} {T : Matrices} {s : ℕ → ℝ} {F : ℕ → (E → ℝ) → ℝ}
    {c : ℝ} {A : Represents C F T s} {k : ℕ}
variable {h : Region D μ ρ a b} {L : Tower (weakSpace h m)}

variable {I : Type*} {p : I → ℕ} {f : ℕ → I → E → ℝ}

def FrameAt (A : Represents C F T s) (p : I → ℕ) (n : ℕ) (f : I → E → ℝ) :=
  (∀ i, Eigenvector C T n (A.value (p i) n) (f i)) ∧
    Orthonormal ℝ (fun i => coords (C.x n) (f i))

omit [BorelSpace E] [IsProbabilityMeasure μ] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem frames [Finite I] (A : Represents C F T s) (hi : Function.Injective p) :
    ∃ f : ℕ → I → E → ℝ, ∀ᶠ n in atTop, FrameAt A p n (f n) := by
  have hb : ∀ᶠ n in atTop, ∀ i, p i < Fintype.card (Labels n) := by
    refine eventually_all.mpr fun i => ?_
    filter_upwards [eventually_ge_atTop (p i)] with n hn
    simpa [Labels] using Nat.lt_succ_of_le hn
  have ha (n : ℕ) : ∃ f, (∀ i, p i < Fintype.card (Labels n)) → FrameAt A p n f := by
    by_cases hn : ∀ i, p i < Fintype.card (Labels n)
    · let B := (A.symm n).eigenvectorBasis (dimension (Labels n))
      let j : I → Fin (Fintype.card (Labels n)) := fun i => Fin.rev ⟨p i,hn i⟩
      have hj : Function.Injective j :=
        fun _ _ he => hi (congrArg Fin.val (Fin.rev_injective he))
      choose v hv using fun i => coords_onto (C.inj n) (B (j i))
      have ho := B.orthonormal.comp j hj
      refine ⟨v,fun _ => ⟨fun i => ?_,?_⟩⟩
      · rw [Eigenvector,hv,Represents.value,dite_eq_left (hn i)]
        exact ⟨ho.norm_eq_one i,(A.symm n).apply_eigenvectorBasis _ _⟩
      simp_rw [hv]
      exact ho
    exact ⟨0,fun h => (hn h).elim⟩
  choose v hv using ha
  exact ⟨v,hb.mono fun n h => hv n h⟩

omit [IsProbabilityMeasure μ] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem FrameAt.lift {n : ℕ} {u : I → E → ℝ} (hf : FrameAt A p n u) :
    Orthonormal ℝ (fun i => lifted S n (u i)) := by
  obtain ⟨D,hD⟩ := exists_embedding (coords_onto (C.inj n)) (graph_inner S F (C.push n))
  change Orthonormal ℝ (fun i => (graphForm S F n).lift (u i))
  simp_rw [hD]
  exact hf.2.comp_linearIsometry D

theorem Comparison.finite (V : Comparison A (weakForm D ρ m) c) (L : Tower (weakSpace h m))
    (p : I → ℕ) (hf : ∀ᶠ n in atTop, FrameAt A p n (f n)) (J : Finset I)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ i ∈ J, ∃ u : Lp ℝ 2 μ, u ∈ L.space (L.r (p i)) ∧
      Tendsto (fun n => lifted S (φ (ψ n)) (f (φ (ψ n)) i)) atTop (𝓝 u) := by
  induction J using Finset.induction_on with
  | empty => exact ⟨id,strictMono_id,by simp⟩
  | @insert i J _ ih =>
    obtain ⟨χ,hχ,H⟩ := ih
    have he := (hφ.comp hχ).tendsto_atTop.eventually hf
    obtain ⟨u,ψ,hψ,_,hu,ht⟩ := V.extract L (k:=p i)
      (v:=fun n => f (φ (χ n)) i) (hφ.comp hχ) (he.mono fun _ h => h.1 i)
    refine ⟨χ ∘ ψ,hχ.comp hψ,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨u,hu,ht⟩
    obtain ⟨y,hy,hl⟩ := H j hj
    exact ⟨y,hy,hl.comp hψ.tendsto_atTop⟩

theorem Comparison.frame [Fintype I]
    (V : Comparison A (weakForm D ρ m) c) (L : Tower (weakSpace h m))
    (hf : ∀ᶠ n in atTop, FrameAt A p n (f n)) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    ∃ (ψ : ℕ → ℕ) (u : I → Lp ℝ 2 μ), StrictMono ψ ∧ Orthonormal ℝ u ∧
      ∀ i, u i ∈ L.space (L.r (p i)) ∧
        Tendsto (fun n => lifted S (φ (ψ n)) (f (φ (ψ n)) i)) atTop (𝓝 (u i)) := by
  obtain ⟨ψ,hψ,hh⟩ := V.finite L p hf Finset.univ hφ
  choose u hu ht using fun i => hh i (Finset.mem_univ i)
  have ho := ((hφ.comp hψ).tendsto_atTop.eventually hf).mono fun n h => h.lift
  refine ⟨ψ,u,hψ,⟨fun i => unit_limit (ht i) (ho.mono fun _ h => h.norm_eq_one i),
    fun i j h => ?_⟩,fun i => ⟨hu i,ht i⟩⟩
  exact tendsto_nhds_unique ((ht i).inner (ht j))
    (tendsto_const_nhds.congr' (ho.mono fun _ H => (H.inner_eq_zero h).symm))

#print axioms frames
#print axioms FrameAt.lift
#print axioms Comparison.finite
#print axioms Comparison.frame

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
variable {z : ℕ → E} {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E}
open Module SamplingLimit
attribute [local instance] pointsLaw_prob

open NonLocalLib.Kernel.VariationalSpectrum NonLocalLib.Kernel.GraphOperator
open scoped RealInnerProductSpace

open Neumann
open scoped ContDiff
variable {m : Bool} {u v : E → ℝ} {g j : E → E}

variable {S : Sampling μ (pointsLaw z) (stepSize ε)}
    {C : Cloud S} {T : Matrices} {s : ℕ → ℝ} {F : ℕ → (E → ℝ) → ℝ}
    {c : ℝ} {A : Represents C F T s} {k : ℕ}
variable {h : Region D μ ρ a b} {L : Tower (weakSpace h m)}

variable {I : Type*} [Fintype I] {p : I → ℕ} {f : ℕ → I → E → ℝ}

def blockProject (C : Cloud S) (n : ℕ) (v : I → E → ℝ) (g : E → ℝ) :=
  ∑ i, ⟪coords (C.x n) (v i),coords (C.x n) g⟫ • v i

omit [IsProbabilityMeasure μ] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
theorem lift_project (C : Cloud S) (n : ℕ) (v : I → E → ℝ) (g : E → ℝ) :
    lifted S n (blockProject C n v g) = ∑ i, ⟪lifted S n (v i),lifted S n g⟫ • lifted S n (v i) := by
  let r i := ⟪coords (C.x n) (v i),coords (C.x n) g⟫
  have he (i : I) : ⟪lifted S n (v i),lifted S n g⟫ = r i :=
    graph_inner S (fun _ _ => 0) (C.push n) _ _
  simp_rw [he]
  have ha (y : E → ℝ) : ⇑(lifted S n y) =ᵐ[μ] y ∘ S.move n :=
    ((S.finite_mem n y).comp_measurePreserving (S.push n)).coeFn_toLp
  apply Lp.ext
  refine (ha _).trans (EventuallyEq.symm ?_)
  refine (Lp.coeFn_finsetSum Finset.univ (fun i => r i • lifted S n (v i))).trans ?_
  filter_upwards [ae_all_iff.mpr (fun i => Lp.coeFn_smul (r i) (lifted S n (v i))),
    ae_all_iff.mpr (fun i => ha (v i))] with x hx hy
  rw [Function.comp_apply,blockProject,Finset.sum_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [hx,Pi.smul_apply,hy];rfl

omit [IsProbabilityMeasure μ] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- The graph formula is the orthogonal projection in empirical
coordinates. It is independent of the chosen basis of that span. -/
theorem block_is_projection {n : ℕ} {v : I → E → ℝ} (hf : FrameAt A p n v)
    (g : E → ℝ) :
    coords (C.x n) (blockProject C n v g) =
      (Submodule.span ℝ (range (fun i => coords (C.x n) (v i)))).starProjection
        (coords (C.x n) g) := by
  rw [projection_formula (E:=Submodule.span ℝ (range (fun i => coords (C.x n) (v i))))
    hf.2 (fun i => Submodule.subset_span ⟨i,rfl⟩)
    (finrank_span_eq_card hf.2.linearIndependent)]
  ext j
  simp only [blockProject,coords,Finset.sum_apply,Pi.smul_apply,WithLp.ofLp_sum,
    PiLp.smul_apply,WithLp.ofLp_toLp,smul_eq_mul,Finset.sum_div,mul_div_assoc]

theorem Comparison.project (V : Comparison A (weakForm D ρ m) c)
    (L : Tower (weakSpace h m)) (k : ℕ) (B : Submodule ℝ (Lp ℝ 2 μ))
    [FiniteDimensional ℝ B] (hb : B = L.space (L.r k))
    (hi : ∀ i, L.r (p i) = L.r k) (hd : finrank ℝ B = Fintype.card I)
    (hf : ∀ᶠ n in atTop, FrameAt A p n (f n))
    (hs : ∀ n, MapsTo (S.move n) D D)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (g : ℕ → E → ℝ) (y : Lp ℝ 2 μ)
    (ht : Tendsto (fun n => tl μ (pointsLaw z (φ n)) y (g n)) atTop (𝓝 0)) :
    Tendsto (fun n => tl μ (pointsLaw z (φ n)) (B.starProjection y)
      (blockProject C (φ n) (f (φ n)) (g n))) atTop (𝓝 0) := by
  rw [reference_iff h hφ hs] at ht ⊢
  simp_rw [lift_project]
  rw [tendsto_def]
  intro U hU
  by_contra he
  obtain ⟨χ,hχ,hbad⟩ := extraction_of_frequently_atTop (not_eventually.mp he)
  obtain ⟨ψ,u,hψ,ho,hu⟩ := V.frame L hf (hφ.comp hχ)
  have hy := ht.comp (hχ.comp hψ).tendsto_atTop
  have hz := tendsto_finsetSum (Finset.univ : Finset I) fun i _ =>
    (((hu i).2.inner (𝕜:=ℝ) hy).smul (hu i).2)
  have hm (i : I) : u i ∈ B := by rw [hb,← hi i]; exact (hu i).1
  rw [projection_formula ho hm hd] at hU
  obtain ⟨n,hn⟩ := (hz.eventually hU).exists
  exact hbad (ψ n) hn

#print axioms lift_project
#print axioms block_is_projection
#print axioms Comparison.project

end NonLocalLib.Application.G6.Physical

namespace NonLocalLib.Application.G6.Physical
open MeasureTheory Filter Topology Set
open NonLocalLib.Kernel.RadialGraph NonLocalLib.Kernel.MassAssignment
open scoped ENNReal NNReal Classical

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [IsProbabilityMeasure μ] {D : Set E} {ρ : E → ℝ}
    {a b : ℝ} {η : ℝ → ℝ} {ε : ℕ → ℝ}
variable {z : ℕ → E} {X : Type*} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {Z : ℕ → X → E}
open Module SamplingLimit
attribute [local instance] pointsLaw_prob

open NonLocalLib.Kernel.VariationalSpectrum NonLocalLib.Kernel.GraphOperator
open scoped RealInnerProductSpace

open Neumann
open scoped ContDiff
variable {m : Bool} {u v : E → ℝ} {g j : E → E}

variable {S : Sampling μ (pointsLaw z) (stepSize ε)}
    {C : Cloud S} {T : Matrices} {s : ℕ → ℝ} {F : ℕ → (E → ℝ) → ℝ}
    {c : ℝ} {A : Represents C F T s} {k : ℕ}
variable {h : Region D μ ρ a b} {L : Tower (weakSpace h m)}

/-- All ranks in a level set, counted with multiplicity. The finite
projectors act on the whole block, including if the sampled levels split. -/
def Projections (A : Represents C F T s) (L : Tower (weakSpace h m)) (k : ℕ) :=
  let B := L.space (L.r k)
  ∃ (d : ℕ) (p : Fin d → ℕ) (_ : FiniteDimensional ℝ B),
    Function.Injective p ∧ range p = {i | L.r i = L.r k} ∧ finrank ℝ B = d ∧
    (∃ f : ℕ → Fin d → E → ℝ, ∀ᶠ n in atTop, FrameAt A p n (f n)) ∧
    ∀ f : ℕ → Fin d → E → ℝ, (∀ᶠ n in atTop, FrameAt A p n (f n)) →
    ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ (g : ℕ → E → ℝ) (y : Lp ℝ 2 μ),
      Tendsto (fun n => tl μ (pointsLaw z (φ n)) y (g n)) atTop (𝓝 0) →
      Tendsto (fun n => tl μ (pointsLaw z (φ n)) (B.starProjection y)
        (blockProject C (φ n) (f (φ n)) (g n))) atTop (𝓝 0)

theorem Comparison.projections (V : Comparison A (weakForm D ρ m) c)
    (L : Tower (weakSpace h m)) (hs : ∀ n, MapsTo (S.move n) D D) (k : ℕ) :
    Projections A L k := by
  let I := {i // L.r i = L.r k}
  have t := (V.spectrum h).1
  let _ : Fintype I := (L.finite_block t (L.r k)).fintype
  let p : Fin (Fintype.card I) → ℕ := fun i => ((Fintype.equivFin I).symm i).val
  have hp : Function.Injective p := Subtype.val_injective.comp (Fintype.equivFin I).symm.injective
  have hi (i) : L.r (p i) = L.r k := ((Fintype.equivFin I).symm i).property
  obtain ⟨hB,hD⟩ := L.multiplicity t (L.r k)
  have hd : finrank ℝ (L.space (L.r k)) = Fintype.card I := hD.trans Nat.card_eq_fintype_card
  refine ⟨_,p,hB,hp,?_,hd,frames A hp,fun _ hf _ hφ => V.project L k _ rfl hi
    (by rw [Fintype.card_fin];exact hd) hf hs hφ⟩
  ext i
  refine ⟨fun ⟨j,hj⟩ => hj ▸ hi j, fun hl => ⟨(Fintype.equivFin I) ⟨i,hl⟩,?_⟩⟩
  simp only [p,Equiv.symm_apply_apply]

def Spectral (A : Represents C F T s) (L : Tower (weakSpace h m)) (c : ℝ) : Prop :=
  (∀ t y, y ∈ L.space t ↔ ∃ w, Equation (weakSpace h m) t y w) ∧
  ∀ k, Tendsto (fun n => s n * A.value k n) atTop (𝓝 (c * L.r k)) ∧
    Projections A L k ∧ ∀ (φ : ℕ → ℕ), StrictMono φ → ∀ v : ℕ → E → ℝ,
      (∀ᶠ n in atTop, Eigenvector C T (φ n) (A.value k (φ n)) (v n)) →
      (∃ (y : Lp ℝ 2 μ) (ψ : ℕ → ℕ), StrictMono ψ ∧ ‖y‖ = 1 ∧ y ∈ L.space (L.r k) ∧
        Tendsto (fun n => tl μ (pointsLaw z (φ (ψ n))) y (v (ψ n))) atTop (𝓝 0)) ∧
      ∀ y : Lp ℝ 2 μ, Tendsto (fun n => tl μ (pointsLaw z (φ n)) y (v n)) atTop (𝓝 0) →
        ‖y‖ = 1 ∧ y ∈ L.space (L.r k)

theorem Comparison.spectral (V : Comparison A (weakForm D ρ m) c)
    (L : Tower (weakSpace h m)) (hs : ∀ n, MapsTo (S.move n) D D) :
    Spectral A L c := by
  refine ⟨fun _ _ => ⟨L.equation,fun ⟨_,hw⟩ => L.identify (V.spectrum h).1 hw⟩,
    fun k => ⟨V.values L k,V.projections L hs k,fun φ hφ v hv => ?_⟩⟩
  obtain ⟨y,ψ,hψ,hy,hm,ht⟩ := V.extract L hφ hv
  exact ⟨⟨y,ψ,hψ,hy,hm,(reference_iff h (hφ.comp hψ) hs y (v ∘ ψ)).mpr ht⟩,
    fun _ ht => V.every_limit L hφ hv ((reference_iff h hφ hs _ v).mp ht)⟩

#print axioms Comparison.projections
#print axioms Comparison.spectral

end NonLocalLib.Application.G6.Physical
