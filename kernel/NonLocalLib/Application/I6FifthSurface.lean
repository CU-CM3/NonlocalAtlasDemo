module

public import NonLocalLib.Application.I6FifthBoundaryMeasure
public import NonLocalLib.Application.I6FifthOperator
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Boundary restriction on smooth fields and its extension to H¹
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
variable {τ : Measure (Plane d)} {L δ : ℝ}
variable [IsFiniteMeasure τ]
namespace Strips
variable (S : Strips T τ L)

include S in
omit [IsFiniteMeasure τ] in
theorem inside : ∀ᵐ x ∂τ, x ∈ body T :=
  S.boundary.mono fun _ hx => (compact_body T).isClosed.closure_eq ▸ hx.1

include S in
theorem mem {f : Plane d → ℝ} (hf : Continuous f) : MemLp f 2 τ := by
  obtain ⟨r,hr⟩ := (compact_body T).exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable r (S.inside.mono fun x hx => hr x hx)

def read {f : Plane d → ℝ} (hf : Continuous f) := (S.mem hf).toLp _

theorem read_eq {f : Plane d → ℝ} (hf : Continuous f) :
    ⇑(S.read hf) =ᵐ[τ] f := (S.mem hf).coeFn_toLp

def chart : Submodule ℝ (HOne T × Lp ℝ 2 τ) where
  carrier := Set.range (fun f : Field d => (joined T f,S.read f.cont))
  zero_mem' := by
    refine ⟨blank d,Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      apply WithLp.ofLp_injective 2
      exact Prod.ext (read_zero T (blank d).cont (fun _ => rfl))
        (read_zero T (blank d).cgrad (fun _ => rfl))
    apply Lp.ext
    exact (S.read_eq (blank d).cont).trans (Lp.coeFn_zero ℝ 2 τ).symm
  add_mem' := by
    rintro _ _ ⟨f,rfl⟩ ⟨g,rfl⟩
    refine ⟨plus f g,Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      apply WithLp.ofLp_injective 2
      exact Prod.ext (read_add T f.cont g.cont) (read_add T f.cgrad g.cgrad)
    change S.read (plus f g).cont = S.read f.cont + S.read g.cont
    apply Lp.ext
    filter_upwards [S.read_eq (plus f g).cont,S.read_eq f.cont,S.read_eq g.cont,
      Lp.coeFn_add (S.read f.cont) (S.read g.cont)] with x h hg hf he
    rw [h,he,Pi.add_apply,hg,hf]
    rfl
  smul_mem' := by
    rintro r _ ⟨f,rfl⟩
    refine ⟨times r f,Prod.ext ?_ ?_⟩
    · apply Subtype.ext
      apply WithLp.ofLp_injective 2
      exact Prod.ext (read_smul T r f.cont) (read_smul T r f.cgrad)
    change S.read (times r f).cont = r • S.read f.cont
    apply Lp.ext
    filter_upwards [S.read_eq (times r f).cont,S.read_eq f.cont,
      Lp.coeFn_smul r (S.read f.cont)] with x h hf he
    rw [h,he,Pi.smul_apply,hf]
    rfl

theorem operator : ∃ P : HOne T →L[ℝ] Lp ℝ 2 τ, ∀ f : Field d,
    P (joined T f) = S.read f.cont := by
  have hd : Dense (Prod.fst '' (S.chart : Set (HOne T × Lp ℝ 2 τ))) := by
    intro x
    apply closure_mono _ ((joined_dense T) x)
    rintro _ ⟨f,rfl⟩
    exact ⟨_,⟨f,rfl⟩,rfl⟩
  have hb (z) (h : z ∈ S.chart) : ‖z.2‖^2 ≤ 2*L^4*‖z.1‖^2 := by
    obtain ⟨f,rfl⟩ := h
    change ‖S.read f.cont‖^2 ≤ _
    apply le_trans _ (S.trace_cost f)
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    simp_rw [real_inner_self_eq_norm_sq]
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [S.read_eq f.cont] with x hx
    rw [hx]
  obtain ⟨P,hp⟩ := extend_graph S.chart hb hd
  exact ⟨P,fun f => hp _ ⟨f,rfl⟩⟩

def trace : HOne T →L[ℝ] Lp ℝ 2 τ := S.operator.choose

theorem trace_smooth (f : Field d) : S.trace (joined T f) = S.read f.cont :=
  S.operator.choose_spec f

#print axioms trace_smooth

end Strips

end NonLocalLib.Application.I6.Graded.Fifth
