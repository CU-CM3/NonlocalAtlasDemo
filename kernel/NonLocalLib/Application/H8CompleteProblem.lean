module

public import NonLocalLib.Application.H8CompleteGrid
public import NonLocalLib.Application.H8CompleteSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H8 · Pointwise problem and consistency on the physical grid

Stynes, O'Riordan and Gracia (2017), (1.1) on PDF pp. 1–2,
(3.1)–(3.3) on pp. 7–8. The derivative fields are explicit so
that regularity hypotheses can distinguish an initial singularity
from smoothness on the closed cylinder.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H8Complete
open NonLocalLib.Kernel.CaputoCell NonLocalLib.Kernel.L1Formula NonLocalLib.Kernel.MemoryStep
open NonLocalLib.Application.H8 Real Set

abbrev Field := ℝ → ℝ → ℝ

/-- Spatial coordinate first and time second throughout. -/
structure Jet where
  u : Field
  ux : Field
  uxx : Field
  uxxx : Field
  uxxxx : Field
  ut : Field
  utt : Field

def onBox (L T : ℝ) (v : Field) : Prop :=
  ContinuousOn (fun z : ℝ × ℝ => v z.1 z.2) (Icc 0 L ×ˢ Icc 0 T)

/-- The data, pointwise equation (1.1a) with the Caputo integral,
and homogeneous boundary and initial conditions (1.1b)–(1.1c).
Derivative requirements on the jet are imposed separately. -/
structure Problem (α p L T : ℝ) (c φ : ℝ → ℝ) (f : Field) (J : Jet) : Prop where
  order : 0 < α
  order_lt : α < 1
  diffusivity : 0 < p
  length : 0 < L
  horizon : 0 < T
  reaction : ContinuousOn c (Icc 0 L)
  nonnegative : ∀ x ∈ Icc 0 L, 0 ≤ c x
  initial_data : ContinuousOn φ (Icc 0 L)
  forcing : onBox L T f
  value : onBox L T J.u
  equation : ∀ x ∈ Ioo 0 L, ∀ t ∈ Ioc 0 T,
    caputo α t (J.ut x) - p * J.uxx x t + c x * J.u x t = f x t
  boundary : ∀ t ∈ Ioc 0 T, J.u 0 t = 0 ∧ J.u L t = 0
  initial : ∀ x ∈ Icc 0 L, J.u x 0 = φ x

/-- The spatial derivatives needed for a positive-time stencil.
For the fourth derivative only the bound inside the interval is
used. No mixed derivative or boundary extension is required. -/
structure Spatial (L T B : ℝ) (J : Jet) : Prop where
  nonneg : 0 ≤ B
  first : ∀ t ∈ Ioc 0 T, Slice (J.u · t) (J.ux · t) 0 L
  second : ∀ t ∈ Ioc 0 T, Slice (J.ux · t) (J.uxx · t) 0 L
  third : ∀ t ∈ Ioc 0 T, Slice (J.uxx · t) (J.uxxx · t) 0 L
  fourth : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L, HasDerivAt (J.uxxx · t) (J.uxxxx x t) x
  bound : ∀ t ∈ Ioc 0 T, ∀ x ∈ Ioo 0 L, |J.uxxxx x t| ≤ B

variable {M N n : ℕ} {α L T p h B : ℝ} {c φ : ℝ → ℝ} {f v : Field}
  {J : Jet} {t : ℕ → ℝ} {V : Table M N}

theorem onBox.in_time (hv : onBox L T v) {x : ℝ} (hx : x ∈ Icc 0 L) :
    ContinuousOn (v x) (Icc 0 T) := by
  exact ContinuousOn.comp hv (f := fun s : ℝ => (x,s))
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hs => ⟨hx,hs⟩)

theorem onBox.in_space (hv : onBox L T v) {s : ℝ} (hs : s ∈ Icc 0 T) :
    ContinuousOn (v · s) (Icc 0 L) := by
  exact ContinuousOn.comp hv (f := fun x : ℝ => (x,s))
    (continuous_id.prodMk continuous_const).continuousOn (fun _ hx => ⟨hx,hs⟩)

/-- Bounds on the closed cylinder come from compactness and
continuity. They are chosen before either mesh size. -/
theorem onBox.bound (hv : onBox L T v) (hL : 0 < L) (hT : 0 < T) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 T, |v x s| ≤ K := by
  have h : (Icc 0 L ×ˢ Icc 0 T).Nonempty :=
    ⟨(0,0), ⟨le_rfl,hL.le⟩, ⟨le_rfl,hT.le⟩⟩
  obtain ⟨z, _, hz⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMaxOn h
    (ContinuousOn.abs hv)
  exact ⟨|v z.1 z.2|, abs_nonneg _, fun x hx s hs => hz (show (x,s) ∈ _ from ⟨hx,hs⟩)⟩

theorem level (ht0 : t 0 = 0) (ht : StrictMono t) (htN : t N = T)
    (hn : 0 < n) (hnN : n ≤ N) : t n ∈ Ioc 0 T :=
  ⟨ht0.symm.le.trans_lt (ht hn), (ht.monotone hnN).trans htN.le⟩

theorem Problem.initial_match (P : Problem α p L T c φ f J)
    (hM : 0 < M) (ht0 : t 0 = 0) (H : Scheme α p (L/M) t c φ f V) :
    ∀ i, sample (L/M) t J.u 0 i = lift V 0 i := by
  intro i
  rw [sample, ht0, P.initial _ (position hM P.length i), H.initial]

theorem Problem.sides_match (P : Problem α p L T c φ f J)
    (hM : 0 < M) (ht0 : t 0 = 0) (ht : StrictMono t) (htN : t N = T)
    (H : Scheme α p (L/M) t c φ f V) :
    ∀ n ≤ N, ∀ i ∉ inside M, sample (L/M) t J.u n i = lift V n i := by
  intro n hnN i hi
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · exact P.initial_match hM ht0 H i
  have hb := P.boundary _ (level ht0 ht htN hn hnN)
  rw [H.boundary n hn hnN i hi, sample]
  rcases endpoint (L := L) hM hi with e|e
  · rw [e, hb.1]
  · rw [e, hb.2]

/-- Join the centered stencil to the actual physical grid.
At i=1 and i=M−1 this includes one or both boundary points. -/
theorem Spatial.error (S : Spatial L T B J) (hL : 0 < L) (hM : 0 < M)
    (hn : t n ∈ Ioc 0 T) {i : Sites M} (hi : i ∈ inside M) :
    |(sample (L/M) t J.u n (left i) - 2 * sample (L/M) t J.u n i +
      sample (L/M) t J.u n (right i))/(L/M)^2 - J.uxx (point (L/M) i) (t n)| ≤
      2 * B * (L/M)^2 := by
  obtain ⟨el, er⟩ := neighbors (h := L/M) hi
  have hl := (position hM hL (left i)).1
  have hr := (position hM hL (right i)).2
  rw [el] at hl
  rw [er] at hr
  unfold sample
  rw [el, er]
  exact centered (by positivity) S.nonneg
    ((S.first _ hn).subinterval hl hr) ((S.second _ hn).subinterval hl hr)
    ((S.third _ hn).subinterval hl hr)
    (fun x hx => S.fourth _ hn x ⟨hl.trans_lt hx.1, hx.2.trans_le hr⟩)
    (fun x hx => S.bound _ hn x ⟨hl.trans_lt hx.1, hx.2.trans_le hr⟩)

/-- Cancelling the pointwise equation leaves exactly the temporal
and spatial derivative errors. The coefficient c need not vanish. -/
theorem Problem.consistency (P : Problem α p L T c φ f J) (S : Spatial L T B J)
    (hM : 0 < M) (hn : t n ∈ Ioc 0 T) {i : Sites M} (hi : i ∈ inside M)
    {E : ℝ} (herr :
      |difference (weight α t n) (fun k => sample (L/M) t J.u k i) n -
        caputo α (t n) (J.ut (point (L/M) i))| ≤ E) :
    |lineOp (weight α t) p (L/M) left right (fun j => c (point (L/M) j))
        (sample (L/M) t J.u) n i - sample (L/M) t f n i| ≤
      E + p * (2 * B * (L/M)^2) := by
  have eq := P.equation _ (interior_position hM P.length hi) _ hn
  have herr' := S.error P.length hM hn hi
  let x := point (L/M) i
  let d := difference (weight α t n) (fun k => sample (L/M) t J.u k i) n
  let a := sample (M := M) (L/M) t J.u n
  let b := (a (left i) - 2*a i + a (right i))/(L/M)^2
  have e : lineOp (weight α t) p (L/M) left right (fun j => c (point (L/M) j))
      (sample (L/M) t J.u) n i - sample (L/M) t f n i =
      (d - caputo α (t n) (J.ut x)) - p * (b - J.uxx x (t n)) := by
    unfold lineOp d b a x sample
    rw [← eq]
    ring
  rw [e]
  refine (abs_sub _ _).trans (add_le_add herr ?_)
  rw [abs_mul, abs_of_pos P.diffusivity]
  exact mul_le_mul_of_nonneg_left herr' P.diffusivity.le

#print axioms Problem.consistency

end NonLocalLib.Application.H8Complete
