module

public import NonLocalLib.Application.H8Complete
public import NonLocalLib.Application.H8CompleteBarrier
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H8 · Theorem 3.2 with the uniformity convention on p. 1059

Stynes, O'Riordan and Gracia (2017), DOI 10.1137/16M1082329.
Equation (3.5) on printed p. 1064, PDF p. 8. The constant is chosen
before T and before the mesh, with the two smoothness bounds fixed.
Compactness supplies such bounds for any given smooth solution.
The argument does not infer a uniform regularity bound on an
unbounded time interval from compactness on bounded intervals.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H8Complete
open NonLocalLib.Kernel.CaputoCell NonLocalLib.Kernel.L1Formula NonLocalLib.Kernel.MemoryStep
open NonLocalLib.Application.H8 Real Set

def BoundOn (L T K : ℝ) (v : Field) : Prop :=
  ∀ x ∈ Icc 0 L, ∀ s ∈ Icc 0 T, |v x s| ≤ K

def timeCoefficient (α A : ℝ) := A * (1 + (1-α)⁻¹) / Gamma (1-α)

variable {α p L T A B : ℝ} {c φ : ℝ → ℝ} {f : Field} {J : Jet}

theorem Smooth.with_space_bound (H : Smooth L T J) (P : Problem α p L T c φ f J)
    (hB : 0 ≤ B) (bound : BoundOn L T B J.uxxxx) : Spatial L T B J := by
  have mem {s : ℝ} (hs : s ∈ Ioc 0 T) : s ∈ Icc 0 T := ⟨hs.1.le,hs.2⟩
  exact ⟨hB,
    fun _ hs => ⟨P.value.in_space (mem hs), H.cx.in_space (mem hs), H.dx _ (mem hs)⟩,
    fun _ hs => ⟨H.cx.in_space (mem hs), H.cxx.in_space (mem hs), H.dxx _ (mem hs)⟩,
    fun _ hs => ⟨H.cxx.in_space (mem hs), H.cxxx.in_space (mem hs), H.dxxx _ (mem hs)⟩,
    fun _ hs => H.dxxxx _ (mem hs),
    fun _ hs _ hx => bound _ ⟨hx.1.le,hx.2.le⟩ _ (mem hs)⟩

/-- A single constant controls the normalized temporal residual
over all positions and all positive grid levels. -/
theorem Smooth.with_time_bound (H : Smooth L T J) (P : Problem α p L T c φ f J)
    (bound : BoundOn L T A J.utt) (hA : 0 ≤ A) :
    ∀ N : ℕ, 0 < N → ∀ n, 0 < n → n ≤ N → ∀ x ∈ Icc 0 L,
      |difference (weight α (node (T/N)) n) (fun k => J.u x (node (T/N) k)) n -
        caputo α (node (T/N) n) (J.ut x)| ≤ timeCoefficient α A * (T/N)^(2-α) := by
  intro N hN n hn hnN x hx
  have hτ := div_pos P.horizon (Nat.cast_pos.mpr hN)
  have htop := (level (node_zero _) (node_mono hτ) (node_end hN) hn hnN).2
  have hu : Slice (J.u x) (J.ut x) 0 T :=
    ⟨P.value.in_time hx, H.ct.in_time hx, H.dt x hx⟩
  have hv : Slice (J.ut x) (J.utt x) 0 T :=
    ⟨H.ct.in_time hx, H.ctt.in_time hx, H.dtt x hx⟩
  exact time_error P.order P.order_lt hτ hn hA (hu.subinterval le_rfl htop)
    (hv.subinterval le_rfl htop) (fun s hs => bound x hx s ⟨hs.1,hs.2.trans htop⟩)


-- claim: H8-t3-2@1
/-- Theorem 3.2 with quantifiers displaying the dependence of C.
For fixed order, coefficients, length and bounds for the two top
derivatives, the same C works for every horizon, data set and
smooth solution in that class, with no restriction on M or N. -/
theorem uniform_in_final_time (ha : 0 < α) (ha' : α < 1)
    (hp : 0 < p) (hL : 0 < L) (hA : 0 ≤ A) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (c φ : ℝ → ℝ) (f : Field) (J : Jet),
      Problem α p L T c φ f J → Smooth L T J →
      BoundOn L T A J.utt → BoundOn L T B J.uxxxx →
      ∀ M N : ℕ, 0 < M → 0 < N →
      (∃! V : Table M N, Scheme α p (L/M) (node (T/N)) c φ f V) ∧
      ∀ V : Table M N, Scheme α p (L/M) (node (T/N)) c φ f V →
        maximum (L/M) (node (T/N)) J.u V ≤ C * ((L/M)^2 + (T/N)^(2-α)) := by
  let K := timeCoefficient α A + p*(2*B)
  have hg := Gamma_pos_of_pos (sub_pos.mpr ha')
  have hα := sub_pos.mpr ha'
  have hA' : 0 ≤ timeCoefficient α A := by unfold timeCoefficient; positivity
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨1 + K*(L^2/(8*p)), by positivity, ?_⟩
  intro T c φ f J P H Ht Hx M N hM hN
  have S := H.with_space_bound P hB Hx
  have htime := H.with_time_bound P Ht hA
  have hτ := div_pos P.horizon (Nat.cast_pos.mpr hN)
  have ht := node_mono hτ
  have hc : ∀ i : Sites M, 0 ≤ c (point (L/M) i) :=
    fun i => P.nonnegative _ (position hM hL i)
  refine ⟨solvable ha ha' (node_zero _) ht hp hc, ?_⟩
  intro V HV
  let E := (L/M)^2 + (T/N)^(2-α)
  have hE : 0 ≤ E := add_nonneg (sq_nonneg _) (rpow_nonneg hτ.le _)
  have hres : ∀ n, 0 < n → n ≤ N → ∀ i ∈ inside M,
      |lineOp (weight α (node (T/N))) p (L/M) left right (fun j => c (point (L/M) j))
          (sample (L/M) (node (T/N)) J.u) n i -
        lineOp (weight α (node (T/N))) p (L/M) left right (fun j => c (point (L/M) j))
          (lift V) n i| ≤ K * E + weight α (node (T/N)) n 0 * 0 := by
    intro n hn hnN i hi
    rw [HV.equation n hn hnN i hi, mul_zero, add_zero]
    have hs := level (node_zero _) ht (node_end hN) hn hnN
    exact (P.consistency S hM hs hi (htime N hN n hn hnN _ (position hM hL i))).trans
      (combine hA' hB hp (sq_nonneg _) (rpow_nonneg hτ.le _))
  have b := comparison ha ha' (node_zero _) ht hp hL hM hc (mul_nonneg hK hE) le_rfl
    (P.initial_match hM (node_zero _) HV)
    (P.sides_match hM (node_zero _) ht (node_end hN) HV) hres
  refine (maximum_le b).trans ?_
  change K * E * (L^2/(8*p)) + 0 ≤ (1 + K*(L^2/(8*p))) * E
  linarith only [hE]

/-- At any given horizon the regularity bounds in the uniform
estimate follow from the smoothness of §3.1, without any extra
input. Bounds shared by several horizons give the same C by
the preceding theorem. -/
theorem smooth_error (P : Problem α p L T c φ f J) (H : Smooth L T J) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℕ, 0 < M → 0 < N →
      (∃! V : Table M N, Scheme α p (L/M) (node (T/N)) c φ f V) ∧
      ∀ V : Table M N, Scheme α p (L/M) (node (T/N)) c φ f V →
        maximum (L/M) (node (T/N)) J.u V ≤ C * ((L/M)^2 + (T/N)^(2-α)) := by
  obtain ⟨A, hA, Ht⟩ := H.ctt.bound P.length P.horizon
  obtain ⟨B, hB, Hx⟩ := H.cxxxx.bound P.length P.horizon
  obtain ⟨C,hC,U⟩ := uniform_in_final_time P.order P.order_lt P.diffusivity P.length hA hB
  exact ⟨C,hC,U T c φ f J P H Ht Hx⟩

#print axioms uniform_in_final_time
#print axioms smooth_error

end NonLocalLib.Application.H8Complete
