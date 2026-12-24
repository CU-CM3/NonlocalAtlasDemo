module

public import NonLocalLib.Application.H8CompleteProblem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# H8 · The uniform-grid convergence theorem

Stynes, O'Riordan and Gracia, SIAM J. Numer. Anal. 55 (2017),
1057–1079, DOI 10.1137/16M1082329. Theorem 3.2, (3.5),
printed p. 1064, PDF p. 8. Source SHA-256
e091c631bf33a97355c7fab0325396d4bcb99eab13826eafc352742c0b84620f.

For a pointwise solution of (1.1) with the smoothness in §3.1,
prove existence and uniqueness for (3.2) and the maximum error
estimate for every pair of positive grid sizes. The continuous
solution is given. The regularity theory of §2 and the singular
initial layer of §5 are separate questions.
-/

@[expose] public section
noncomputable section
namespace NonLocalLib.Application.H8Complete
open NonLocalLib.Kernel.CaputoCell NonLocalLib.Kernel.L1Formula NonLocalLib.Kernel.MemoryStep
open NonLocalLib.Application.H8 Real Set

/-- The smoothness in §3.1 on the closed cylinder. Each partial
derivative is a continuous extension of the interior derivative
in its coordinate. No derivatives across an endpoint are required. -/
structure Smooth (L T : ℝ) (J : Jet) : Prop where
  cx : onBox L T J.ux
  cxx : onBox L T J.uxx
  cxxx : onBox L T J.uxxx
  cxxxx : onBox L T J.uxxxx
  ct : onBox L T J.ut
  ctt : onBox L T J.utt
  dx : ∀ s ∈ Icc 0 T, ∀ x ∈ Ioo 0 L, HasDerivAt (J.u · s) (J.ux x s) x
  dxx : ∀ s ∈ Icc 0 T, ∀ x ∈ Ioo 0 L, HasDerivAt (J.ux · s) (J.uxx x s) x
  dxxx : ∀ s ∈ Icc 0 T, ∀ x ∈ Ioo 0 L, HasDerivAt (J.uxx · s) (J.uxxx x s) x
  dxxxx : ∀ s ∈ Icc 0 T, ∀ x ∈ Ioo 0 L, HasDerivAt (J.uxxx · s) (J.uxxxx x s) x
  dt : ∀ x ∈ Icc 0 L, ∀ s ∈ Ioo 0 T, HasDerivAt (J.u x) (J.ut x s) s
  dtt : ∀ x ∈ Icc 0 L, ∀ s ∈ Ioo 0 T, HasDerivAt (J.ut x) (J.utt x s) s

variable {M N n : ℕ} {α p L T A B : ℝ} {c φ : ℝ → ℝ} {f : Field} {J : Jet}

theorem Smooth.spatial (H : Smooth L T J) (P : Problem α p L T c φ f J) :
    ∃ B, Spatial L T B J := by
  obtain ⟨B, hB, bound⟩ := H.cxxxx.bound P.length P.horizon
  have mem {s : ℝ} (hs : s ∈ Ioc 0 T) : s ∈ Icc 0 T := ⟨hs.1.le,hs.2⟩
  exact ⟨B, hB,
    fun _ hs => ⟨P.value.in_space (mem hs), H.cx.in_space (mem hs), H.dx _ (mem hs)⟩,
    fun _ hs => ⟨H.cx.in_space (mem hs), H.cxx.in_space (mem hs), H.dxx _ (mem hs)⟩,
    fun _ hs => ⟨H.cxx.in_space (mem hs), H.cxxx.in_space (mem hs), H.dxxx _ (mem hs)⟩,
    fun _ hs => H.dxxxx _ (mem hs),
    fun _ hs _ hx => bound _ ⟨hx.1.le,hx.2.le⟩ _ (mem hs)⟩

/-- A single constant controls the normalized temporal residual
over all positions and all positive grid levels. -/
theorem Smooth.temporal (H : Smooth L T J) (P : Problem α p L T c φ f J) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ N : ℕ, 0 < N → ∀ n, 0 < n → n ≤ N → ∀ x ∈ Icc 0 L,
      |difference (weight α (node (T/N)) n) (fun k => J.u x (node (T/N) k)) n -
        caputo α (node (T/N) n) (J.ut x)| ≤ A * (T/N)^(2-α) := by
  obtain ⟨K, hK, bound⟩ := H.ctt.bound P.length P.horizon
  have hg := Gamma_pos_of_pos (sub_pos.mpr P.order_lt)
  have hα := sub_pos.mpr P.order_lt
  refine ⟨K * (1+(1-α)⁻¹) / Gamma (1-α), by positivity, ?_⟩
  intro N hN n hn hnN x hx
  have hτ := div_pos P.horizon (Nat.cast_pos.mpr hN)
  have htop := (level (node_zero _) (node_mono hτ) (node_end hN) hn hnN).2
  have hu : Slice (J.u x) (J.ut x) 0 T :=
    ⟨P.value.in_time hx, H.ct.in_time hx, H.dt x hx⟩
  have hv : Slice (J.ut x) (J.utt x) 0 T :=
    ⟨H.ct.in_time hx, H.ctt.in_time hx, H.dtt x hx⟩
  exact time_error P.order P.order_lt hτ hn hK (hu.subinterval le_rfl htop)
    (hv.subinterval le_rfl htop) (fun s hs => bound x hx s ⟨hs.1,hs.2.trans htop⟩)

/-- Combine spatial and temporal orders without a mesh ratio restriction. -/
theorem combine (ha : 0 ≤ A) (hb : 0 ≤ B) (hp : 0 < p) {r q : ℝ}
    (hr : 0 ≤ r) (hq : 0 ≤ q) :
    A*q + p*(2*B*r) ≤ (A+p*(2*B))*(r+q) := by
  linarith [mul_nonneg ha hr, mul_nonneg (mul_nonneg hp.le
    (show 0 ≤ 2*B by positivity)) hq]

-- claim: H8-t3-2@1
/-- Theorem 3.2 (3.5). The scalar C is chosen before M,N.
The maximum ranges over both boundary points and every time,
including n=0. Neither truncation nor a stability estimate is an
input. Both are proved from (1.1) and the smoothness in §3.1. -/
theorem uniform_convergence (P : Problem α p L T c φ f J) (H : Smooth L T J) :
    ∃ C : ℝ, 0 < C ∧ ∀ M N : ℕ, 0 < M → 0 < N →
      (∃! V : Table M N, Scheme α p (L/M) (node (T/N)) c φ f V) ∧
      ∀ V : Table M N, Scheme α p (L/M) (node (T/N)) c φ f V →
        maximum (L/M) (node (T/N)) J.u V ≤ C * ((L/M)^2 + (T/N)^(2-α)) := by
  obtain ⟨B,S⟩ := H.spatial P
  obtain ⟨A,hA,htime⟩ := H.temporal P
  let K := A + p*(2*B)
  have hp := P.diffusivity
  have hT := P.horizon
  have hB := S.nonneg
  have hg := gain_pos P.order_lt
  have hK : 0 ≤ K := by unfold K; positivity
  refine ⟨1 + gain α * T^α * K, by positivity, ?_⟩
  intro M N hM hN
  have hτ := div_pos hT (Nat.cast_pos.mpr hN)
  have ht := node_mono hτ
  have hc : ∀ i : Sites M, 0 ≤ c (point (L/M) i) :=
    fun i => P.nonnegative _ (position hM P.length i)
  refine ⟨solvable P.order P.order_lt (node_zero _) ht hp hc, ?_⟩
  intro V HV
  have res : ∀ n, 0 < n → n ≤ N → ∀ i ∈ inside M,
      |lineOp (weight α (node (T/N))) p (L/M) left right (fun j => c (point (L/M) j))
          (sample (L/M) (node (T/N)) J.u) n i - sample (L/M) (node (T/N)) f n i| ≤
        K * ((L/M)^2 + (T/N)^(2-α)) := by
    intro n hn hnN i hi
    have hs := level (node_zero _) ht (node_end hN) hn hnN
    exact (P.consistency S hM hs hi (htime N hN n hn hnN _ (position hM P.length i))).trans
      (combine hA hB hp (sq_nonneg _) (rpow_nonneg hτ.le _))
  have b := H8Uniform.uniform_rate P.order P.order_lt (node_zero _)
    (fun _ _ hij _ => ht hij) (node_end hN) hT hp hc hK hτ
    (P.initial_match hM (node_zero _) HV)
    (P.sides_match hM (node_zero _) ht (node_end hN) HV) HV.equation res
  refine (maximum_le b).trans ?_
  linarith [sq_nonneg (L/M), rpow_nonneg hτ.le (2-α)]

#print axioms uniform_convergence

end NonLocalLib.Application.H8Complete
