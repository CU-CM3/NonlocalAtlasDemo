module

public import NonLocalLib.Kernel.SliceBalance
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! # Compactness of a bounded list of weighted cracks -/

@[expose] public section
noncomputable section
namespace NonLocalLib.Kernel.SliceLimit
open MeasureTheory Filter Topology Set Finset

open scoped ENNReal RealInnerProductSpace
variable {A B : ℝ}
variable {f : ℝ → ℝ} {a b ε M h : ℝ} {D : Set ℝ} {u v : ℝ → ℝ}
variable {z : ℕ → ℝ → ℝ} {s : ℕ → ℝ} {L : ℝ}
variable (q : Test D)
variable (Y : Packet D f u M A B L a b ε) {K : ℝ}

theorem constant_card (c : ℕ → ℕ) {C : ℝ} (hc : ∀ n, (c n:ℝ) ≤ C) :
    ∃ (m : ℕ) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ n, c (φ n) = m := by
  have h (n : ℕ) : c n ∈ Set.Icc 0 ⌈C⌉₊ := by
    exact ⟨Nat.zero_le _,by exact_mod_cast (hc n).trans (Nat.le_ceil C)⟩
  obtain ⟨m,_,φ,hφ,ht⟩ := isCompact_Icc.tendsto_subseq h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (show ∀ᶠ j in 𝓝 m, j = m by simp))
  exact ⟨m,fun n => φ (n+N),fun _ _ h => hφ (Nat.add_lt_add_right h N),fun n => hN _ (Nat.le_add_left N n)⟩

theorem Packet.list {m : ℕ} (h : Y.J.card = m) :
    ∃ p : (Fin m → ℝ) × (Fin m → ℝ),
      p ∈ Set.Icc (fun _ => A) (fun _ => B+1) ×ˢ Set.Icc (fun _ => -(2*M)) (fun _ => 2*M) ∧
      ∀ q : Test D, Y.jumps q = ∑ i, p.2 i * q.φ (p.1 i) := by
  let r := (Y.J.equivFinOfCardEq h).symm
  let t := fun i : Y.J => Y.W.P.t (i.val+1)
  let d := fun i : Y.J => Y.W.d i
  have ht (i : Y.J) : t i ≤ B+1 :=
    (Y.W.P.bounded i (mem_range.mp (Y.indices i.property))).trans Y.W.P.end_le
  refine ⟨(t ∘ r,d ∘ r),⟨⟨fun _ => Y.W.P.left _,fun _ => ht _⟩,
    ⟨fun i => (abs_le.mp (Y.W.bound (r i))).1,fun i => (abs_le.mp (Y.W.bound (r i))).2⟩⟩,?_⟩
  intro q
  unfold jumps
  rw [Finset.sum_subtype (F := (inferInstance : Fintype ↥Y.J)) Y.J (fun _ => Iff.rfl)]
  exact (r.sum_comp fun i => d i * q.φ (t i)).symm

variable {e : ℕ → ℝ}

theorem extract_atoms (V : ∀ n, Packet D f u M A B L a b (e n))
    {C : ℝ} (hc : ∀ n, ((V n).J.card:ℝ) ≤ C) :
    ∃ (m : ℕ) (φ : ℕ → ℕ) (x d : Fin m → ℝ), StrictMono φ ∧
      (∀ n, (V (φ n)).J.card = m) ∧ ∀ q : Test D,
      Tendsto (fun n => (V (φ n)).jumps q) atTop (𝓝 (∑ i, d i * q.φ (x i))) := by
  obtain ⟨m,ψ,hψ,hm⟩ := constant_card _ hc
  choose p hp ht using fun n => (V (ψ n)).list (hm n)
  obtain ⟨⟨x,d⟩,_,χ,hχ,hl⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hp
  refine ⟨m,ψ ∘ χ,x,d,hψ.comp hχ,fun n => hm (χ n),fun q => ?_⟩
  simp only [Function.comp_apply,ht]
  exact tendsto_finsetSum _ fun i _ =>
    (tendsto_pi_nhds.mp hl.snd_nhds i).mul ((q.cont.tendsto (x i)).comp (tendsto_pi_nhds.mp hl.fst_nhds i))

#print axioms constant_card
#print axioms Packet.list
#print axioms extract_atoms
end NonLocalLib.Kernel.SliceLimit
