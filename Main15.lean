import Incidence
import Local15
import Counting
import Mathlib.Data.Nat.Log

namespace Order15
open Finset
namespace Tournament

variable {V : Type*} (T : Tournament V) {S : Finset V}

/-- The parity obstruction closes the proof at order 15. -/
theorem impossible15 (h : T.avoid S 5) (s : S.card = 15) : False :=
  T.parity h s (T.countCycles h s) (fun _ ha => T.commonSum h s ha)

/-- A bound valid at every higher order, by adjoining a source or sink. -/
theorem upper_bound (r : ℕ) (h : T.avoid S (5 + r)) :
    S.card < 15 * 2 ^ r := by
  induction r generalizing T S with
  | zero =>
    simp only [pow_zero, mul_one]
    by_contra! hle
    obtain ⟨A,sub,sz⟩ := exists_subset_card_eq hle
    exact T.impossible15 (S:=A) (fun l hl => h l (fun x hx => sub (hl x hx))) sz
  | succ r ih =>
    rw [pow_succ, ← Nat.mul_assoc]
    rcases S.eq_empty_or_nonempty with e|⟨x,hx⟩
    · rw [e,card_empty]
      exact Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (by decide)
    have lo := ih T (T.step h hx)
    have hi := ih T.rev (T.rev.step (T.dual h) hx)
    have eq := T.split hx
    omega

/-- A transitive k-set in its unique increasing order. -/
def contains (k : ℕ) : Prop :=
  ∃ f : Fin k ↪ V, ∀ i j, i < j → T.win (f i) (f j)

lemma contains_iff [Fintype V] {k : ℕ} :
    T.contains k ↔ ¬ T.avoid univ k := by
  constructor
  · rintro ⟨f,w⟩ ha
    have h := ha (List.ofFn f) (fun x _ => mem_univ x) (by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      simp only [List.getElem_ofFn]
      exact w _ _ hij)
    simp at h
  · intro h
    unfold avoid at h
    push Not at h
    obtain ⟨l,_,pw,ge⟩ := h
    let g (i : Fin k) := l.get (Fin.castLE ge i)
    have win : ∀ i j, i < j → T.win (g i) (g j) := fun i j hij =>
      List.pairwise_iff_get.mp pw (Fin.castLE ge i) (Fin.castLE ge j) hij
    have inj : Function.Injective g := by
      intro i j eq
      rcases lt_trichotomy i j with lt|eq'|gt
      · exact False.elim (T.loop (eq ▸ win i j lt : T.win (g j) (g j)))
      · exact eq'
      · exact False.elim (T.loop (eq ▸ win j i gt : T.win (g j) (g j)))
    exact ⟨⟨g,inj⟩,win⟩

end Tournament

def forces (n k : ℕ) : Prop := ∀ T : Tournament (Fin n), T.contains k

def isMaximum (n k : ℕ) : Prop :=
  forces n k ∧ ∀ m : ℕ, forces n m → m ≤ k

theorem force_family (r n : ℕ) (hn : 15 * 2^r ≤ n) : forces n (5+r) := by
  intro T
  rw [T.contains_iff]
  intro h
  have h' := T.upper_bound r h
  rw [card_univ,Fintype.card_fin] at h'
  omega

theorem force_fifteen : forces 15 5 := force_family 0 15 (by decide)

/-- All of the original proposed witnesses with k ≥ 5 are impossible. -/
theorem all_large (k : ℕ) (hk : 5 ≤ k) : forces (2^(k-1)-1) k := by
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le hk
  apply force_family
  rw [show 5+r-1=4+r by omega,pow_add]
  have p : 0 < 2^r := Nat.pow_pos (by decide)
  omega

theorem historical_disproof :
    ¬ (∀ k : ℕ, 0 < k → ∃ T : Tournament (Fin (2^(k-1)-1)), ¬ T.contains k) := by
  intro h
  obtain ⟨T,hT⟩ := h 5 (by decide)
  exact hT (force_fifteen T)

theorem log_formula_false :
    ¬ (∀ n : ℕ, 0 < n → isMaximum n (Nat.log 2 n + 1)) := by
  intro h
  have h' := (h 15 (by decide)).2 5 force_fifteen
  exact (by decide : ¬ 5 ≤ Nat.log 2 15 + 1) h'

end Order15
