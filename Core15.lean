import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
A list has transitive order when every earlier vertex beats every later one.
This rules out repetitions since tournaments have no loops.
Independent proof exercise by ChatGPT for Yuqi Meng.
-/
namespace Order15
open Finset
open scoped Classical

structure Tournament (V : Type*) where
  win : V → V → Prop
  asym : ∀ {x y}, win x y → ¬ win y x
  total : ∀ {x y}, x ≠ y → win x y ∨ win y x

namespace Tournament
variable {V : Type*} (T : Tournament V)

def avoid (S : Finset V) (k : ℕ) : Prop :=
  ∀ l : List V, (∀ x ∈ l, x ∈ S) → l.Pairwise T.win → l.length < k

def rev : Tournament V where
  win x y := T.win y x
  asym h := T.asym h
  total h := T.total (Ne.symm h)

lemma dual {S : Finset V} {k : ℕ} (h : T.avoid S k) : T.rev.avoid S k := by
  intro l hl hp
  have h' := h l.reverse (fun x hx => hl x (List.mem_reverse.mp hx)) (List.pairwise_reverse.mpr hp)
  simpa using h'

noncomputable def out (S : Finset V) (x : V) := S.filter (T.win x)

lemma loop {x : V} : ¬ T.win x x := fun h => T.asym h h

@[simp] lemma mem {S : Finset V} {x z : V} : z ∈ T.out S x ↔ z ∈ S ∧ T.win x z :=
  Finset.mem_filter

lemma con {S : Finset V} {x : V} : T.out S x ⊆ S := fun _ h => (T.mem.mp h).1

lemma step {S : Finset V} {x : V} {k : ℕ} (h : T.avoid S (k+1)) (hx : x ∈ S) :
    T.avoid (T.out S x) k := by
  intro l hl hp
  have f := h (x::l) (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hx
    · exact T.con (hl y hy))
    (List.pairwise_cons.mpr ⟨fun y hy => (T.mem.mp (hl y hy)).2,hp⟩)
  simpa using f

lemma split {S : Finset V} {x : V} (hx : x ∈ S) :
    (T.out S x).card + (T.rev.out S x).card + 1 = S.card := by
  classical
  have dis : Disjoint (T.out S x) (T.rev.out S x) := by
    exact disjoint_left.mpr (fun _ a b => T.asym (T.mem.mp a).2 (T.rev.mem.mp b).2)
  have eq : T.out S x ∪ T.rev.out S x = S.erase x := by
    ext y
    simp only [mem_union,mem,mem_erase]
    constructor
    · rintro (⟨h,h'⟩|⟨h,h'⟩)
      · exact ⟨by rintro rfl; exact T.loop h',h⟩
      · exact ⟨by rintro rfl; exact T.rev.loop h',h⟩
    · rintro ⟨hne,hy⟩
      rcases T.total hne with a|a
      · exact Or.inr ⟨hy,a⟩
      · exact Or.inl ⟨hy,a⟩
  rw [← card_union_of_disjoint dis,eq,card_erase_add_one hx]

lemma bound {S : Finset V} {k : ℕ} (h : T.avoid S (k+1)) : S.card < 2^k := by
  induction k generalizing S T with
  | zero =>
    by_contra! hh
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by simpa using hh)
    have f := h [x] (by simpa using hx) (by simp)
    simp at f
  | succ k ih =>
    rw [pow_succ]
    rcases S.eq_empty_or_nonempty with e|⟨x,hx⟩
    · rw [e,card_empty]; exact Nat.mul_pos (by exact Nat.pow_pos (by decide)) (by decide)
    have lo := ih T (T.step h hx)
    have hi := ih T.rev (T.rev.step (T.dual h) hx)
    have sp := T.split hx
    omega

lemma degree {S : Finset V} {k : ℕ} {x : V} (h : T.avoid S (k+1+1))
    (sz : S.card+1=2^(k+1)) (hx : x ∈ S) : (T.out S x).card+1=2^k := by
  have lo := T.bound (T.step h hx)
  have hi := T.rev.bound (T.rev.step (T.dual h) hx)
  have sp := T.split hx
  rw [pow_succ] at sz
  omega

lemma shared {S : Finset V} {k : ℕ} {x y : V} (h : T.avoid S (k+2+1))
    (sz : S.card+1=2^(k+2)) (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    (T.out (T.out S x) y).card+1=2^k := by
  rcases T.total ne with w|w
  · exact T.degree (T.step h hx) (T.degree h sz hx) (T.mem.mpr ⟨hy,w⟩)
  · have eq : T.out (T.out S x) y = T.out (T.out S y) x := by
      ext; simp only [mem,and_assoc,and_left_comm,and_comm]
    rw [eq]
    exact T.degree (T.step h hy) (T.degree h sz hy) (T.mem.mpr ⟨hx,w⟩)

variable {S : Finset V}

lemma shared15 {x y : V} (h : T.avoid S 5) (s : S.card=15)
    (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y) :
    (T.out (T.out S x) y).card=3 := by
  have := T.shared (k:=2) h (by omega) hx hy ne
  omega

lemma two {A : Finset V} (sz : A.card=3) : ∃ a ∈ A, ∃ b ∈ A, a ≠ b := by
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨b,hb,e⟩ := exists_mem_ne (show 1 < A.card by omega) a
  exact ⟨a,ha,b,hb,e.symm⟩

noncomputable def cycles (S : Finset V) :=
  (S.powersetCard 3).filter (fun A => T.avoid A 3)

/-- The vertices beaten by every member of A. -/
noncomputable def common (S A : Finset V) :=
  S.filter (fun x => ∀ a ∈ A, T.win a x)

@[simp] lemma mem_common {A : Finset V} {x : V} :
    x ∈ T.common S A ↔ x ∈ S ∧ ∀ a ∈ A, T.win a x := mem_filter

@[simp] lemma mem_cycles {A : Finset V} :
    A ∈ T.cycles S ↔ (A ⊆ S ∧ A.card = 3) ∧ T.avoid A 3 := by
  simp only [cycles, mem_filter, mem_powersetCard]

end Tournament
end Order15
