import Core15

/-! Count ordered pairs of sets A, B with every edge directed from A to B. -/
namespace Order15.Tournament
open Finset
open scoped Classical

variable {V : Type*} (T : Tournament V) {S : Finset V}

lemma incidence (S : Finset V) (j k : ℕ) :
    ∑ A ∈ S.powersetCard j, (T.common S A).card.choose k =
      ∑ B ∈ S.powersetCard k, (T.rev.common S B).card.choose j := by
  have row (U : Tournament V) (l : ℕ) (A : Finset V) :
      (U.common S A).card.choose l =
        ∑ B ∈ S.powersetCard l, if (∀ a ∈ A, ∀ b ∈ B, U.win a b) then 1 else 0 := by
    rw [← card_powersetCard, ← sum_filter, ← card_eq_sum_ones]
    congr 1
    ext B
    simp only [mem_powersetCard, mem_filter]
    constructor
    · rintro ⟨hs,hc⟩
      exact ⟨⟨fun b hb => (U.mem_common.mp (hs hb)).1,hc⟩,
        fun a ha b hb => (U.mem_common.mp (hs hb)).2 a ha⟩
    · rintro ⟨⟨hs,hc⟩,hw⟩
      exact ⟨fun b hb => U.mem_common.mpr ⟨hs hb,fun a ha => hw a ha b hb⟩,hc⟩
  simp_rw [row]
  rw [sum_comm]
  refine sum_congr rfl (fun B _ => sum_congr rfl (fun A _ => ?_))
  have he : (∀ a ∈ A, ∀ b ∈ B, T.win a b) ↔ (∀ b ∈ B, ∀ a ∈ A, T.rev.win b a) :=
    ⟨fun f b hb a ha => f a ha b hb, fun f a ha b hb => f b hb a ha⟩
  exact if_congr he rfl rfl

lemma pair_card (h : T.avoid S 5) (s : S.card = 15)
    {P : Finset V} (hp : P ∈ S.powersetCard 2) : (T.common S P).card = 3 := by
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hp
  obtain ⟨a,b,ne,rfl⟩ := card_eq_two.mp hc
  have he : T.common S {a,b} = T.out (T.out S a) b := by
    ext z
    simp [and_assoc]
  rw [he]
  exact T.shared15 h s (hs (by simp)) (hs (by simp)) ne

/-- A triple which beats two vertices cannot itself be transitive. -/
lemma forced_cycle (h : T.avoid S 5) {A : Finset V} (ha : A ⊆ S)
    (hk : 2 ≤ (T.common S A).card) : T.avoid A 3 := by
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (T.common S A).card by omega)
  obtain ⟨y,hy,ne⟩ := exists_mem_ne (show 1 < (T.common S A).card by omega) x
  have aux : ∀ p ∈ T.common S A, ∀ q ∈ T.common S A, T.win p q → T.avoid A 3 := by
    intro p hp q hq w l hl hw
    obtain ⟨hps,hpa⟩ := T.mem_common.mp hp
    obtain ⟨hqs,hqa⟩ := T.mem_common.mp hq
    have val := h (l ++ [p,q]) (by
      intro z hz
      rcases List.mem_append.mp hz with hz|hz
      · exact ha (hl z hz)
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl <;> assumption)
      (List.pairwise_append.mpr ⟨hw,by simp [w], by
        intro a ha' z hz
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
        rcases hz with rfl|rfl
        · exact hpa a (hl _ ha')
        · exact hqa a (hl _ ha')⟩)
    simp only [List.length_append,List.length_cons,List.length_nil] at val
    omega
  rcases T.total ne with w|w
  · exact aux y hy x hx w
  · exact aux x hx y hy w

lemma cycle_sum (h : T.avoid S 5) {k : ℕ} (hk : 2 ≤ k) :
    ∑ A ∈ T.cycles S, (T.common S A).card.choose k =
      ∑ A ∈ S.powersetCard 3, (T.common S A).card.choose k := by
  unfold cycles
  rw [sum_filter]
  refine sum_congr rfl (fun A ha => ?_)
  split
  · rfl
  · rename_i hn
    have hc : ¬ 2 ≤ (T.common S A).card :=
      fun hc => hn (T.forced_cycle h (mem_powersetCard.mp ha).1 hc)
    exact (Nat.choose_eq_zero_of_lt (by omega : (T.common S A).card < k)).symm

lemma pair_sum (h : T.avoid S 5) (s : S.card = 15) :
    ∑ A ∈ T.cycles S, (T.common S A).card.choose 2 = 105 := by
  rw [T.cycle_sum h le_rfl,T.incidence]
  calc
    _ = ∑ _ ∈ S.powersetCard 2, (1 : ℕ) := by
      refine sum_congr rfl (fun P hp => ?_)
      rw [T.rev.pair_card (T.dual h) s hp, Nat.choose_self]
    _ = 105 := by rw [sum_const, card_powersetCard,s]; decide

lemma cycles_rev (S : Finset V) : T.rev.cycles S = T.cycles S := by
  ext A
  rw [mem_cycles,mem_cycles]
  exact and_congr_right (fun _ => ⟨fun v => T.rev.dual v,fun v => T.dual v⟩)

lemma matching (h : T.avoid S 5) :
    ∑ A ∈ T.cycles S, (T.common S A).card.choose 3 =
      ∑ A ∈ T.cycles S, (T.rev.common S A).card.choose 3 := by
  rw [T.cycle_sum h (by decide), T.incidence]
  have aux := T.rev.cycle_sum (k:=3) (T.dual h) (by decide)
  rw [T.cycles_rev] at aux
  exact aux.symm

lemma numeric {d e : ℕ} (ds : d + e = 3) :
    d.choose 2 + e.choose 2 =
      1 + (d.choose 3 + e.choose 3) + (d.choose 3 + e.choose 3) := by
  have opts : (d=0 ∧ e=3) ∨ (d=1 ∧ e=2) ∨ (d=2 ∧ e=1) ∨ (d=3 ∧ e=0) := by omega
  rcases opts with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

lemma smul_eq_mul_compat (n : ℕ) : n • (1:ℕ) = n := by simp

lemma parity (h : T.avoid S 5) (s : S.card = 15)
    (cc : (T.cycles S).card = 140)
    (localCount : ∀ A ∈ T.cycles S, (T.common S A).card + (T.rev.common S A).card = 3) :
    False := by
  have eq := sum_congr (s₁:=T.cycles S) rfl (fun a ha => numeric (localCount a ha))
  have revSum := T.rev.pair_sum (T.dual h) s
  rw [T.cycles_rev] at revSum
  simp only [sum_add_distrib,sum_const,smul_eq_mul_compat,cc,T.pair_sum h s,
    revSum,T.matching h] at eq
  omega

end Order15.Tournament
