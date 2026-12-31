import Core15

/-! Inclusion-exclusion for a cyclic triple in a tournament of order 15. -/

namespace Order15.Tournament
open Finset
open scoped Classical
variable {V : Type*} (T : Tournament V) {S : Finset V}

/-- The three out-neighbourhoods have size seven, their pairwise intersections have
size three, and the vertices outside their union are the common predecessors. -/
lemma commonSum {A : Finset V} (h : T.avoid S 5) (s : S.card = 15)
    (ha : A ∈ T.cycles S) :
    (T.common S A).card + (T.rev.common S A).card = 3 := by
  obtain ⟨⟨sub, sz⟩, cy⟩ := T.mem_cycles.mp ha
  have incoming : ∀ v ∈ A, ∃ w ∈ A, T.win w v := by
    intro v hv
    have d := T.rev.degree (k:=1) (T.dual cy) (by omega) hv
    obtain ⟨w,hw⟩ := card_pos.mp (show 0 < (T.rev.out A v).card by omega)
    exact ⟨w,T.rev.mem.mp hw⟩
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := card_eq_three.mp sz
  have aS : a ∈ S := sub (by simp)
  have bS : b ∈ S := sub (by simp)
  have cS : c ∈ S := sub (by simp)
  let X := T.out S a
  let Y := T.out S b
  let Z := T.out S c
  let P := T.rev.common S {a,b,c}
  have D : Disjoint (X ∪ Y ∪ Z) P := by
    refine disjoint_left.mpr ?_
    intro v hv hp
    have H := (T.rev.mem_common.mp hp).2
    rcases mem_union.mp hv with hh|hh
    · rcases mem_union.mp hh with hh|hh
      · exact T.asym (T.mem.mp hh).2 (H a (by simp))
      · exact T.asym (T.mem.mp hh).2 (H b (by simp))
    · exact T.asym (T.mem.mp hh).2 (H c (by simp))
  have U : (X ∪ Y ∪ Z) ∪ P = S := by
    ext v
    constructor
    · intro hv
      rcases mem_union.mp hv with hv|hv
      · rcases mem_union.mp hv with hv|hv
        · rcases mem_union.mp hv with hv|hv
          · exact T.con hv
          · exact T.con hv
        · exact T.con hv
      · exact (T.rev.mem_common.mp hv).1
    · intro hv
      apply mem_union.mpr
      by_cases un : v ∈ X ∪ Y ∪ Z
      · exact Or.inl un
      have no : ∀ w ∈ ({a,b,c} : Finset V), ¬ T.win w v := by
        intro w hw ww
        apply un
        simp only [X,Y,Z,mem_union,mem]
        simp only [mem_insert,mem_singleton] at hw
        rcases hw with rfl|rfl|rfl <;> simp [hv,ww]
      refine Or.inr (T.rev.mem_common.mpr ⟨hv,?_⟩)
      intro w hw
      have ne : v ≠ w := by
        rintro rfl
        obtain ⟨u,hu,wu⟩ := incoming v hw
        exact no u hu wu
      exact (T.total ne).resolve_right (no w hw)
  have cover := card_union_of_disjoint D
  rw [U,s] at cover
  have dX : X.card+1=8 := T.degree (k:=3) h (by omega) aS
  have dY : Y.card+1=8 := T.degree (k:=3) h (by omega) bS
  have dZ : Z.card+1=8 := T.degree (k:=3) h (by omega) cS
  have pair : ∀ x y : V, x ∈ S → y ∈ S → x ≠ y → (T.out S x ∩ T.out S y).card = 3 := by
    intro x y hx hy hn
    have e : T.out S x ∩ T.out S y = T.out (T.out S x) y := by
      ext; simp only [mem_inter,mem]; tauto
    rw [e]
    exact T.shared15 h s hx hy hn
  have dXY : (X ∩ Y).card = 3 := pair a b aS bS ab
  have dXZ : (X ∩ Z).card = 3 := pair a c aS cS ac
  have dYZ : (Y ∩ Z).card = 3 := pair b c bS cS bc
  have e : (X ∩ Z) ∩ (Y ∩ Z) = T.common S {a,b,c} := by
    ext; simp [X,Y,Z]; tauto
  have u₁ := card_union_add_card_inter X Y
  have u₂ := card_union_add_card_inter (X ∪ Y) Z
  rw [union_inter_distrib_right] at u₂
  have u₃ := card_union_add_card_inter (X ∩ Z) (Y ∩ Z)
  rw [e] at u₃
  change _ + P.card = 3
  omega
end Order15.Tournament
