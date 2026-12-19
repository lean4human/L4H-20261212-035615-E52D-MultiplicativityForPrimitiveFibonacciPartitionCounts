import GapRepresentation

namespace FibonacciMultiplicativity
open LucasFarey

theorem fold_index_ge (gs : List ℕ) (s : ℕ×ℕ) : s.1 ≤ (gs.foldl advance s).1 := by
  induction gs generalizing s with
  | nil => exact le_rfl
  | cons g gs ih =>
    exact (Nat.le_add_right s.1 g).trans (ih (advance s g))

theorem fold_value_positive (gs : List ℕ) (s : ℕ×ℕ) (hs : 0< s.2) :
    0<(gs.foldl advance s).2 := by
  induction gs generalizing s with
  | nil => exact hs
  | cons g gs ih =>
    apply ih
    unfold advance
    omega

theorem first_one_reduce (gs : List ℕ) (s : ℕ×ℕ) (hr : RangeAt s.1 s.2)
    (hF : F s.2=1) (hH : H s.1 s.2=0) (hg : goodGaps gs) :
    F (gs.foldl advance s).2=1 ∨
      ∃ m, 0< m ∧ m<(gs.foldl advance s).2 ∧ F m=F (gs.foldl advance s).2 := by
  induction gs generalizing s with
  | nil => exact Or.inl hF
  | cons g gs ih =>
    have hhead := hg g (by simp)
    have htail : goodGaps gs := fun a ha => hg a (by simp [ha])
    have hnext := advance_range hr hhead
    by_cases h2 : g=2
    · subst g
      have h := F_gap_even s.1 1 s.2 hr.1 (by decide) hr.2.1 hr.2.2
      simp only [Nat.mul_one,one_mul,Nat.sub_self,zero_mul,hF,hH,add_zero] at h
      apply ih (advance s 2) hnext
      · simpa only [advance,Nat.add_comm s.2] using h.1
      · simpa only [advance,Nat.add_comm s.2] using h.2
      · exact htail
    · have hg3 : 3≤ g := by omega
      let a := g/2
      let j := 2*a-1+2*(g%2)
      have hj : 3≤ j := by dsimp [j,a]; omega
      have hjg : j≤ g := by dsimp [j,a]; omega
      have hjs := single_count j (by omega)
      have hjcount : (j+1)/2=a+g%2 := by dsimp [j,a]; omega
      rw [hjcount] at hjs
      have hc : sameCounts (j,f j) (advance s g) := by
        by_cases he : g%2=0
        · have he' : g=2*a := by dsimp [a]; omega
          have h := F_gap_even s.1 a s.2 hr.1 (by dsimp [a]; omega) hr.2.1 hr.2.2
          simp only [hF,hH,Nat.mul_one,add_zero] at h
          unfold sameCounts advance
          dsimp
          rw [show g=2*a from he',Nat.add_comm s.2,h.1,h.2,hjs.1,hjs.2,he,add_zero]
          exact ⟨rfl,rfl⟩
        · have hmod : g%2=1 := by omega
          have he' : g=2*a+1 := by dsimp [a]; omega
          have h := F_gap_odd s.1 a s.2 hr.1 (by dsimp [a]; omega) hr.2.1 hr.2.2
          simp only [hF,Nat.mul_one] at h
          unfold sameCounts advance
          dsimp
          rw [show g=2*a+1 from he',← Nat.add_assoc,Nat.add_comm s.2,h.1,h.2,hjs.1,hjs.2,hmod]
          simp
      have hjsrange := start_range j (by omega)
      have hsame := fold_same gs hjsrange hnext hc htail
      have hlt : (j,f j).1 ≤ (advance s g).1 := by
        change j≤ s.1+g
        omega
      have hval : (j,f j).2 < (advance s g).2 := by
        change f j< s.2+f (s.1+g)
        have hs := hr.1
        have hf := f_strict (show 1≤ j by omega) (show j< s.1+g by omega)
        omega
      exact Or.inr ⟨(gs.foldl advance (j,f j)).2,
        fold_value_positive gs _ (f_positive j),fold_value_lt gs hlt hval,hsame.1⟩

theorem even_first_reduce (j : ℕ) (gs : List ℕ) (hj : 1≤ j) (he : j%2=0)
    (hg : goodGaps gs) :
    ∃ m, 0< m ∧ m<(gapState j gs).2 ∧ F m=F (gapState j gs).2 := by
  have hj' : 1≤ j-1 := by omega
  have hc := single_count j hj
  have hc' := single_count (j-1) hj'
  have hdiv : (j-1+1)/2=(j+1)/2 := by omega
  rw [hdiv] at hc'
  have hsame : sameCounts (j-1,f (j-1)) (j,f j) := by
    unfold sameCounts
    dsimp
    rw [hc.1,hc.2,hc'.1,hc'.2]
    exact ⟨rfl,rfl⟩
  refine ⟨(gapState (j-1) gs).2,fold_value_positive gs _ (f_positive _),?_,?_⟩
  · exact fold_value_lt gs (s:=(j-1,f (j-1))) (t:=(j,f j))
      (by dsimp; omega) (f_strict hj' (by omega))
  · exact (fold_same gs (start_range _ hj') (start_range _ hj) hsame hg).1

theorem normalized_representation (k n : ℕ) (hk : 2≤ k) (hn : isLeastSolution k n) :
    ∃ j gs, 3≤ j ∧ j%2=1 ∧ goodGaps gs ∧ (gapState j gs).2=n := by
  obtain ⟨j,gs,hj,hg,he⟩ := gap_representation n hn.1
  have hcount : F n=k := (partitionCount_eq_F n).symm.trans hn.2.1
  have impossible (m : ℕ) (hm : 0< m) (hml : m<(gapState j gs).2)
      (hc : F m=F (gapState j gs).2) : False := by
    rw [he,hcount] at hc
    rw [he] at hml
    have hcm := (partitionCount_eq_F m).trans hc
    exact (Nat.not_lt_of_ge (hn.2.2 m hm hcm)) hml
  by_cases hpar : j%2=0
  · obtain ⟨m,hm,hml,hc⟩ := even_first_reduce j gs hj hpar hg
    exact (impossible m hm hml hc).elim
  · by_cases hlow : j=1
    · subst j
      have hsingle := single_count 1 (by decide)
      obtain hall | ⟨m,hm,hml,hc⟩ :=
        first_one_reduce gs (1,f 1) (start_range 1 (by decide)) hsingle.1 hsingle.2 hg
      · change F (gapState 1 gs).2=1 at hall
        rw [he,hcount] at hall
        omega
      · exact (impossible m hm hml hc).elim
    · exact ⟨j,gs,by omega,by omega,hg,he⟩


end FibonacciMultiplicativity
