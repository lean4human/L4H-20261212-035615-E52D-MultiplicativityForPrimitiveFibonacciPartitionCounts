import CountTransport

namespace FibonacciMultiplicativity
open LucasFarey

def advance (s : ℕ × ℕ) (g : ℕ) : ℕ × ℕ := (s.1+g,s.2+f (s.1+g))

def gapState (j : ℕ) (gs : List ℕ) : ℕ × ℕ := gs.foldl advance (j,f j)

def goodGaps (gs : List ℕ) : Prop := ∀ g∈gs, 2≤ g

def sameCounts (s t : ℕ×ℕ) : Prop := F s.2=F t.2 ∧ H s.1 s.2=H t.1 t.2

theorem advance_range {s : ℕ×ℕ} {g : ℕ} (hs : RangeAt s.1 s.2) (hg : 2≤ g) :
    RangeAt (advance s g).1 (advance s g).2 := by
  rcases s with ⟨j,n⟩
  have hm := f_monotone (show j+1≤ j+g-1 by omega)
  have hr := f_rec (j+g-1)
  rw [show j+g-1+2=j+g+1 by omega,show j+g-1+1=j+g by omega] at hr
  obtain ⟨hj,hl,hu⟩ := hs
  dsimp at hj hl hu
  unfold advance RangeAt
  dsimp
  exact ⟨by omega,by omega,by omega⟩

theorem fold_range (gs : List ℕ) (s : ℕ×ℕ) (hs : RangeAt s.1 s.2)
    (hg : goodGaps gs) : RangeAt (gs.foldl advance s).1 (gs.foldl advance s).2 := by
  induction gs generalizing s with
  | nil => exact hs
  | cons g gs ih =>
    exact ih _ (advance_range hs (hg g (by simp))) (fun g hg' => hg g (by simp [hg']))

theorem start_range (j : ℕ) (hj : 1≤ j) : RangeAt j (f j) :=
  ⟨hj,le_rfl,f_strict hj (by omega)⟩

theorem gapState_range {j : ℕ} (hj : 1≤ j) {gs : List ℕ} (hg : goodGaps gs) :
    RangeAt (gapState j gs).1 (gapState j gs).2 :=
  fold_range gs _ (start_range j hj) hg

theorem advance_same {s t : ℕ×ℕ} {g : ℕ} (hs : RangeAt s.1 s.2)
    (ht : RangeAt t.1 t.2) (h : sameCounts s t) (hg : 2≤ g) :
    sameCounts (advance s g) (advance t g) := by
  let a := g/2
  have ha : 1≤ a := by dsimp [a]; omega
  by_cases he : g%2=0
  · have hge : g=2*a := by dsimp [a]; omega
    rw [hge]
    have h₁ := F_gap_even s.1 a s.2 hs.1 ha hs.2.1 hs.2.2
    have h₂ := F_gap_even t.1 a t.2 ht.1 ha ht.2.1 ht.2.2
    change F (s.2+f (s.1+2*a))=F (t.2+f (t.1+2*a)) ∧
      H (s.1+2*a) (s.2+f (s.1+2*a))=H (t.1+2*a) (t.2+f (t.1+2*a))
    rw [Nat.add_comm s.2,Nat.add_comm t.2,h₁.1,h₂.1,h₁.2,h₂.2,h.1,h.2]
    exact ⟨rfl,rfl⟩
  · have hge : g=2*a+1 := by dsimp [a]; omega
    rw [hge]
    have h₁ := F_gap_odd s.1 a s.2 hs.1 ha hs.2.1 hs.2.2
    have h₂ := F_gap_odd t.1 a t.2 ht.1 ha ht.2.1 ht.2.2
    change F (s.2+f (s.1+(2*a+1)))=F (t.2+f (t.1+(2*a+1))) ∧
      H (s.1+(2*a+1)) (s.2+f (s.1+(2*a+1)))=H (t.1+(2*a+1)) (t.2+f (t.1+(2*a+1)))
    rw [← Nat.add_assoc,← Nat.add_assoc,Nat.add_comm s.2,Nat.add_comm t.2,h₁.1,h₂.1,h₁.2,h₂.2,h.1]
    exact ⟨rfl,rfl⟩

theorem fold_same (gs : List ℕ) {s t : ℕ×ℕ} (hs : RangeAt s.1 s.2)
    (ht : RangeAt t.1 t.2) (h : sameCounts s t) (hg : goodGaps gs) :
    sameCounts (gs.foldl advance s) (gs.foldl advance t) := by
  induction gs generalizing s t with
  | nil => exact h
  | cons g gs ih =>
    exact ih (advance_range hs (hg g (by simp))) (advance_range ht (hg g (by simp)))
      (advance_same hs ht h (hg g (by simp))) (fun a ha => hg a (by simp [ha]))

theorem fold_value_lt (gs : List ℕ) {s t : ℕ×ℕ} (hj : s.1≤ t.1) (hn : s.2< t.2) :
    (gs.foldl advance s).2 < (gs.foldl advance t).2 := by
  induction gs generalizing s t with
  | nil => exact hn
  | cons g gs ih =>
    apply ih
    · exact Nat.add_le_add_right hj _
    · exact Nat.add_lt_add_of_lt_of_le hn (f_monotone (Nat.add_le_add_right hj _))

theorem exists_range (n : ℕ) (hn : 0< n) : ∃ j, RangeAt j n := by
  let j := n.greatestFib-1
  have h : 2≤ n.greatestFib := Nat.le_greatestFib.mpr (by change 1≤n; omega)
  refine ⟨j,by dsimp [j]; omega,?_,?_⟩
  · unfold f j
    rw [show n.greatestFib-1+1=n.greatestFib by omega]
    exact Nat.fib_greatestFib_le n
  · unfold f j
    rw [show n.greatestFib-1+1+1=n.greatestFib+1 by omega]
    exact Nat.lt_fib_greatestFib_add_one n

theorem gap_representation (n : ℕ) (hn : 0< n) :
    ∃ j gs, 1≤ j ∧ goodGaps gs ∧ (gapState j gs).2=n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨k,hk,hl,hu⟩ := exists_range n hn
    let x := n-f k
    have hnx : n=f k+x := by dsimp [x]; omega
    by_cases hx : x=0
    · exact ⟨k,[],hk,by simp [goodGaps],by simp [gapState]; omega⟩
    · have hxp : 0< x := by omega
      have hxl : x< n := by have := f_positive k; omega
      obtain ⟨j,gs,hj,hgs,he⟩ := ih x hxl hxp
      have hrec := f_rec (k-1)
      rw [show k-1+2=k+1 by omega,show k-1+1=k by omega] at hrec
      have hxu : x< f (k-1) := by omega
      have hstate := gapState_range hj hgs
      rw [he] at hstate
      have hgap : (gapState j gs).1+2≤ k := by
        by_contra! h
        have hm := f_monotone (show k-1≤(gapState j gs).1 by omega)
        have hl := hstate.2.1
        omega
      let g := k-(gapState j gs).1
      have hg : 2≤ g := by dsimp [g]; omega
      refine ⟨j,gs++[g],hj,?_,?_⟩
      · intro a ha
        rcases List.mem_append.mp ha with h | h
        · exact hgs _ h
        · simpa using (List.mem_singleton.mp h ▸ hg)
      · unfold gapState
        rw [List.foldl_append]
        change (advance (gapState j gs) g).2=n
        simp only [advance,he]
        rw [show (gapState j gs).1+g=k by dsimp [g]; omega]
        omega


end FibonacciMultiplicativity
