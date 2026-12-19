import DP
import GapRecurrence

namespace FibonacciMultiplicativity
open LucasFarey

theorem partitionCount_eq_F (n : ℕ) : partitionCount n = F n := by
  change B n n = F n
  symm
  exact F_eq_B (k:=n) (by
    have h := f_lower_linear (n+1)
    omega)

def RangeAt (j n : ℕ) : Prop := 1 ≤ j ∧ f j ≤ n ∧ n < f (j+1)

theorem single_count (j : ℕ) (hj : 1 ≤ j) :
    F (f j) = (j+1)/2 ∧ H j (f j) = (j+1)/2-1 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    by_cases hs : j≤2
    · interval_cases j
      · rw [show f 1=1 by decide]
        constructor
        · rw [F_eq_B (k:=1) (by decide)]
          decide
        · decide
      · rw [show f 2=2 by decide]
        constructor
        · rw [F_eq_B (k:=2) (by decide)]
          decide
        · decide
    · have hh := H_gap_rec (j:=j) (x:=0) (by omega) (f_positive _)
      rw [Nat.add_zero,Nat.add_zero,(ih (j-2) (by omega) (by omega)).1] at hh
      have hF := F_split (j:=j) (x:=0) hj (f_positive _)
      rw [Nat.add_zero,F_zero,hh] at hF
      omega

theorem H_le_F {j n : ℕ} (hr : RangeAt j n) : H j n ≤ F n := by
  have he : n=f j+(n-f j) := by have := hr.2.1; omega
  have hf := f_rec (j-1)
  rw [show j-1+2=j+1 by have := hr.1; omega,
      show j-1+1=j by have := hr.1; omega] at hf
  have h := F_split hr.1 (x:=n-f j) (by have := hr.2; omega)
  rw [← he] at h
  omega

theorem letter_range {j n a : ℕ} (hr : RangeAt j n) (ha : 2≤a) :
    RangeAt (j+2*(a-1)) (n+f (j+2*(a-1))) := by
  have hj := hr.1
  have h := letter_upper (state:=(j-1,n)) (a:=a)
    (by simpa only [fibWeight, f, show j-1+2=j+1 by omega] using hr.2.2) ha
  have he : j-1+2*(a-1)+1=j+2*(a-1) := by omega
  have he' : j-1+2*(a-1)+2=j+2*(a-1)+1 := by omega
  change n+f (j-1+2*(a-1)+1) < f (j-1+2*(a-1)+2) at h
  rw [he,he'] at h
  exact ⟨by omega,by omega,h⟩

theorem letter_count {j n a : ℕ} (hr : RangeAt j n) (ha : 2≤a) :
    F (n+f (j+2*(a-1))) = (a-1)*F n+H j n ∧
      H (j+2*(a-1)) (n+f (j+2*(a-1)))=(a-1-1)*F n+H j n := by
  simpa only [Nat.add_comm n] using F_gap_even j (a-1) n hr.1 (by omega) hr.2.1 hr.2.2

theorem letter_difference {j n a : ℕ} (hr : RangeAt j n) (ha : 2≤a) :
    F (n+f (j+2*(a-1))) - H (j+2*(a-1)) (n+f (j+2*(a-1))) = F n := by
  obtain ⟨h₁,h₂⟩ := letter_count hr ha
  have he : (a-1)*F n = (a-1-1)*F n+F n := by
    nth_rewrite 1 [show a-1=(a-1-1)+1 by omega]
    rw [Nat.add_mul,Nat.one_mul]
  rw [h₁,h₂]
  omega

theorem letter_linear {j n a : ℕ} (hr : RangeAt j n) (ha : 2≤a) :
    F (n+f (j+2*(a-1))) + (F n-H j n) = a*F n := by
  have he : a*F n = (a-1)*F n+F n := by
    nth_rewrite 1 [show a=(a-1)+1 by omega]
    rw [Nat.add_mul,Nat.one_mul]
  rw [(letter_count hr ha).1,he]
  have := H_le_F hr
  omega

theorem blockPair_cons (a : ℕ) (b : List ℕ) :
    blockPair (a::b) = (a*(blockPair b).1-(blockPair b).2,(blockPair b).1) := rfl

theorem blockPair_sub_exact {a : ℕ} {b : List ℕ}
    (ha : 2≤a) (hb : ∀ c∈b, 2≤c) :
    (blockPair (a::b)).1+(blockPair b).2=a*(blockPair b).1 := by
  rw [blockPair_cons]
  have h := blockPair_lt b hb
  have hm : (blockPair b).1 ≤ a*(blockPair b).1 := by
    simpa using Nat.mul_le_mul_right (blockPair b).1 (show 1≤a by omega)
  omega

theorem letters_count_linear (b : List ℕ) (j n : ℕ) (hr : RangeAt j n)
    (hb : ∀ a∈b, 2≤a) :
    let state := b.foldl letterStep (j-1,n)
    RangeAt (state.1+1) state.2 ∧
      F state.2 + (blockPair b).2*(F n-H j n) = (blockPair b).1*F n := by
  induction b generalizing j n with
  | nil =>
    simp only [List.foldl_nil,blockPair,List.foldr_nil,one_mul,zero_mul,add_zero]
    rw [show j-1+1=j by have := hr.1; omega]
    exact ⟨hr,trivial⟩
  | cons a b ih =>
    have ha := hb a (by simp)
    let j' := j+2*(a-1)
    let n' := n+f j'
    have hstate : letterStep (j-1,n) a=(j'-1,n') := by
      unfold letterStep
      have hj := hr.1
      have he : j-1+2*(a-1)+1=j' := by dsimp [j']; omega
      dsimp [n']
      rw [he]
      congr 1
      dsimp [j']
      omega
    have hr' : RangeAt j' n' := letter_range hr ha
    have h := ih j' n' hr' (fun c hc => hb c (by simp [hc]))
    simp only [List.foldl_cons,hstate]
    refine ⟨h.1,?_⟩
    have hdiff := letter_difference hr ha
    change F n'-H j' n'=F n at hdiff
    have hLin := letter_linear hr ha
    change F n'+(F n-H j n)=a*F n at hLin
    have hcons := blockPair_sub_exact (b:=b) ha (fun c hc => hb c (by simp [hc]))
    rw [hdiff] at h
    have hsum := h.2
    rw [blockPair_cons]
    calc
      _ = F ((b.foldl letterStep (j'-1,n')).2) + (blockPair b).1*(F n-H j n) := rfl
      _ = (blockPair (a::b)).1*F n := by
        apply Nat.add_right_cancel (m := (blockPair b).2*F n)
        calc
          _ = (blockPair b).1*(F n'+(F n-H j n)) := by rw [Nat.mul_add,← hsum]; ring
          _ = _ := by
            rw [hLin, ← Nat.mul_assoc, Nat.mul_comm (blockPair b).1 a, ← hcons, Nat.add_mul]

def Boundary (j n : ℕ) : Prop := (j=0 ∧ n=0) ∨ RangeAt j n

theorem first_letter {j n a : ℕ} (hr : Boundary j n) (ha : 2≤a) :
    let j' := j+2*(a-1)+1
    let n' := n+f j'
    RangeAt j' n' ∧ F n'=a*F n ∧ H j' n'=(a-1)*F n := by
  dsimp only
  rcases hr with ⟨rfl,rfl⟩ | hr
  · have hj : 1 ≤ 2*(a-1)+1 := by omega
    have hsingle := single_count (2*(a-1)+1) hj
    simp only [zero_add]
    have hdiv : (2*(a-1)+1+1)/2=a := by omega
    rw [hdiv] at hsingle
    rw [F_zero, mul_one,mul_one]
    exact ⟨⟨hj,le_rfl,f_strict hj (by omega)⟩,hsingle⟩
  · have hj := hr.1
    have hcount := F_gap_odd j (a-1) n hj (by omega) hr.2.1 hr.2.2
    rw [show a-1+1=a by omega] at hcount
    have h := letter_upper (state:=(j,n)) (a:=a)
      (hr.2.2.trans_le (f_monotone (by omega))) ha
    change n+f (j+2*(a-1)+1) < f (j+2*(a-1)+2) at h
    refine ⟨⟨by omega,by omega,h⟩,?_⟩
    simpa only [Nat.add_comm n] using hcount

theorem block_count (b : List ℕ) (j n : ℕ) (hb : LegalBlock b) (hr : Boundary j n) :
    let state := blockStep (j,n) b
    Boundary state.1 state.2 ∧ F state.2 = blockDenominator b * F n := by
  cases b with
  | nil => exact (hb.1 rfl).elim
  | cons a b =>
    have ha := hb.2 a (by simp)
    let j' := j+2*(a-1)+1
    let n' := n+f j'
    obtain ⟨hr',hF,hH⟩ := first_letter hr ha
    change RangeAt j' n' at hr'
    change F n'=a*F n at hF
    change H j' n'=(a-1)*F n at hH
    have hstate : letterStep (j,n) a=(j'-1,n') := by simp [letterStep,j',n',fibWeight,f]
    have h := letters_count_linear b j' n' hr' (fun c hc => hb.2 c (by simp [hc]))
    simp only [blockStep,List.foldl_cons,hstate]
    refine ⟨Or.inr h.1,?_⟩
    have hdiff : F n'-H j' n'=F n := by
      have he : a*F n = (a-1)*F n+F n := by
        nth_rewrite 1 [show a=(a-1)+1 by omega]
        rw [Nat.add_mul,Nat.one_mul]
      rw [hF,hH,he]; omega
    have he := h.2
    rw [hdiff,hF] at he
    have hcons := blockPair_sub_exact (b:=b) ha (fun c hc => hb.2 c (by simp [hc]))
    change F ((b.foldl letterStep (j'-1,n')).2) = (blockPair (a::b)).1*F n
    apply Nat.add_right_cancel (m := (blockPair b).2*F n)
    calc
      _ = (blockPair b).1*(a*F n) := he
      _ = _ := by rw [← Nat.mul_assoc,Nat.mul_comm (blockPair b).1 a,← hcons,Nat.add_mul]

theorem word_count_from (w : Word) (j n : ℕ) (hw : LegalWord w) (hr : Boundary j n) :
    let state := w.foldl blockStep (j,n)
    Boundary state.1 state.2 ∧ F state.2 = total w * F n := by
  induction w generalizing j n with
  | nil => simpa [total] using hr
  | cons b w ih =>
    have h := block_count b j n (hw b (by simp)) hr
    have ht := ih _ _ (fun b hb => hw b (by simp [hb])) h.1
    simp only [List.foldl_cons]
    refine ⟨ht.1,?_⟩
    rw [ht.2,h.2]
    simp only [total,List.map_cons,List.prod_cons]
    ring

theorem count_transport : CountTransport := by
  intro w hw
  rw [partitionCount_eq_F]
  have h := (word_count_from w 0 0 hw (Or.inl ⟨rfl,rfl⟩)).2
  rw [F_zero,mul_one] at h
  exact h


end FibonacciMultiplicativity
