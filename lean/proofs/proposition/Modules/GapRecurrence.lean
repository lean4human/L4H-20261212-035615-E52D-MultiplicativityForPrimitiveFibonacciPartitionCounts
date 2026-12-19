import Partitions

namespace LucasFarey

def H (k n : ℕ) : ℕ := B (k-1) n

theorem F_split {j x : ℕ} (hj : 1 ≤ j) (hx : x < f (j-1)) :
    F (f j+x) = F x + H j (f j+x) := by
  have hrec := f_rec (j-1)
  rw [show j-1+2=j+1 by omega, show j-1+1=j by omega] at hrec
  have hmon := f_monotone (show j-1≤j by omega)
  have hF : F (f j+x) = B j (f j+x) := F_eq_B (k:=j) (by omega)
  have hB := B_succ (j-1) (f j+x)
  rw [show j-1+1=j by omega, ite_eq_left (by omega : f j≤f j+x),
    show f j+x-f j=x by omega] at hB
  have hFx : F x = B (j-1) x := F_eq_B (by rw [show j-1+1=j by omega]; omega)
  rw [hF,hB,hFx]
  simp [H,Nat.add_comm]

theorem H_forced {j x : ℕ} (hj : 2 ≤ j) :
    H j (f j+x) = B (j-2) (f (j-2)+x) := by
  have hrec := f_rec (j-2)
  rw [show j-2+2=j by omega,show j-2+1=j-1 by omega] at hrec
  have hs := B_succ (j-2) (f j+x)
  rw [show j-2+1=j-1 by omega,
    ite_eq_left (show f (j-1)≤f j+x by omega),
    show f j+x-f (j-1)=f (j-2)+x by omega,
    B_zero (k:=j-2) (by rw [show j-2+2=j by omega]; have := f_positive j; omega),
    zero_add] at hs
  exact hs

theorem B_double_forced {k x : ℕ} (hk : 1 ≤ k) (hx : f k ≤ x) :
    B k (f k+x) = H k x := by
  have hB := B_succ (k-1) (f k+x)
  have hmon := f_succ_le_double k
  rw [show k-1+1=k by omega, ite_eq_left (by omega : f k≤f k+x),
    show f k+x-f k=x by omega,
    B_zero (k:=k-1) (by rw [show k-1+2=k+1 by omega]; have := f_positive (k+1); omega),
    zero_add] at hB
  exact hB

theorem H_gap_two {k x : ℕ} (hk : 1 ≤ k) (hl : f k≤x) :
    H (k+2) (f (k+2)+x) = H k x := by
  rw [H_forced (by omega : 2≤k+2)]
  rw [show k+2-2=k by omega, B_double_forced hk hl]

theorem H_gap_three {k x : ℕ} (hk : 1 ≤ k) (hl : f k≤x) (hu : x<f (k+1)) :
    H (k+3) (f (k+3)+x) = F x := by
  rw [H_forced (by omega : 2≤k+3), show k+3-2=k+1 by omega]
  have hB := B_succ k (f (k+1)+x)
  have hr := f_rec k
  rw [ite_eq_left (by omega : f (k+1)≤f (k+1)+x),
      show f (k+1)+x-f (k+1)=x by omega,
      B_zero (k:=k) (by omega),zero_add] at hB
  rw [hB, F_eq_B hu]

theorem H_gap_rec {j x : ℕ} (hj : 3≤j) (hx : x<f (j-3)) :
    H j (f j+x) = F (f (j-2)+x) := by
  rw [H_forced (by omega : 2≤j)]
  have hr := f_rec (j-3)
  rw [show j-3+2=j-1 by omega,show j-3+1=j-2 by omega] at hr
  symm
  apply F_eq_B
  rw [show j-2+1=j-1 by omega]
  omega

theorem F_gap_even (k a x : ℕ) (hk : 1≤k) (ha : 1≤a)
    (hl : f k≤x) (hu : x<f (k+1)) :
    F (f (k+2*a)+x) = a*F x + H k x ∧
      H (k+2*a) (f (k+2*a)+x) = (a-1)*F x+H k x := by
  induction a with
  | zero => omega
  | succ a ih =>
    cases a with
    | zero =>
      change F (f (k+2)+x) = 1*F x + H k x ∧ H (k+2) (f (k+2)+x) = (1-1)*F x + H k x
      have h := H_gap_two hk hl
      simp only [one_mul, Nat.sub_self, zero_mul, zero_add]
      constructor
      · rw [F_split (j:=k+2) (by omega) (by rwa [show k+2-1=k+1 by omega]),h]
      · exact h
    | succ a =>
      let j := k+2*(a+1+1)
      have hj : 4≤j := by dsimp [j]; omega
      have hmono := f_monotone (show k+1≤j-3 by dsimp [j]; omega)
      have hh := H_gap_rec (j:=j) (by omega) (hu.trans_le hmono)
      have hi := (ih (by omega)).1
      rw [show j-2=k+2*(a+1) by dsimp [j]; omega,hi] at hh
      change F (f j+x) = (a+1+1)*F x + H k x ∧
        H j (f j+x) = (a+1+1-1)*F x + H k x
      constructor
      · rw [F_split (j:=j) (by omega) (hu.trans_le (f_monotone (by dsimp [j]; omega))),hh]
        ring
      · simpa using hh

theorem F_gap_odd (k a x : ℕ) (hk : 1≤k) (ha : 1≤a)
    (hl : f k≤x) (hu : x<f (k+1)) :
    F (f (k+2*a+1)+x) = (a+1)*F x ∧
      H (k+2*a+1) (f (k+2*a+1)+x) = a*F x := by
  induction a with
  | zero => omega
  | succ a ih =>
    cases a with
    | zero =>
      have h := H_gap_three hk hl hu
      change F (f (k+3)+x) = 2*F x ∧ H (k+3) (f (k+3)+x) = 1*F x
      constructor
      · rw [F_split (j:=k+3) (by omega) (hu.trans_le (f_monotone (by omega))),h]
        omega
      · simpa using h
    | succ a =>
      let j := k+2*(a+1+1)+1
      have hj : 4≤j := by dsimp [j]; omega
      have hmono := f_monotone (show k+1≤j-3 by dsimp [j]; omega)
      have hh := H_gap_rec (j:=j) (by omega) (hu.trans_le hmono)
      have hi := (ih (by omega)).1
      rw [show j-2=k+2*(a+1)+1 by dsimp [j]; omega,hi] at hh
      change F (f j+x) = (a+1+1+1)*F x ∧ H j (f j+x) = (a+1+1)*F x
      constructor
      · rw [F_split (j:=j) (by omega) (hu.trans_le (f_monotone (by dsimp [j]; omega))),hh]
        ring
      · exact hh


end LucasFarey
