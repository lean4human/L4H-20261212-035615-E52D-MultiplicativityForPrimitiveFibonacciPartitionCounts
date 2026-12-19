import Mathlib

namespace LucasFarey

def f (n : ℕ) : ℕ := Nat.fib (n + 1)

theorem f_rec (n : ℕ) : f (n + 2) = f n + f (n + 1) := by
  unfold f
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (Nat.fib_add_two (n := n + 1))

theorem f_positive (n : ℕ) : 0 < f n := by simp [f]

theorem f_monotone : Monotone f := fun _ _ h => Nat.fib_mono (by omega)

theorem f_succ_le_double (n : ℕ) : f (n + 1) ≤ 2 * f n := by
  cases n with
  | zero => decide
  | succ n =>
    have h := f_rec n
    have h' := f_monotone (show n ≤ n+1 by omega)
    change f (n+2) ≤ 2*f (n+1)
    omega

theorem f_succ_lt_double {n : ℕ} (hn : 2 ≤ n) : f (n + 1) < 2 * f n := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := f_rec t
  have h' := f_rec (t + 1)
  have hp := f_positive t
  rw [show 2+t=t+2 by omega, show t+2+1=t+3 by omega]
  rw [show t+1+2=t+3 by omega, show t+1+1=t+2 by omega] at h'
  omega

theorem f_ratio {n : ℕ} (hn : 1 ≤ n) : 3 * f n ≤ 2 * f (n + 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h := f_rec t
  have h' := f_succ_le_double t
  rw [show 1+t=t+1 by omega]
  change 3*f (t+1) ≤ 2*f (t+2)
  omega

theorem lucas_expand (i : ℕ) (hi : 1 ≤ i) :
    f i + f (i+2) = 3 * f i + f (i-1) := by
  have h₁ := f_rec i
  have h₂ := f_rec (i-1)
  rw [show i-1+2=i+1 by omega, show i-1+1=i by omega] at h₂
  omega

theorem earlier_even_lt_lucas (i : ℕ) (hi : 2 ≤ i) :
    2 * f (i+1) < f i + f (i+2) := by
  have h := f_succ_lt_double hi
  have hr := f_rec i
  omega

theorem odd_gap_lt_lucas (s d : ℕ) (hs : 1 ≤ s) (hd : 1 ≤ d) :
    (d+3) * f s + f (s-1) < f (s+d) + f (s+d+2) := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      have h := lucas_expand (s+1) (by omega)
      have hrec := f_rec (s-1)
      rw [show s-1+2=s+1 by omega, show s-1+1=s by omega] at hrec
      have hpos := f_positive (s-1)
      rw [show s+1-1=s by omega] at h
      simp only [Nat.zero_add] at *
      omega
    | succ d =>
      have h := ih (by omega)
      let i := s + (d+1)
      have h₁ : f (i+2) = f i + f (i+1) := f_rec i
      have h₂ : f (i+3) = f (i+1) + f (i+2) := f_rec (i+1)
      have hmonoi := f_monotone (show i ≤ i+1 by omega)
      have hmono := f_monotone (show s ≤ i+1 by dsimp [i]; omega)
      change (d+1+3)*f s + f (s-1) < f i + f (i+2) at h
      change (d+1+1+3)*f s + f (s-1) < f (i+1) + f (i+3)
      rw [show d+1+1+3=(d+1+3)+1 by omega, Nat.add_mul, Nat.one_mul]
      dsimp [i] at *
      omega

theorem even_gap_lt_lucas (s d : ℕ) (hs : 2 ≤ s) (hd : 1 ≤ d) :
    (d+3) * (2 * f (s-1)) < f (s+d) + f (s+d+2) := by
  induction d with
  | zero => omega
  | succ d ih =>
    cases d with
    | zero =>
      have h := lucas_expand (s+1) (by omega)
      have hrec := f_rec (s-1)
      rw [show s-1+2=s+1 by omega, show s-1+1=s by omega] at hrec
      have hr := f_ratio (n:=s-1) (by omega)
      rw [show s-1+1=s by omega] at hr
      have hpos := f_positive (s-1)
      rw [show s+1-1=s by omega] at h
      simp only [Nat.zero_add] at *
      omega
    | succ d =>
      have h := ih (by omega)
      let i := s + (d+1)
      have h₁ : f (i+2) = f i + f (i+1) := f_rec i
      have h₂ : f (i+3) = f (i+1) + f (i+2) := f_rec (i+1)
      have hmonoi := f_monotone (show i ≤ i+1 by omega)
      have hmono := f_monotone (show s+1 ≤ i+1 by dsimp [i]; omega)
      have hbase := f_monotone (show s-1 ≤ s by omega)
      have hrec := f_rec (s-1)
      rw [show s-1+2=s+1 by omega, show s-1+1=s by omega] at hrec
      change (d+1+3)*(2*f (s-1)) < f i + f (i+2) at h
      change (d+1+1+3)*(2*f (s-1)) < f (i+1) + f (i+3)
      rw [show d+1+1+3=(d+1+3)+1 by omega, Nat.add_mul, Nat.one_mul]
      dsimp [i] at *
      omega

theorem candidate_count_identity (i : ℕ) (hi : 2 ≤ i) :
    4*f i - f (i-2) = f i + f (i+2) := by
  have h₁ := lucas_expand i (by omega)
  have h₂ := f_rec (i-2)
  rw [show i-2+2=i by omega, show i-2+1=i-1 by omega] at h₂
  omega

theorem f_lower_linear (i : ℕ) : i ≤ f i := by
  induction i with
  | zero => decide
  | succ i ih =>
    cases i with
    | zero => decide
    | succ i =>
      have h := f_rec i
      have hp := f_positive i
      change i+2 ≤ f (i+2)
      omega

theorem zero_case_lt_lucas (i : ℕ) (hi : 2 ≤ i) :
    i+3 < f i + f (i+2) := by
  have h := f_lower_linear i
  have h' := f_lower_linear (i+2)
  have h'' := f_positive i
  omega


end LucasFarey
