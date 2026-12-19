import Arithmetic
import Mathlib

open scoped BigOperators

namespace LucasFarey

def parts (k n : ℕ) : Finset (Finset ℕ) :=
  ((Finset.Icc 1 k).powerset).filter fun s => (∑ j ∈ s, f j) = n

def B (k n : ℕ) : ℕ := (parts k n).card

noncomputable def F (n : ℕ) : ℕ :=
  Nat.card {s : Finset ℕ // (∀ j ∈ s, 0 < j) ∧ (∑ j ∈ s, f j) = n}

theorem mem_parts {k n : ℕ} {s : Finset ℕ} :
    s ∈ parts k n ↔ (∀ j ∈ s, 0 < j ∧ j ≤ k) ∧ (∑ j ∈ s, f j) = n := by
  simp [parts, Finset.subset_iff, Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]

theorem f_strict {a b : ℕ} (ha : 1 ≤ a) (hab : a < b) : f a < f b := by
  have h := Nat.fib_add_two_strictMono (show a-1 < b-1 by omega)
  change Nat.fib (a-1+2) < Nat.fib (b-1+2) at h
  rwa [show a-1+2=a+1 by omega, show b-1+2=b+1 by omega] at h

theorem f_sum_Icc (k : ℕ) : ∑ j ∈ Finset.Icc 1 k, f j = f (k+2)-2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hset : Finset.Icc 1 (k+1) = insert (k+1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnon : k+1 ∉ Finset.Icc 1 k := by simp
    rw [hset, Finset.sum_insert hnon, ih]
    have hr := f_rec (k+1)
    rw [show k+1+2=k+3 by omega, show k+1+1=k+2 by omega] at hr
    have hbound := f_monotone (show 2 ≤ k+2 by omega)
    have htwo : f 2 = 2 := by decide
    change f (k+1)+(f (k+2)-2)=f (k+3)-2
    omega

theorem F_eq_B {k n : ℕ} (h : n < f (k+1)) : F n = B k n := by
  classical
  let e : {s : Finset ℕ // (∀ j ∈ s, 0 < j) ∧ (∑ j ∈ s, f j) = n} ≃
      {s : Finset ℕ // s ∈ parts k n} :=
    { toFun := fun s => ⟨s.1, mem_parts.mpr ⟨fun j hj => ⟨s.2.1 j hj, by
          by_contra hn
          have hle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hj
          have hmon := f_monotone (show k+1 ≤ j by omega)
          rw [s.2.2] at hle
          omega⟩, s.2.2⟩⟩
      invFun := fun s => ⟨s.1,⟨fun j hj => (mem_parts.mp s.2).1 j hj |>.1,(mem_parts.mp s.2).2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  unfold F B
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

theorem B_zero {k n : ℕ} (h : f (k+2)-2 < n) : B k n = 0 := by
  classical
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hb,hsum⟩ := mem_parts.mp hs
  have hsub : s ⊆ Finset.Icc 1 k := by
    intro j hj
    exact Finset.mem_Icc.mpr (by obtain ⟨h1,h2⟩ := hb j hj; omega)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (f := f) (fun _ _ _ => Nat.zero_le _)
  rw [hsum, f_sum_Icc] at hle
  omega

theorem parts_succ (k n : ℕ) :
    parts (k+1) n =
      (parts k n) ∪
      (if f (k+1) ≤ n then (parts k (n-f (k+1))).image (insert (k+1)) else ∅) := by
  classical
  ext s
  simp only [Finset.mem_union]
  by_cases hn : f (k+1) ≤ n
  · rw [ite_eq_left hn, Finset.mem_image]
    constructor
    · intro hs
      obtain ⟨hb,hsum⟩ := mem_parts.mp hs
      by_cases hmem : k+1 ∈ s
      · right
        refine ⟨s.erase (k+1), mem_parts.mpr ⟨?_,?_⟩, Finset.insert_erase hmem⟩
        · intro j hj
          obtain ⟨hne,hjs⟩ := Finset.mem_erase.mp hj
          obtain ⟨h1,h2⟩ := hb j hjs
          exact ⟨h1,by omega⟩
        · have h := Finset.sum_erase_add _ hmem (f := f)
          omega
      · left
        exact mem_parts.mpr ⟨fun j hj => by
            obtain ⟨hp,hle⟩ := hb j hj
            have hne : j ≠ k+1 := fun he => hmem (he ▸ hj)
            exact ⟨hp,by omega⟩, hsum⟩
    · rintro (hs | ⟨t,ht,rfl⟩)
      · obtain ⟨hb,hsum⟩ := mem_parts.mp hs
        exact mem_parts.mpr ⟨fun j hj => ⟨(hb j hj).1,by have := (hb j hj).2; omega⟩,hsum⟩
      · obtain ⟨hb,hsum⟩ := mem_parts.mp ht
        have hnon : k+1 ∉ t := fun hj => by have := (hb _ hj).2; omega
        refine mem_parts.mpr ⟨?_,?_⟩
        · intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj
          · omega
          · obtain ⟨h1,h2⟩ := hb j hj
            omega
        · rw [Finset.sum_insert hnon,hsum]
          omega
  · rw [ite_eq_right hn]
    simp only [Finset.notMem_empty, or_false]
    constructor
    · intro hs
      obtain ⟨hb,hsum⟩ := mem_parts.mp hs
      exact mem_parts.mpr ⟨fun j hj => by
        obtain ⟨hp,hle⟩ := hb j hj
        have hne : j ≠ k+1 := by
          intro he
          subst j
          have h := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hj
          omega
        exact ⟨hp,by omega⟩,hsum⟩
    · intro hs
      obtain ⟨hb,hsum⟩ := mem_parts.mp hs
      exact mem_parts.mpr ⟨fun j hj => ⟨(hb j hj).1,by have := (hb j hj).2; omega⟩,hsum⟩

theorem B_succ (k n : ℕ) :
    B (k+1) n = B k n + if f (k+1) ≤ n then B k (n-f (k+1)) else 0 := by
  classical
  unfold B
  rw [parts_succ]
  by_cases h : f (k+1) ≤ n
  · rw [ite_eq_left h,ite_eq_left h,Finset.card_union_of_disjoint]
    · congr 1
      apply Finset.card_image_of_injOn
      intro s hs t ht he
      have hns : k+1 ∉ s := fun hj => by have := (mem_parts.mp hs).1 _ hj |>.2; omega
      have hnt : k+1 ∉ t := fun hj => by have := (mem_parts.mp ht).1 _ hj |>.2; omega
      have hh := congrArg (fun a : Finset ℕ => a.erase (k+1)) he
      simpa [hns,hnt] using hh
    · apply Finset.disjoint_left.mpr
      intro s hs ht
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp ht
      have := (mem_parts.mp hs).1 (k+1) (Finset.mem_insert_self _ _) |>.2
      omega
  · simp [ite_eq_right h]

theorem B_zero_sum (k : ℕ) : B k 0 = 1 := by
  classical
  have h : parts k 0 = {∅} := by
    ext s
    simp only [Finset.mem_singleton]
    constructor
    · intro hs
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hle := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hj
      have hsum := (mem_parts.mp hs).2
      have hp := f_positive j
      omega
    · rintro rfl
      exact mem_parts.mpr ⟨by simp,by simp⟩
  simp [B,h]

theorem F_zero : F 0 = 1 := by
  rw [F_eq_B (k:=0) (f_positive 1)]
  exact B_zero_sum 0

theorem B_reflect (k n : ℕ) (hn : n ≤ f (k+2)-2) :
    B k n = B k (f (k+2)-2-n) := by
  classical
  let U := Finset.Icc 1 k
  have hsum : (∑ j ∈ U, f j) = f (k+2)-2 := f_sum_Icc k
  have hmap (m : ℕ) (s : Finset ℕ) (hm : m ≤ f (k+2)-2) (hs : s ∈ parts k m) :
      U \ s ∈ parts k (f (k+2)-2-m) := by
    obtain ⟨hb,hval⟩ := mem_parts.mp hs
    have hsub : s ⊆ U := by
      intro j hj
      obtain ⟨hp,hk⟩ := hb j hj
      exact Finset.mem_Icc.mpr ⟨by omega,hk⟩
    refine mem_parts.mpr ⟨fun j hj => by
      have hi := Finset.mem_Icc.mp (Finset.mem_sdiff.mp hj).1
      omega,?_⟩
    have h := Finset.sum_sdiff hsub (f := f)
    omega
  unfold B
  apply Finset.card_bij (fun s _ => U \ s)
  · intro s hs
    exact hmap n s hn hs
  · intro s hs t ht he
    have sub (v : Finset ℕ) (hv : v ∈ parts k n) : v ⊆ U := by
      intro j hj
      obtain ⟨hp,hk⟩ := (mem_parts.mp hv).1 j hj
      exact Finset.mem_Icc.mpr ⟨by omega,hk⟩
    have e := congrArg (fun v => U \ v) he
    rw [Finset.sdiff_sdiff_eq_self (sub s hs),Finset.sdiff_sdiff_eq_self (sub t ht)] at e
    exact e
  · intro t ht
    have hsub : t ⊆ U := by
      intro j hj
      obtain ⟨hp,hk⟩ := (mem_parts.mp ht).1 j hj
      exact Finset.mem_Icc.mpr ⟨by omega,hk⟩
    refine ⟨U \ t,?_,Finset.sdiff_sdiff_eq_self hsub⟩
    have hm := hmap _ _ (Nat.sub_le _ _) ht
    rwa [show f (k+2)-2-(f (k+2)-2-n)=n by omega] at hm


end LucasFarey
