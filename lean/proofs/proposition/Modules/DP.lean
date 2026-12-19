import Mathlib

namespace FibonacciMultiplicativity

abbrev Word := List (List ℕ)
abbrev Table := ℕ → Option Word

def fibWeight (i : ℕ) : ℕ := Nat.fib (i + 1)
def partitionCount (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter (fun indices => indices.sum fibWeight = n)).card

def isLeastSolution (k n : ℕ) : Prop :=
  0 < n ∧ partitionCount n = k ∧
    ∀ m : ℕ, 0 < m → partitionCount m = k → n ≤ m

def blockDenominator (block : List ℕ) : ℕ :=
  (block.foldr
    (fun a (tail : ℕ × ℕ) => (a * tail.1 - tail.2, tail.1)) (1, 0)).1

def letterStep (acc : ℕ × ℕ) (a : ℕ) : ℕ × ℕ :=
  let offset := acc.1 + 2 * (a - 1)
  (offset, acc.2 + fibWeight (offset + 1))

def blockStep (state : ℕ × ℕ) (block : List ℕ) : ℕ × ℕ :=
  let blockResult := block.foldl letterStep state
  (blockResult.1 + 1, blockResult.2)

def wordValue (word : Word) : ℕ :=
  (word.foldl blockStep (0, 0)).2

def coefficients : ℕ → ℕ → ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ) (fun _ _ => [])
    (fun _ smaller numerator denominator =>
      if numerator = 0 then [] else
        let a := (denominator + numerator - 1) / numerator
        a :: smaller (a * numerator - denominator) numerator)

def LegalBlock (block : List ℕ) : Prop :=
  block ≠ [] ∧ ∀ a ∈ block, 2 ≤ a

def LegalWord (word : Word) : Prop := ∀ block ∈ word, LegalBlock block

def total (word : Word) : ℕ := (word.map blockDenominator).prod
def Valid (d : ℕ) (word : Word) : Prop := LegalWord word ∧ total word = d

def Optimal (d : ℕ) (word : Word) : Prop :=
  Valid d word ∧ ∀ other, Valid d other → wordValue word ≤ wordValue other

def prefer (candidate : Word) (current : Option Word) : Option Word :=
  match current with
  | none => some candidate
  | some other => if wordValue candidate < wordValue other then some candidate else current

def appendCandidates (earlier : Table) (d q : ℕ) (best : Option Word) : Option Word :=
  if 2 ≤ q ∧ d % q = 0 then
    match earlier (d / q) with
    | none => best
    | some leftWord =>
      (List.range q).foldl (fun current p =>
        if 0 < p ∧ Nat.gcd p q = 1 then
          prefer (leftWord ++ [coefficients q p q]) current
        else current) best
  else best

def bestAt (K : ℕ) (earlier : Table) (d : ℕ) : Option Word :=
  if d = 1 then some []
  else if d < 2 ∨ K % d ≠ 0 then none
  else (List.range (d + 1)).foldl (fun best q => appendCandidates earlier d q best) none

def update (K : ℕ) (earlier : Table) (d : ℕ) : Table :=
  fun i => if i = d then bestAt K earlier d else earlier i

def leastWord (K : ℕ) : Option Word :=
  ((List.range (K + 1)).foldl (update K) (fun _ => none)) K

theorem fibWeight_mono : Monotone fibWeight := fun _ _ h => Nat.fib_mono (by omega)

theorem letterStep_mono {x y : ℕ × ℕ} (h₁ : x.1 ≤ y.1) (h₂ : x.2 ≤ y.2)
    (a : ℕ) : (letterStep x a).1 ≤ (letterStep y a).1 ∧
    (letterStep x a).2 ≤ (letterStep y a).2 := by
  unfold letterStep
  dsimp
  exact ⟨Nat.add_le_add_right h₁ _, Nat.add_le_add h₂ (fibWeight_mono (by omega))⟩

theorem letters_mono (b : List ℕ) {x y : ℕ × ℕ} (h₁ : x.1 ≤ y.1)
    (h₂ : x.2 ≤ y.2) :
    (b.foldl letterStep x).1 ≤ (b.foldl letterStep y).1 ∧
    (b.foldl letterStep x).2 ≤ (b.foldl letterStep y).2 := by
  induction b generalizing x y with
  | nil => exact ⟨h₁,h₂⟩
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih (letterStep_mono h₁ h₂ a).1 (letterStep_mono h₁ h₂ a).2

theorem blockStep_mono (b : List ℕ) {x y : ℕ × ℕ} (h₁ : x.1 ≤ y.1)
    (h₂ : x.2 ≤ y.2) :
    (blockStep x b).1 ≤ (blockStep y b).1 ∧
    (blockStep x b).2 ≤ (blockStep y b).2 := by
  have h := letters_mono b h₁ h₂
  change (b.foldl letterStep x).1 + 1 ≤ (b.foldl letterStep y).1 + 1 ∧
    (b.foldl letterStep x).2 ≤ (b.foldl letterStep y).2
  exact ⟨Nat.add_le_add_right h.1 _,h.2⟩

theorem append_le_of_offset_le {x y : Word} (b : List ℕ)
    (hoffset : (x.foldl blockStep (0,0)).1 ≤ (y.foldl blockStep (0,0)).1)
    (hvalue : wordValue x ≤ wordValue y) :
    wordValue (x ++ [b]) ≤ wordValue (y ++ [b]) := by
  simpa [wordValue, List.foldl_append] using (blockStep_mono b hoffset hvalue).2

theorem total_append (x : Word) (b : List ℕ) :
    total (x ++ [b]) = total x * blockDenominator b := by
  simp [total, List.prod_append]

theorem legal_append {x : Word} {b : List ℕ} (hx : LegalWord x) (hb : LegalBlock b) :
    LegalWord (x ++ [b]) := by
  intro c hc
  rcases List.mem_append.mp hc with hc | hc
  · exact hx c hc
  · simpa using (List.mem_singleton.mp hc ▸ hb)

theorem fibWeight_rec (n : ℕ) : fibWeight (n+2) = fibWeight n + fibWeight (n+1) := by
  unfold fibWeight
  simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using (Nat.fib_add_two (n := n+1))

theorem letter_upper {state : ℕ × ℕ} {a : ℕ}
    (h : state.2 < fibWeight (state.1 + 2)) (ha : 2 ≤ a) :
    (letterStep state a).2 < fibWeight ((letterStep state a).1 + 2) := by
  have h₁ : state.1 + 2 ≤ (letterStep state a).1 := by
    unfold letterStep
    dsimp
    omega
  have h₂ := fibWeight_mono h₁
  have hr := fibWeight_rec (letterStep state a).1
  change state.2 + fibWeight ((letterStep state a).1 + 1) <
    fibWeight ((letterStep state a).1 + 2)
  omega

theorem letters_upper (b : List ℕ) (state : ℕ × ℕ)
    (hlegal : ∀ a ∈ b, 2 ≤ a)
    (hupper : state.2 < fibWeight (state.1 + 2)) :
    (b.foldl letterStep state).2 < fibWeight ((b.foldl letterStep state).1 + 2) := by
  induction b generalizing state with
  | nil => exact hupper
  | cons a rest ih =>
    simp only [List.foldl_cons]
    exact ih _ (fun b hb => hlegal b (by simp [hb]))
      (letter_upper hupper (hlegal a (by simp)))

theorem letters_lower (b : List ℕ) (state : ℕ × ℕ) (hne : b ≠ []) :
    fibWeight ((b.foldl letterStep state).1+1) ≤ (b.foldl letterStep state).2 := by
  induction b generalizing state with
  | nil => contradiction
  | cons a rest ih =>
    cases rest with
    | nil => simp [letterStep]
    | cons b bs =>
      simp only [List.foldl_cons]
      exact ih (letterStep state a) (by simp)

theorem words_upper (w : Word) (state : ℕ × ℕ)
    (hw : LegalWord w) (hstate : state.2 < fibWeight (state.1 + 1)) :
    (w.foldl blockStep state).2 < fibWeight ((w.foldl blockStep state).1+1) := by
  induction w generalizing state with
  | nil => exact hstate
  | cons b bs ih =>
    have hb := hw b (by simp)
    have htail : LegalWord bs := fun c hc => hw c (by simp [hc])
    have h := letters_upper b state hb.2 (lt_of_lt_of_le hstate (fibWeight_mono (by omega)))
    have h' : (blockStep state b).2 < fibWeight ((blockStep state b).1+1) := by
      simpa only [blockStep, Nat.add_assoc] using h
    exact ih _ htail h'

theorem words_lower (w : Word) (state : ℕ × ℕ) (hw : LegalWord w) (hne : w ≠ []) :
    fibWeight (w.foldl blockStep state).1 ≤ (w.foldl blockStep state).2 := by
  induction w generalizing state with
  | nil => contradiction
  | cons b bs ih =>
    have hb := hw b (by simp)
    cases bs with
    | nil =>
      simpa only [List.foldl_cons,List.foldl_nil, blockStep] using letters_lower b state hb.1
    | cons c cs =>
      simp only [List.foldl_cons]
      exact ih _ (fun d hd => hw d (by simp [hd])) (by simp)

theorem offset_le_of_value_le {x y : Word} (hx : LegalWord x) (hy : LegalWord y)
    (hvalue : wordValue x ≤ wordValue y) :
    (x.foldl blockStep (0,0)).1 ≤ (y.foldl blockStep (0,0)).1 := by
  by_contra hn
  have hxne : x ≠ [] := by
    intro h
    subst x
    simp at hn
  have hl := words_lower x (0,0) hx hxne
  have hu := words_upper y (0,0) hy (by decide)
  have hm : fibWeight ((y.foldl blockStep (0,0)).1+1) ≤
      fibWeight (x.foldl blockStep (0,0)).1 := fibWeight_mono (by omega)
  unfold wordValue at hvalue
  omega

theorem append_monotone {x y : Word} (hx : LegalWord x) (hy : LegalWord y)
    (hvalue : wordValue x ≤ wordValue y) (b : List ℕ) :
    wordValue (x ++ [b]) ≤ wordValue (y ++ [b]) :=
  append_le_of_offset_le b (offset_le_of_value_le hx hy hvalue) hvalue

def blockPair (b : List ℕ) : ℕ × ℕ :=
  b.foldr (fun a (tail : ℕ × ℕ) => (a * tail.1 - tail.2, tail.1)) (1, 0)

theorem blockPair_lt (b : List ℕ) (h : ∀ a ∈ b, 2 ≤ a) :
    (blockPair b).2 < (blockPair b).1 := by
  induction b with
  | nil => decide
  | cons a rest ih =>
    have ha := h a (by simp)
    have ht := ih (fun c hc => h c (by simp [hc]))
    change (blockPair (a::rest)).2 < (blockPair (a::rest)).1
    simp only [blockPair, List.foldr_cons] at *
    have hm := Nat.mul_le_mul_right (rest.foldr
      (fun a tail => (a * tail.1 - tail.2, tail.1)) (1,0)).1 ha
    omega

theorem denominator_ge_two {b : List ℕ} (hb : LegalBlock b) :
    2 ≤ blockDenominator b := by
  rcases b with _ | ⟨a, rest⟩
  · exact (hb.1 rfl).elim
  have h := blockPair_lt rest (fun c hc => hb.2 c (by simp [hc]))
  have h' := blockPair_lt (a::rest) hb.2
  change 2 ≤ (blockPair (a::rest)).1
  change (blockPair rest).1 < (blockPair (a::rest)).1 at h'
  omega

theorem total_pos {w : Word} (hw : LegalWord w) : 0 < total w := by
  induction w with
  | nil => decide
  | cons b bs ih =>
    have hb := denominator_ge_two (hw b (by simp))
    have ht := ih (fun c hc => hw c (by simp [hc]))
    unfold total at *
    simp only [List.map_cons, List.prod_cons]
    positivity

theorem total_ge_two {w : Word} (hw : LegalWord w) (hn : w ≠ []) : 2 ≤ total w := by
  cases w with
  | nil => contradiction
  | cons b bs =>
    have hb := denominator_ge_two (hw b (by simp))
    have ht := total_pos (w := bs) (fun c hc => hw c (by simp [hc]))
    change 2 ≤ blockDenominator b * total bs
    exact le_trans hb (Nat.le_mul_of_pos_right _ ht)

theorem prefer_some_valid {d : ℕ} {candidate : Word} {best : Option Word}
    (hc : Valid d candidate) (hb : ∀ w ∈ best, Valid d w) :
    ∀ w ∈ prefer candidate best, Valid d w := by
  cases best with
  | none => simpa [prefer] using hc
  | some other =>
    simp only [prefer]
    split <;> simp_all

theorem prefer_beats_candidate (candidate : Word) (best : Option Word) :
    ∃ w ∈ prefer candidate best, wordValue w ≤ wordValue candidate := by
  cases best with
  | none => exact ⟨candidate, by simp [prefer], le_rfl⟩
  | some other =>
    simp only [prefer]
    split <;> rename_i h
    · exact ⟨candidate, by simp, le_rfl⟩
    · exact ⟨other, by simp, Nat.le_of_not_gt h⟩

theorem prefer_beats_previous {candidate : Word} {best : Option Word} {old : Word}
    (h : old ∈ best) :
    ∃ w ∈ prefer candidate best, wordValue w ≤ wordValue old := by
  cases best with
  | none => simp at h
  | some other =>
    have heq : other = old := by simpa using h
    subst old
    simp only [prefer]
    split <;> rename_i h
    · exact ⟨candidate, by simp, Nat.le_of_lt h⟩
    · exact ⟨other, by simp, le_rfl⟩

def blockCandidates (earlier : Table) (d q : ℕ) : List Word :=
  if 2 ≤ q ∧ d % q = 0 then
    match earlier (d / q) with
    | none => []
    | some leftWord =>
      ((List.range q).filter (fun p => decide (0 < p ∧ Nat.gcd p q = 1))).map
        (fun p => leftWord ++ [coefficients q p q])
  else []

def candidates (earlier : Table) (d : ℕ) : List Word :=
  (List.range (d+1)).flatMap (blockCandidates earlier d)

theorem appendCandidates_eq (earlier : Table) (d q : ℕ) (best : Option Word) :
    appendCandidates earlier d q best =
      (blockCandidates earlier d q).foldl (fun cur w => prefer w cur) best := by
  unfold appendCandidates blockCandidates
  split <;> rename_i h
  · cases he : earlier (d/q) with
    | none => simp
    | some w =>
      simp only [List.foldl_map, List.foldl_filter]
      congr 1
      funext cur p
      by_cases hp : 0 < p ∧ Nat.gcd p q = 1 <;> simp [hp]
  · rfl

theorem candidate_fold_eq (earlier : Table) (d : ℕ) (qs : List ℕ)
    (best : Option Word) :
    qs.foldl (fun cur q => appendCandidates earlier d q cur) best =
      (qs.flatMap (blockCandidates earlier d)).foldl (fun cur w => prefer w cur) best := by
  induction qs generalizing best with
  | nil => rfl
  | cons q rest ih =>
    simp only [List.foldl_cons, List.flatMap_cons, List.foldl_append]
    rw [← appendCandidates_eq, ih]

theorem bestAt_eq {K d : ℕ} (earlier : Table) (hd : 2 ≤ d) (hdiv : K % d = 0) :
    bestAt K earlier d =
      (candidates earlier d).foldl (fun cur w => prefer w cur) none := by
  unfold bestAt candidates
  rw [ite_eq_right (by omega), ite_eq_right (by omega), candidate_fold_eq]

theorem fold_prefer_valid {d : ℕ} (ws : List Word) (best : Option Word)
    (hw : ∀ w ∈ ws, Valid d w) (hb : ∀ w ∈ best, Valid d w) :
    ∀ w ∈ ws.foldl (fun cur w => prefer w cur) best, Valid d w := by
  induction ws generalizing best with
  | nil => exact hb
  | cons w rest ih =>
    exact ih _ (fun u hu => hw u (by simp [hu]))
      (prefer_some_valid (hw w (by simp)) hb)

theorem fold_prefer_previous (ws : List Word) (best : Option Word) {old : Word}
    (hold : old ∈ best) :
    ∃ w ∈ ws.foldl (fun cur w => prefer w cur) best, wordValue w ≤ wordValue old := by
  induction ws generalizing best old with
  | nil => exact ⟨old,hold,le_rfl⟩
  | cons w rest ih =>
    obtain ⟨v,hv,hvle⟩ := prefer_beats_previous (candidate := w) hold
    obtain ⟨u,hu,hule⟩ := ih _ hv
    exact ⟨u,hu,hule.trans hvle⟩

theorem fold_prefer_beats (ws : List Word) (best : Option Word) {candidate : Word}
    (hc : candidate ∈ ws) :
    ∃ w ∈ ws.foldl (fun cur w => prefer w cur) best, wordValue w ≤ wordValue candidate := by
  induction ws generalizing best with
  | nil => simp at hc
  | cons w rest ih =>
    rcases List.mem_cons.mp hc with rfl | hc
    · obtain ⟨v,hv,hvle⟩ := prefer_beats_candidate candidate best
      obtain ⟨u,hu,hule⟩ := fold_prefer_previous rest _ hv
      exact ⟨u,hu,hule.trans hvle⟩
    · exact ih _ hc

def CFValid : Prop :=
  ∀ p q : ℕ, 0 < p → p < q → 2 ≤ q → Nat.gcd p q = 1 →
    LegalBlock (coefficients q p q) ∧ blockDenominator (coefficients q p q) = q

def CFComplete : Prop :=
  ∀ b : List ℕ, LegalBlock b → ∃ p : ℕ,
    0 < p ∧ p < blockDenominator b ∧ Nat.gcd p (blockDenominator b) = 1 ∧
      coefficients (blockDenominator b) p (blockDenominator b) = b

def EarlierOptimal (K d : ℕ) (earlier : Table) : Prop :=
  ∀ e, 0 < e → e < d → e ∣ K → ∃ w, earlier e = some w ∧ Optimal e w

theorem mem_candidates_iff {earlier : Table} {d : ℕ} {w : Word} :
    w ∈ candidates earlier d ↔
      ∃ q p left, 2 ≤ q ∧ q ≤ d ∧ d % q = 0 ∧
        earlier (d/q) = some left ∧ 0 < p ∧ p < q ∧ Nat.gcd p q = 1 ∧
        w = left ++ [coefficients q p q] := by
  unfold candidates
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨q,hq,hm⟩
    unfold blockCandidates at hm
    split at hm
    · rename_i hdiv
      cases he : earlier (d/q) with
      | none => simp [he] at hm
      | some left =>
        simp only [he, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
        obtain ⟨p,⟨hpq,hp,hg⟩,heq⟩ := hm
        exact ⟨q,p,left,hdiv.1,by omega,hdiv.2,he,hp,hpq,hg,heq.symm⟩
    · simp at hm
  · rintro ⟨q,p,left,hq,hqd,hdiv,he,hp,hpq,hg,rfl⟩
    refine ⟨q,by omega,?_⟩
    simp only [blockCandidates, hq,hdiv,and_self, ite_true,he]
    exact List.mem_map.mpr ⟨p, List.mem_filter.mpr ⟨List.mem_range.mpr hpq, by simp [hp,hg]⟩,rfl⟩

theorem divisor_decreases {K d q : ℕ} (hd : 2 ≤ d) (hq : 2 ≤ q)
    (hqd : q ≤ d) (hdiv : d % q = 0) (hK : d ∣ K) :
    0 < d/q ∧ d/q < d ∧ d/q ∣ K ∧ d/q*q = d := by
  have hpos : 0 < d/q := Nat.div_pos hqd (by omega)
  have hlt : d/q < d := Nat.div_lt_self (by omega) (by omega)
  have heq : d/q*q = d := by
    have h := Nat.mod_add_div d q
    rw [hdiv,zero_add, Nat.mul_comm] at h
    exact h
  exact ⟨hpos,hlt,dvd_trans ⟨q,heq.symm⟩ hK,heq⟩

theorem candidates_valid (hcf : CFValid) {K d : ℕ} {earlier : Table}
    (hd : 2 ≤ d) (hdiv : d ∣ K) (he : EarlierOptimal K d earlier) :
    ∀ w ∈ candidates earlier d, Valid d w := by
  intro w hw
  obtain ⟨q,p,left,hq,hqd,hmod,hlookup,hp,hpq,hg,rfl⟩ := mem_candidates_iff.mp hw
  obtain ⟨hepos,helt,hedvd,heq⟩ := divisor_decreases hd hq hqd hmod hdiv
  obtain ⟨l,hl,hopt⟩ := he (d/q) hepos helt hedvd
  have hleft : left = l := Option.some.inj (hlookup.symm.trans hl)
  subst l
  obtain ⟨hb,hden⟩ := hcf p q hp hpq hq hg
  refine ⟨legal_append hopt.1.1 hb,?_⟩
  rw [total_append, hopt.1.2, hden, heq]

theorem snoc_exists {w : Word} (hn : w ≠ []) : ∃ pre b, w = pre ++ [b] := by
  induction w with
  | nil => contradiction
  | cons b bs ih =>
    by_cases h : bs = []
    · subst bs
      exact ⟨[],b,rfl⟩
    · obtain ⟨pre,c,rfl⟩ := ih h
      exact ⟨b::pre,c,rfl⟩

theorem candidates_cover (hcf : CFComplete) {K d : ℕ} {earlier : Table}
    (hd : 2 ≤ d) (hdiv : d ∣ K) (he : EarlierOptimal K d earlier)
    (w : Word) (hw : Valid d w) :
    ∃ u ∈ candidates earlier d, wordValue u ≤ wordValue w := by
  have hn : w ≠ [] := by
    intro h
    subst w
    have h : d = 1 := hw.2.symm
    omega
  obtain ⟨pre,b,rfl⟩ := snoc_exists hn
  have hpre : LegalWord pre := fun c hc => hw.1 c (by simp [hc])
  have hb : LegalBlock b := hw.1 b (by simp)
  let q := blockDenominator b
  have hq : 2 ≤ q := denominator_ge_two hb
  have hprod : total pre * q = d := by simpa [total_append,q] using hw.2
  have hprefpos : 0 < total pre := total_pos hpre
  have hqd : q ≤ d := by
    rw [← hprod, Nat.mul_comm]
    exact Nat.le_mul_of_pos_right _ hprefpos
  have hmod : d % q = 0 := Nat.mod_eq_zero_of_dvd ⟨total pre, by rw [← hprod, Nat.mul_comm]⟩
  obtain ⟨hepos,helt,hedvd,heq⟩ := divisor_decreases hd hq hqd hmod hdiv
  obtain ⟨left,hlookup,hopt⟩ := he (d/q) hepos helt hedvd
  have hquot : total pre = d/q := by
    rw [← hprod]
    exact (Nat.mul_div_cancel _ (show 0 < q by omega)).symm
  obtain ⟨p,hp,hpq,hg,hcfb⟩ := hcf b hb
  refine ⟨left++[b], mem_candidates_iff.mpr ⟨q,p,left,hq,hqd,hmod,hlookup,hp,hpq,hg,?_⟩,?_⟩
  · rw [hcfb]
  · exact append_monotone hopt.1.1 hpre
      (hopt.2 pre ⟨hpre,hquot⟩) b

theorem bestAt_optimal (hvalid : CFValid) (hcomplete : CFComplete) {K d : ℕ}
    {earlier : Table} (hd : 2 ≤ d) (hdiv : d ∣ K) (he : EarlierOptimal K d earlier) :
    ∃ w, bestAt K earlier d = some w ∧ Optimal d w := by
  have hm : K % d = 0 := Nat.mod_eq_zero_of_dvd hdiv
  rw [bestAt_eq earlier hd hm]
  have hb : LegalBlock [d] := by simp [LegalBlock,hd]
  have hd' : blockDenominator [d] = d := by simp [blockDenominator]
  have hsingle : Valid d [[d]] := ⟨by simpa [LegalWord] using hb,by simpa [total] using hd'⟩
  obtain ⟨c,hc,_⟩ := candidates_cover hcomplete hd hdiv he [[d]] hsingle
  obtain ⟨w,hw,_⟩ := fold_prefer_beats (candidates earlier d) none hc
  have heq : (candidates earlier d).foldl (fun cur w => prefer w cur) none = some w := by
    cases h : (candidates earlier d).foldl (fun cur w => prefer w cur) none <;> simp_all
  refine ⟨w,heq,fold_prefer_valid _ _ (candidates_valid hvalid hd hdiv he) (by simp) w hw,?_⟩
  intro other ho
  obtain ⟨c,hc,hcle⟩ := candidates_cover hcomplete hd hdiv he other ho
  obtain ⟨v,hv,hvle⟩ := fold_prefer_beats (candidates earlier d) none hc
  rw [heq] at hv
  have hvw : w = v := by simpa using hv
  rw [hvw]
  exact hvle.trans hcle

theorem optimal_one : Optimal 1 [] := by
  refine ⟨⟨by simp [LegalWord], rfl⟩,?_⟩
  intro other ho
  change 0 ≤ wordValue other
  omega

theorem earlier_update (hvalid : CFValid) (hcomplete : CFComplete)
    {K d : ℕ} {earlier : Table} (he : EarlierOptimal K d earlier) :
    EarlierOptimal K (d+1) (update K earlier d) := by
  intro e hepos helt hdiv
  by_cases h : e = d
  · subst e
    by_cases hd : d = 1
    · subst d
      exact ⟨[],by simp [update,bestAt],optimal_one⟩
    · obtain ⟨w,hw,ho⟩ := bestAt_optimal hvalid hcomplete
        (show 2 ≤ d by omega) hdiv he
      exact ⟨w,by simpa [update] using hw,ho⟩
  · obtain ⟨w,hw,ho⟩ := he e hepos (by omega) hdiv
    exact ⟨w,by simpa [update,h] using hw,ho⟩

theorem table_optimal (hvalid : CFValid) (hcomplete : CFComplete) (K n : ℕ) :
    EarlierOptimal K n ((List.range n).foldl (update K) (fun _ => none)) := by
  induction n with
  | zero =>
    intro e _ he _
    omega
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact earlier_update hvalid hcomplete ih

theorem leastWord_optimal (hvalid : CFValid) (hcomplete : CFComplete)
    {K : ℕ} (hK : 0 < K) :
    ∃ w, leastWord K = some w ∧ Optimal K w := by
  exact table_optimal hvalid hcomplete K (K+1) K hK (by omega) (dvd_refl K)

def CountTransport : Prop :=
  ∀ w : Word, LegalWord w → partitionCount (wordValue w) = total w

def MinimumTransport : Prop :=
  ∀ k n : ℕ, 2 ≤ k → isLeastSolution k n →
    ∃ w : Word, Valid k w ∧ wordValue w = n

def MinimumExists : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ n, isLeastSolution k n

theorem legal_value_positive {w : Word} (hw : LegalWord w) (hne : w ≠ []) :
    0 < wordValue w := by
  have h := words_lower w (0,0) hw hne
  have hpos : 0 < fibWeight (w.foldl blockStep (0,0)).1 := by
    simp [fibWeight]
  exact lt_of_lt_of_le hpos h

theorem optimal_isLeast (hcount : CountTransport) (htransport : MinimumTransport)
    (hexists : MinimumExists) {K : ℕ} {w : Word} (hK : 2 ≤ K) (hw : Optimal K w) :
    isLeastSolution K (wordValue w) := by
  have hn : w ≠ [] := by
    intro h
    subst w
    have h' : K = 1 := hw.1.2.symm
    omega
  have hc : partitionCount (wordValue w) = K := (hcount w hw.1.1).trans hw.1.2
  obtain ⟨n,hnmin⟩ := hexists K hK
  obtain ⟨v,hv,hvn⟩ := htransport K n hK hnmin
  have hle : wordValue w ≤ n := (hw.2 v hv).trans_eq hvn
  exact ⟨legal_value_positive hw.1.1 hn,hc,
    fun m hmpos hmcount => hle.trans (hnmin.2.2 m hmpos hmcount)⟩

theorem divisor_test (hvalid : CFValid) (hcomplete : CFComplete)
    (hcount : CountTransport) (htransport : MinimumTransport) (hexists : MinimumExists)
    (word : Word) (hne : word ≠ []) (hlegal : LegalWord word) :
    isLeastSolution (total word) (wordValue word) ↔
      (leastWord (total word)).map wordValue = some (wordValue word) := by
  have htotal := total_ge_two hlegal hne
  obtain ⟨w,hlookup,hwopt⟩ := leastWord_optimal hvalid hcomplete
    (show 0 < total word by omega)
  have hm := optimal_isLeast hcount htransport hexists htotal hwopt
  rw [hlookup]
  simp only [Option.map_some, Option.some.injEq]
  constructor
  · intro h
    exact Nat.le_antisymm (hm.2.2 _ h.1 h.2.1) (h.2.2 _ hm.1 hm.2.1)
  · intro h
    rwa [← h]

theorem blockPair_gcd (b : List ℕ) (hb : ∀ a ∈ b, 2 ≤ a) :
    Nat.gcd (blockPair b).2 (blockPair b).1 = 1 := by
  induction b with
  | nil => decide
  | cons a rest ih =>
    have hrest : ∀ c ∈ rest, 2 ≤ c := fun c hc => hb c (by simp [hc])
    have hg := ih hrest
    have hlt := blockPair_lt rest hrest
    have hm := Nat.mul_le_mul_right (blockPair rest).1 (hb a (by simp))
    change Nat.gcd (blockPair rest).1 (a*(blockPair rest).1-(blockPair rest).2) = 1
    rw [Nat.gcd_mul_right_sub_right (by omega),Nat.gcd_comm,hg]

theorem ceil_bounds {p q : ℕ} (hp : 0 < p) (hpq : p < q) :
    let a := (q+p-1)/p
    2 ≤ a ∧ q ≤ a*p ∧ a*p < q+p := by
  dsimp
  have hm := Nat.mod_add_div (q+p-1) p
  have hr := Nat.mod_lt (q+p-1) hp
  rw [Nat.mul_comm] at hm
  have hmul : q ≤ (q+p-1)/p*p := by omega
  have hlt : (q+p-1)/p*p < q+p := by omega
  refine ⟨?_,hmul,hlt⟩
  by_contra hn
  have h := Nat.mul_le_mul_right p (show (q+p-1)/p ≤ 1 by omega)
  simp only [one_mul] at h
  omega

theorem coefficients_step (fuel p q : ℕ) (hp : p ≠ 0) :
    coefficients (fuel+1) p q =
      ((q+p-1)/p) :: coefficients fuel (((q+p-1)/p)*p-q) p := by
  simp [coefficients,hp]

theorem coefficients_zero (fuel q : ℕ) : coefficients fuel 0 q = [] := by
  cases fuel <;> simp [coefficients]

theorem coefficients_pair (fuel p q : ℕ) (hfuel : p ≤ fuel) (hpq : p < q)
    (hg : Nat.gcd p q = 1) :
    (∀ a ∈ coefficients fuel p q, 2 ≤ a) ∧
      blockPair (coefficients fuel p q) = (q,p) := by
  induction fuel generalizing p q with
  | zero =>
    have hp : p=0 := by omega
    subst p
    have hq : q=1 := by simpa using hg
    subst q
    simp [coefficients,blockPair]
  | succ fuel ih =>
    by_cases hp : p=0
    · subst p
      have hq : q=1 := by simpa using hg
      subst q
      simp [coefficients_zero,blockPair]
    · let a := (q+p-1)/p
      obtain ⟨ha,hq,halt⟩ := ceil_bounds (show 0 < p by omega) hpq
      change 2 ≤ a at ha
      change q ≤ a*p at hq
      change a*p < q+p at halt
      let r := a*p-q
      have hr : r < p := by omega
      have hrg : Nat.gcd r p = 1 := by
        change Nat.gcd (a*p-q) p = 1
        rw [Nat.gcd_mul_right_sub_left hq,Nat.gcd_comm,hg]
      obtain ⟨hall,hpair⟩ := ih r p (by omega) hr hrg
      rw [coefficients_step fuel p q hp]
      change (∀ c ∈ a :: coefficients fuel r p, 2 ≤ c) ∧
        blockPair (a :: coefficients fuel r p) = (q,p)
      refine ⟨?_,?_⟩
      · intro c hc
        rcases List.mem_cons.mp hc with rfl | hm
        · exact ha
        · exact hall c hm
      · change (a*(blockPair (coefficients fuel r p)).1 -
          (blockPair (coefficients fuel r p)).2, (blockPair (coefficients fuel r p)).1) = (q,p)
        rw [hpair]
        exact Prod.ext (by change a*p-r=q; omega) rfl

theorem cf_valid : CFValid := by
  intro p q hp hpq _ hg
  obtain ⟨hall,hpair⟩ := coefficients_pair q p q (by omega) hpq hg
  refine ⟨⟨?_,hall⟩,congrArg Prod.fst hpair⟩
  intro h
  rw [h] at hpair
  have hh : blockPair [] = (1,0) := rfl
  rw [hh] at hpair
  have hz := congrArg Prod.snd hpair
  simp at hz
  omega

theorem coefficients_inverse (b : List ℕ) (hall : ∀ a ∈ b, 2 ≤ a)
    (fuel : ℕ) (hfuel : (blockPair b).2 ≤ fuel) :
    coefficients fuel (blockPair b).2 (blockPair b).1 = b := by
  induction b generalizing fuel with
  | nil => simp [blockPair,coefficients_zero]
  | cons a rest ih =>
    have ha := hall a (by simp)
    have hrest : ∀ c ∈ rest, 2 ≤ c := fun c hc => hall c (by simp [hc])
    let p := (blockPair rest).1
    let r := (blockPair rest).2
    have hlt : r < p := blockPair_lt rest hrest
    let q := a*p-r
    have hm := Nat.mul_le_mul_right p ha
    have hsub : r ≤ a*p := by omega
    have hp : 0 < p := by omega
    have hceil : (q+p-1)/p = a := by
      apply (Nat.div_eq_iff hp).2
      dsimp [q]
      omega
    have hr : a*p-q = r := by omega
    change p ≤ fuel at hfuel
    cases fuel with
    | zero => omega
    | succ fuel =>
      change coefficients (fuel+1) p q = a::rest
      rw [coefficients_step fuel p q (by omega),hceil,hr]
      rw [ih hrest fuel (by omega)]

theorem cf_complete : CFComplete := by
  intro b hb
  have hlt := blockPair_lt b hb.2
  have hg := blockPair_gcd b hb.2
  have hp : 0 < (blockPair b).2 := by
    cases b with
    | nil => exact (hb.1 rfl).elim
    | cons a rest =>
      change 0 < (blockPair rest).1
      have h := blockPair_lt rest (fun c hc => hb.2 c (by simp [hc]))
      omega
  change ∃ p, 0 < p ∧ p < (blockPair b).1 ∧ Nat.gcd p (blockPair b).1 = 1 ∧ coefficients (blockPair b).1 p (blockPair b).1 = b
  exact ⟨(blockPair b).2,hp,hlt,hg,coefficients_inverse b hb.2 _ (by omega)⟩

theorem minimum_exists_of_count (hcount : CountTransport) : MinimumExists := by
  classical
  intro k hk
  have hb : LegalBlock [k] := by simp [LegalBlock,hk]
  have hw : LegalWord [[k]] := by simpa [LegalWord] using hb
  have htotal : total [[k]] = k := by simp [total,blockDenominator]
  have hpos := legal_value_positive hw (by simp)
  have hcount' : partitionCount (wordValue [[k]]) = k := (hcount [[k]] hw).trans htotal
  have h : ∃ n : ℕ, 0 < n ∧ partitionCount n = k := ⟨_,hpos,hcount'⟩
  use Nat.find h
  exact ⟨(Nat.find_spec h).1,(Nat.find_spec h).2,
    fun m hm hmc => Nat.find_min' h ⟨hm,hmc⟩⟩

theorem divisor_test_of_transport (hcount : CountTransport) (htransport : MinimumTransport)
    (word : Word) (hne : word ≠ []) (hlegal : LegalWord word) :
    isLeastSolution (total word) (wordValue word) ↔
      (leastWord (total word)).map wordValue = some (wordValue word) :=
  divisor_test cf_valid cf_complete hcount htransport (minimum_exists_of_count hcount)
    word hne hlegal

end FibonacciMultiplicativity
