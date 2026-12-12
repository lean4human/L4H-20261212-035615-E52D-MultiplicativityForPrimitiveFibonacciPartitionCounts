import Mathlib

def wishpool_target_prop : Prop :=
  let fibWeight (i : ℕ) : ℕ := Nat.fib (i + 1)
  let partitionCount (n : ℕ) : ℕ :=
    ((Finset.Icc 1 n).powerset.filter (fun indices => indices.sum fibWeight = n)).card
  let isLeastSolution (k n : ℕ) : Prop :=
    0 < n ∧ partitionCount n = k ∧
      ∀ m : ℕ, 0 < m → partitionCount m = k → n ≤ m
  let blockDenominator (block : List ℕ) : ℕ :=
    (block.foldr
      (fun a (tail : ℕ × ℕ) => (a * tail.1 - tail.2, tail.1)) (1, 0)).1
  let wordValue (word : List (List ℕ)) : ℕ :=
    (word.foldl (fun (state : ℕ × ℕ) block =>
      let blockResult := block.foldl (fun (acc : ℕ × ℕ) a =>
        let offset := acc.1 + 2 * (a - 1)
        (offset, acc.2 + fibWeight (offset + 1))) state
      (blockResult.1 + 1, blockResult.2)) (0, 0)).2
  let coefficients : ℕ → ℕ → ℕ → List ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ) (fun _ _ => []) (fun _ smaller numerator denominator =>
      if numerator = 0 then [] else
        let a := (denominator + numerator - 1) / numerator
        a :: smaller (a * numerator - denominator) numerator)
  let prefer (candidate : List (List ℕ)) (current : Option (List (List ℕ))) :
      Option (List (List ℕ)) :=
    match current with
    | none => some candidate
    | some other => if wordValue candidate < wordValue other then some candidate else current
  let leastWord (total : ℕ) : Option (List (List ℕ)) :=
    let table := (List.range (total + 1)).foldl
      (fun (earlier : ℕ → Option (List (List ℕ))) d =>
        let bestAt :=
          if d = 1 then some []
          else if d < 2 ∨ total % d ≠ 0 then none
          else
            (List.range (d + 1)).foldl (fun best q =>
              if 2 ≤ q ∧ d % q = 0 then
                match earlier (d / q) with
                | none => best
                | some leftWord =>
                  (List.range q).foldl (fun current p =>
                    if 0 < p ∧ Nat.gcd p q = 1 then
                      prefer (leftWord ++ [coefficients q p q]) current
                    else current) best
              else best) none
        fun i => if i = d then bestAt else earlier i)
      (fun _ => none)
    table total
  ∀ word : List (List ℕ), word ≠ [] →
    (∀ block ∈ word, block ≠ [] ∧ (∀ a ∈ block, 2 ≤ a) ∧
      isLeastSolution (blockDenominator block) (wordValue [block])) →
    let total := (word.map blockDenominator).prod
    isLeastSolution total (wordValue word) ↔
      (leastWord total).map wordValue = some (wordValue word)
