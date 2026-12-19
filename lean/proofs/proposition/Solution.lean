import Target
import WordEncoding

open FibonacciMultiplicativity

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  dsimp only
  intro word hne hblocks
  change isLeastSolution (total word) (wordValue word) ↔
    (leastWord (total word)).map wordValue = some (wordValue word)
  apply divisor_test_of_transport count_transport minimum_transport word hne
  intro block hb
  exact ⟨(hblocks block hb).1,(hblocks block hb).2.1⟩
