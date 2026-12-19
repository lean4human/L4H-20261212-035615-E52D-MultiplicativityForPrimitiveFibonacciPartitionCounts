import Normalization

namespace FibonacciMultiplicativity
open LucasFarey

def wordState (w : Word) : ℕ × ℕ := w.foldl blockStep (0,0)

theorem block_append_even (w : Word) (b : List ℕ) (a : ℕ) (_ha : 2≤ a) :
    wordState (w++[b++[a]]) = advance (wordState (w++[b])) (2*(a-1)) := by
  unfold wordState
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,blockStep,letterStep,advance,fibWeight,f]
  apply Prod.ext <;> dsimp
  · omega
  · congr 2
    omega

theorem word_append_odd (w : Word) (a : ℕ) (_ha : 2≤ a) :
    wordState (w++[[a]]) = advance (wordState w) (2*(a-1)+1) := by
  unfold wordState
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,blockStep,letterStep,advance,fibWeight,f]
  apply Prod.ext <;> dsimp
  · omega
  · congr 2

theorem encode_normalized (j : ℕ) (gs : List ℕ) (hj : 3≤ j) (hodd : j%2=1)
    (hg : goodGaps gs) : ∃ w : Word, LegalWord w ∧ w≠[] ∧ wordState w=gapState j gs := by
  induction gs using List.reverseRecOn with
  | nil =>
    let a := (j+1)/2
    have ha : 2≤ a := by dsimp [a]; omega
    refine ⟨[[a]],?_,by simp,?_⟩
    · simp [LegalWord,LegalBlock,ha]
    · unfold wordState gapState
      simp only [List.foldl_cons,List.foldl_nil,blockStep,letterStep,fibWeight,f,Nat.zero_add]
      have he : 2*(a-1)+1=j := by dsimp [a]; omega
      rw [he]
  | append_singleton preGaps g ih =>
    have hpreGaps : goodGaps preGaps := fun a ha => hg a (List.mem_append_left _ ha)
    have hhead : 2≤ g := hg g (by simp)
    obtain ⟨w,hw,hwne,hstate⟩ := ih hpreGaps
    have hgap : gapState j (preGaps++[g]) = advance (gapState j preGaps) g := by simp [gapState,List.foldl_append]
    let a := g/2+1
    have ha : 2≤ a := by dsimp [a]; omega
    by_cases hpar : g%2=1
    · have he : g=2*(a-1)+1 := by dsimp [a]; omega
      refine ⟨w++[[a]],legal_append hw (by simp [LegalBlock,ha]),by simp,?_⟩
      rw [word_append_odd w a ha,hstate,hgap,←he]
    · have he : g=2*(a-1) := by dsimp [a]; omega
      obtain ⟨pre,b,rfl⟩ := snoc_exists hwne
      have hpre : LegalWord pre := fun c hc => hw c (List.mem_append_left _ hc)
      have hb : LegalBlock b := hw b (by simp)
      have hb' : LegalBlock (b++[a]) := by
        refine ⟨by simp,?_⟩
        intro c hc
        rcases List.mem_append.mp hc with h | h
        · exact hb.2 c h
        · rw [List.mem_singleton.mp h]
          exact ha
      refine ⟨pre++[b++[a]],legal_append hpre hb',by simp,?_⟩
      rw [block_append_even pre b a ha,hstate,hgap,←he]

theorem minimum_transport : MinimumTransport := by
  intro k n hk hn
  obtain ⟨j,gs,hj,hodd,hg,he⟩ := normalized_representation k n hk hn
  obtain ⟨w,hw,_,hstate⟩ := encode_normalized j gs hj hodd hg
  have hv : wordValue w=n := by
    change (wordState w).2=n
    rw [hstate,he]
  have htotal := count_transport w hw
  rw [hv,hn.2.1] at htotal
  exact ⟨w,⟨hw,htotal.symm⟩,hv⟩

end FibonacciMultiplicativity
