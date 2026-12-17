import Foliation.AllRanks.Local.TerminalTower.BreadthBlockAtLevel

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers

universe u

namespace Foliation.AllRanks.Local.TerminalTower

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω}

def BlockConditionsAt (M : IntermediateField k Ω) (q : ℕ) (y : ℕ → Ω) (β μ ε : ℝ) : Prop :=
  IsBreadthBlock K M (fun t : Fin q => y t) ∧ (∀ t : Fin q, breadth M (y t) = ((β : ℝ) : EReal)) ∧
    IsValuationOrthogonal M (fun t : Fin q => boundedDifferential M (y t)) ∧ (∀ t : Fin q, differentialVal M (boundedDifferential M (y t)) = ((β : ℝ) : EReal)) ∧
    0 < μ ∧ 0 < ε

theorem blockConditions_iff {F : MonomialFrame K} {L : IntermediateField k Ω} {C : CyclicBlockData Ω} {m : ℕ} :
    BlockConditions F L C m ↔ ∀ l < m, BlockConditionsAt (K := K) (C.level L l) (C.blockSize l) (C.elem l) (C.β l) (C.μ l) (C.ε l) := Iff.rfl

def LieNextBoundAt (F : MonomialFrame K) (E : Derivation k Ω Ω) (M : IntermediateField k Ω) (q : ℕ) (y : ℕ → Ω) (β : ℝ)
    (c : ℕ → ℕ → Ω) (μ ε : ℝ) : Prop :=
  ∀ t < q, ∀ ω : BoundedDifferentials (frameFieldAlgClosure F), ω - boundedDifferential (frameFieldAlgClosure F) (y t) ∈ spanDifferentials (frameFieldAlgClosure F) M →
    ((β - ε : ℝ) : EReal) < differentialVal (frameFieldAlgClosure F) ω →
    ((β + μ : ℝ) : EReal) ≤ differentialVal M (restrictForm (frameFieldAlgClosure F) M (lieDerivative (frameFieldAlgClosure F) E ω) - boundedDifferential M (∑ s ∈ Finset.range q, c t s * y s))

theorem lieNextBound_withCoeff_iff {F : MonomialFrame K} {E : Derivation k Ω Ω} {C : CyclicBlockData Ω} {c : ℕ → ℕ → ℕ → Ω} {m : ℕ} :
    LieNextBound F (frameFieldAlgClosure F) E (withCoeff C c) C.μ C.ε m ↔
      ∀ l < m, LieNextBoundAt F E (C.level (frameFieldAlgClosure F) l) (C.blockSize l) (C.elem l) (C.β l) (c l) (C.μ l) (C.ε l) := by
  constructor
  · intro h l hl
    have := h l hl
    rw [level_withCoeff] at this
    exact this
  · intro h l hl
    have := h l hl
    show ∀ t < C.blockSize l, ∀ ω : BoundedDifferentials (frameFieldAlgClosure F), ω - boundedDifferential (frameFieldAlgClosure F) (C.elem l t) ∈ spanDifferentials (frameFieldAlgClosure F) ((withCoeff C c).level (frameFieldAlgClosure F) l) → _
    rw [level_withCoeff]
    exact this

theorem level_congr (C C' : CyclicBlockData Ω) (L : IntermediateField k Ω) (m : ℕ)
    (h : ∀ l < m, C'.blockSize l = C.blockSize l ∧ C'.elem l = C.elem l) : ∀ l ≤ m, C'.level L l = C.level L l := by
  intro l
  induction l with
  | zero => intro _; rfl
  | succ l ih =>
    intro hl
    obtain ⟨hq, hy⟩ := h l (by omega)
    rw [level_succ_eq_relAlgClosureAdjoin, level_succ_eq_relAlgClosureAdjoin, ih (by omega)]
    have e1 : Set.range (C'.blockFamily l) = C'.elem l '' {s | s < C'.blockSize l} := range_seq_fin _ _
    have e2 : Set.range (C.blockFamily l) = C.elem l '' {s | s < C.blockSize l} := range_seq_fin _ _
    rw [e1, e2, hq, hy]

variable {F : MonomialFrame K} {ρ : ℕ} {gam : Fin ρ → ℝ} {Dp : Fin ρ → Derivation k Ω Ω} {τ : ℝ}

theorem breadth_top_or_exists_extension (H : TowerHypotheses F ρ gam Dp τ) {C : CyclicBlockData Ω} {cs : Fin ρ → ℕ → ℕ → ℕ → Ω}
    {g : ℕ → ℕ → ℝ} {m : ℕ} (hS : BlockAndLieNextConditionsAll F ρ gam Dp C cs g m) :
    (∀ z ∈ K, breadth (C.level (frameFieldAlgClosure F) m) z = ⊤) ∨
      ∃ (C' : CyclicBlockData Ω) (cs' : Fin ρ → ℕ → ℕ → ℕ → Ω) (g' : ℕ → ℕ → ℝ),
        BlockAndLieNextConditionsAll F ρ gam Dp C' cs' g' (m + 1) := by
  classical
  by_cases hall : ∀ z ∈ K, breadth (C.level (frameFieldAlgClosure F) m) z = ⊤
  · exact Or.inl hall
  · right
    push Not at hall
    obtain ⟨y0, hy0, hbr⟩ := hall
    obtain ⟨q, y, β, c, μ, ε, gg, hblk, hbr', horth, hv, hμ, hε, hcκ, hH, hgg⟩ :=
      Foliation.AllRanks.Local.TerminalTower.exists_breadthBlock_at_level H hS y0 hy0 hbr
    let C' : CyclicBlockData Ω := ⟨fun l => if l = m then q else C.blockSize l, fun l => if l = m then y else C.elem l,
      fun l => if l = m then β else C.β l, C.coeff,
      fun l => if l = m then μ else C.μ l, fun l => if l = m then ε else C.ε l⟩
    let cs' : Fin ρ → ℕ → ℕ → ℕ → Ω := fun i l => if l = m then c i else cs i l
    let g' : ℕ → ℕ → ℝ := fun l => if l = m then gg else g l
    have hlev : ∀ l ≤ m, C'.level (frameFieldAlgClosure F) l = C.level (frameFieldAlgClosure F) l :=
      level_congr C C' (frameFieldAlgClosure F) m (fun l hl => by simp [C', Nat.ne_of_lt hl])
    refine ⟨C', cs', g', ?_, ?_, ?_, ?_⟩
    · rw [blockConditions_iff]
      intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h | h
      · have := (blockConditions_iff.mp hS.1) l h
        rw [hlev l h.le]
        simp only [C', if_neg (Nat.ne_of_lt h)]
        exact this
      · subst h
        rw [hlev l le_rfl]
        simp only [C', if_true]
        exact ⟨hblk, hbr', horth, hv, hμ, hε⟩
    · intro i l hl t s
      by_cases h : l = m
      · simp only [cs', if_pos h]; exact hcκ i t s
      · simp only [cs', if_neg h]; exact hS.2.1 i l (by omega) t s
    · intro i
      rw [lieNextBound_withCoeff_iff]
      intro l hl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hl with h | h
      · have := (lieNextBound_withCoeff_iff.mp (hS.2.2.1 i)) l h
        rw [hlev l h.le]
        simp only [C', cs', if_neg (Nat.ne_of_lt h)]
        exact this
      · subst h
        rw [hlev l le_rfl]
        simp only [C', cs', if_true]
        exact hH i
    · intro l hl t ht
      by_cases h : l = m
      · subst h
        simp only [C', g', if_true] at ht ⊢
        exact hgg t ht
      · simp only [C', g', if_neg h] at ht ⊢
        exact hS.2.2.2 l (by omega) t ht

def emptyCyclicBlockData : CyclicBlockData Ω := ⟨fun _ => 0, fun _ _ => 0, fun _ => 0, fun _ _ _ => 0, fun _ => 0, fun _ => 0⟩

theorem exists_cyclicData_breadth_top (H : TowerHypotheses F ρ gam Dp τ) (Tn : BlockTower Ω) (hTn : Tn.IsMaximalThick F) :
    ∃ (C : CyclicBlockData Ω) (cs : Fin ρ → ℕ → ℕ → ℕ → Ω) (g : ℕ → ℕ → ℝ) (J : ℕ),
      BlockAndLieNextConditionsAll F ρ gam Dp C cs g J ∧ ∀ z ∈ K, breadth (C.level (frameFieldAlgClosure F) J) z = ⊤ := by
  classical
  have key : ∀ n, (∃ (C : CyclicBlockData Ω) (cs : Fin ρ → ℕ → ℕ → ℕ → Ω) (g : ℕ → ℕ → ℝ) (J : ℕ),
      BlockAndLieNextConditionsAll F ρ gam Dp C cs g J ∧ ∀ z ∈ K, breadth (C.level (frameFieldAlgClosure F) J) z = ⊤) ∨
      ∃ (C : CyclicBlockData Ω) (cs : Fin ρ → ℕ → ℕ → ℕ → Ω) (g : ℕ → ℕ → ℝ), BlockAndLieNextConditionsAll F ρ gam Dp C cs g n := by
    intro n
    induction n with
    | zero => exact Or.inr ⟨emptyCyclicBlockData, fun _ _ _ _ => 0, fun _ _ => 0, blockAndLieNextConditionsAll_zero _ _ _⟩
    | succ n ih =>
      rcases ih with h | ⟨C, cs, g, hC⟩
      · exact Or.inl h
      · rcases breadth_top_or_exists_extension H hC with h | ⟨C', cs', g', hC'⟩
        · exact Or.inl ⟨C, cs, g, n, hC, h⟩
        · exact Or.inr ⟨C', cs', g', hC'⟩
  rcases key (Tn.numElems + 1) with h | ⟨C, cs, g, hC⟩
  · exact h
  · have := le_numElems_of_blockConditions H.omegaFacts hC.1 Tn hTn; omega

def towerOfData (C : CyclicBlockData Ω) (J : ℕ) : BlockTower Ω := ⟨J, fun b => C.blockSize b, fun b t => C.elem b t⟩

theorem towerOfData_L (F : MonomialFrame K) (C : CyclicBlockData Ω) (J : ℕ) :
    ∀ j ≤ J, (towerOfData C J).stageField F j = C.level (frameFieldAlgClosure F) j
  | 0, _ => rfl
  | j + 1, h => by
    rw [BlockTower.L_succ_of_lt (towerOfData C J) F (show j < (towerOfData C J).numBlocks from by show j < J; omega),
      towerOfData_L F C J j (by omega), level_succ_eq_relAlgClosureAdjoin]
    rfl

end

end Foliation.AllRanks.Local.TerminalTower
