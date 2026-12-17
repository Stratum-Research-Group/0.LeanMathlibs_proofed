import Foliation.AllRanks.Local.TerminalTower.SplittingEstimates

open Foliation.Curves.Local.Derivations Foliation.Curves.Local.ThickTowers Finset

universe u

namespace Foliation.AllRanks.Local.TerminalTower

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {ρ : ℕ} {gam : Fin ρ → ℝ}
  {D0 : Fin ρ → Derivation k Ω Ω} {abar : Fin ρ → Fin F.valueRank → Ω} {bbar : Fin ρ → Fin F.residueTrdeg → Ω}

namespace TerminalTowerSystem

variable (A : TerminalTowerSystem F ρ gam D0 abar bbar)

def blockFamilyToNat (f : Fin A.tower.numBlocks → ℝ) : ℕ → ℝ := fun l => if h : l < A.tower.numBlocks then f ⟨l, h⟩ else 0

theorem blockFamilyToNat_of_lt (f : Fin A.tower.numBlocks → ℝ) {l : ℕ} (h : l < A.tower.numBlocks) : A.blockFamilyToNat f l = f ⟨l, h⟩ := by
  simp [blockFamilyToNat, h]

def toCyclicBlockData (i : Fin ρ) : CyclicBlockData Ω where
  blockSize l := if h : l < A.tower.numBlocks then A.tower.blockLen ⟨l, h⟩ else 0
  elem l t := if h : l < A.tower.numBlocks then (if ht : t < A.tower.blockLen ⟨l, h⟩ then A.tower.generator ⟨l, h⟩ ⟨t, ht⟩ else 0) else 0
  β := A.blockFamilyToNat A.β
  coeff l t s := if h : l < A.tower.numBlocks then
        (if ht : t < A.tower.blockLen ⟨l, h⟩ then (if hs : s < A.tower.blockLen ⟨l, h⟩ then A.coeff i ⟨⟨l, h⟩, ⟨t, ht⟩⟩ ⟨s, hs⟩ else 0)
          else 0) else 0
  μ := A.blockFamilyToNat A.μ
  ε := A.blockFamilyToNat A.ε

variable (i : Fin ρ)

theorem toCyclicBlockData_blockSize {l : ℕ} (h : l < A.tower.numBlocks) : (A.toCyclicBlockData i).blockSize l = A.tower.blockLen ⟨l, h⟩ := by
  simp [toCyclicBlockData, h]

theorem toCyclicBlockData_elem {l t : ℕ} (h : l < A.tower.numBlocks) (ht : t < A.tower.blockLen ⟨l, h⟩) :
    (A.toCyclicBlockData i).elem l t = A.tower.generator ⟨l, h⟩ ⟨t, ht⟩ := by
  simp [toCyclicBlockData, h, ht]

theorem toCyclicBlockData_coeff {l t s : ℕ} (h : l < A.tower.numBlocks) (ht : t < A.tower.blockLen ⟨l, h⟩) (hs : s < A.tower.blockLen ⟨l, h⟩) :
    (A.toCyclicBlockData i).coeff l t s = A.coeff i ⟨⟨l, h⟩, ⟨t, ht⟩⟩ ⟨s, hs⟩ := by
  simp [toCyclicBlockData, h, ht, hs]

theorem toCyclicBlockData_blockFamily {l : ℕ} (h : l < A.tower.numBlocks) :
    (A.toCyclicBlockData i).blockFamily l = fun t => A.tower.generator ⟨l, h⟩ (Fin.cast (A.toCyclicBlockData_blockSize i h) t) := by
  funext t
  have ht : (t : ℕ) < A.tower.blockLen ⟨l, h⟩ := lt_of_lt_of_eq t.2 (A.toCyclicBlockData_blockSize i h)
  simp only [CyclicBlockData.blockFamily]
  rw [A.toCyclicBlockData_elem i h ht]; rfl

theorem range_toCyclicBlockData_blockFamily {l : ℕ} (h : l < A.tower.numBlocks) :
    Set.range ((A.toCyclicBlockData i).blockFamily l) = Set.range (A.tower.generator ⟨l, h⟩) := by
  rw [A.toCyclicBlockData_blockFamily i h]
  ext x
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨s, rfl⟩; exact ⟨Fin.cast (A.toCyclicBlockData_blockSize i h).symm s, by simp⟩

theorem toCyclicBlockData_level : ∀ l : ℕ, l ≤ A.tower.numBlocks → (A.toCyclicBlockData i).level (frameFieldAlgClosure F) l = A.tower.stageField F l
  | 0, _ => rfl
  | l + 1, hl => by
    have h : l < A.tower.numBlocks := by omega
    show relAlgClosureAdjoin ((A.toCyclicBlockData i).level (frameFieldAlgClosure F) l) (Set.range ((A.toCyclicBlockData i).blockFamily l)) = A.tower.stageField F (l + 1)
    rw [toCyclicBlockData_level l h.le, A.range_toCyclicBlockData_blockFamily i h]
    simp only [BlockTower.stageField, dif_pos h]

theorem toCyclicBlockData_nextComb {l t : ℕ} (h : l < A.tower.numBlocks) (ht : t < A.tower.blockLen ⟨l, h⟩) :
    (A.toCyclicBlockData i).nextComb l t = blockMatrixComb A.tower (A.coeff i) A.tower.elemAt ⟨⟨l, h⟩, ⟨t, ht⟩⟩ := by
  unfold CyclicBlockData.nextComb blockMatrixComb
  rw [A.toCyclicBlockData_blockSize i h, Finset.sum_range]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [A.toCyclicBlockData_coeff i h ht s.2, A.toCyclicBlockData_elem i h s.2]; rfl

theorem lieNextCondition_at_iff (E : Derivation k Ω Ω) (μf εf : Fin A.tower.numBlocks → ℝ) {l t : ℕ} (h : l < A.tower.numBlocks)
    (ht : t < A.tower.blockLen ⟨l, h⟩) (ω : BoundedDifferentials (frameFieldAlgClosure F)) :
    (ω - boundedDifferential (frameFieldAlgClosure F) (A.tower.elemAt ⟨⟨l, h⟩, ⟨t, ht⟩⟩) ∈ spanDifferentials (frameFieldAlgClosure F) (A.tower.stageField F l) →
      A.tower.breadthAt F ⟨⟨l, h⟩, ⟨t, ht⟩⟩ - ((εf ⟨l, h⟩ : ℝ) : EReal) < differentialVal (frameFieldAlgClosure F) ω →
      A.tower.breadthAt F ⟨⟨l, h⟩, ⟨t, ht⟩⟩ + ((μf ⟨l, h⟩ : ℝ) : EReal) ≤
        differentialVal (A.tower.stageField F l) (restrictForm (frameFieldAlgClosure F) (A.tower.stageField F l) (lieDerivative (frameFieldAlgClosure F) E ω) -
                       boundedDifferential (A.tower.stageField F l) (blockMatrixComb A.tower (A.coeff i) A.tower.elemAt ⟨⟨l, h⟩, ⟨t, ht⟩⟩))) ↔
    (ω - boundedDifferential (frameFieldAlgClosure F) ((A.toCyclicBlockData i).elem l t) ∈ spanDifferentials (frameFieldAlgClosure F) ((A.toCyclicBlockData i).level (frameFieldAlgClosure F) l) →
      (((A.toCyclicBlockData i).β l - A.blockFamilyToNat εf l : ℝ) : EReal) < differentialVal (frameFieldAlgClosure F) ω →
      (((A.toCyclicBlockData i).β l + A.blockFamilyToNat μf l : ℝ) : EReal) ≤
        differentialVal ((A.toCyclicBlockData i).level (frameFieldAlgClosure F) l) (restrictForm (frameFieldAlgClosure F) ((A.toCyclicBlockData i).level (frameFieldAlgClosure F) l) (lieDerivative (frameFieldAlgClosure F) E ω) -
                       boundedDifferential ((A.toCyclicBlockData i).level (frameFieldAlgClosure F) l) ((A.toCyclicBlockData i).nextComb l t))) := by
  have hb := A.breadth_eq ⟨⟨l, h⟩, ⟨t, ht⟩⟩
  rw [A.toCyclicBlockData_level i l h.le, A.toCyclicBlockData_elem i h ht, A.toCyclicBlockData_nextComb i h ht, A.blockFamilyToNat_of_lt εf h,
    A.blockFamilyToNat_of_lt μf h, hb]
  simp only [toCyclicBlockData, A.blockFamilyToNat_of_lt A.β h, BlockTower.elemAt, EReal.coe_sub, EReal.coe_add]

theorem lieNextCondition_iff_lieNextBound (E : Derivation k Ω Ω) (μf εf : Fin A.tower.numBlocks → ℝ) :
    A.LieNextCondition i E μf εf ↔ LieNextBound F (frameFieldAlgClosure F) E (A.toCyclicBlockData i) (A.blockFamilyToNat μf) (A.blockFamilyToNat εf) A.tower.numBlocks := by
  constructor
  · intro H l hl t ht ω
    have ht' : t < A.tower.blockLen ⟨l, hl⟩ := by rwa [A.toCyclicBlockData_blockSize i hl] at ht
    exact (A.lieNextCondition_at_iff i E μf εf hl ht' ω).mp (H ⟨⟨l, hl⟩, ⟨t, ht'⟩⟩ ω)
  · rintro H ⟨⟨l, hl⟩, ⟨t, ht⟩⟩ ω
    have ht' : t < (A.toCyclicBlockData i).blockSize l := by rwa [A.toCyclicBlockData_blockSize i hl]
    exact (A.lieNextCondition_at_iff i E μf εf hl ht ω).mpr (H l hl t ht' ω)

theorem blockConditionsWithCoeff_toCyclicBlockData : BlockConditionsWithCoeff F (frameFieldAlgClosure F) (A.toCyclicBlockData i) A.tower.numBlocks := by
  intro l hl
  have h : l < A.tower.numBlocks := hl
  have e := A.toCyclicBlockData_blockSize i h
  have hyt : ∀ t : Fin ((A.toCyclicBlockData i).blockSize l),
      (A.toCyclicBlockData i).elem l t = A.tower.generator ⟨l, h⟩ ⟨t, lt_of_lt_of_eq t.2 e⟩ := fun t =>
    A.toCyclicBlockData_elem i h (lt_of_lt_of_eq t.2 e)
  have hβ : (A.toCyclicBlockData i).β l = A.β ⟨l, h⟩ := A.blockFamilyToNat_of_lt A.β h
  have hB1 : ∀ t : Fin ((A.toCyclicBlockData i).blockSize l), breadth ((A.toCyclicBlockData i).level (frameFieldAlgClosure F) l) ((A.toCyclicBlockData i).elem l t) =
      (((A.toCyclicBlockData i).β l : ℝ) : EReal) := fun t => by
    rw [A.toCyclicBlockData_level i l h.le, hyt t, hβ]
    exact A.breadth_eq ⟨⟨l, h⟩, ⟨t, lt_of_lt_of_eq t.2 e⟩⟩
  refine ⟨?_, hB1, ?_, fun t => ?_, fun t s => ?_, ?_, ?_⟩
  · rw [A.toCyclicBlockData_level i l h.le, A.toCyclicBlockData_blockFamily i h, isBreadthBlock_comp_finCast_iff]
    exact A.maxThick.1 ⟨l, h⟩
  · have h2 := (A.orthogonal_differentials ⟨l, h⟩).2
    rw [A.toCyclicBlockData_level i l h.le]
    have : (fun t : Fin ((A.toCyclicBlockData i).blockSize l) => boundedDifferential (A.tower.stageField F l) ((A.toCyclicBlockData i).elem l t)) =
        fun t => boundedDifferential (A.tower.stageField F l) (A.tower.generator ⟨l, h⟩ (Fin.cast e t)) := by
      funext t; rw [hyt t]; rfl
    rw [this]
    exact (isValuationOrthogonal_comp_finCast_iff e (fun t => boundedDifferential (A.tower.stageField F l) (A.tower.generator ⟨l, h⟩ t))).mpr h2
  · rw [← hB1 t, A.toCyclicBlockData_level i l h.le, hyt t]
    have := (A.orthogonal_differentials ⟨l, h⟩).1 ⟨t, lt_of_lt_of_eq t.2 e⟩
    rw [this]; rfl
  · simp only [toCyclicBlockData]
    split_ifs
    · exact A.coeff_mem_residueCoordAlgClosure i _ _
    all_goals exact zero_mem _
  · show 0 < A.blockFamilyToNat A.μ l
    rw [A.blockFamilyToNat_of_lt A.μ h]; exact A.μ_pos _
  · show 0 < A.blockFamilyToNat A.ε l
    rw [A.blockFamilyToNat_of_lt A.ε h]; exact A.ε_pos _

end TerminalTowerSystem

end

end Foliation.AllRanks.Local.TerminalTower
