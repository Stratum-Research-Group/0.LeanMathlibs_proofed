import Foliation.AllRanks.Local.DenseTowers.SplittingStructure
import Foliation.AllRanks.Local.DenseTowers.AdaptedTowerStatement

open scoped NNReal
open Foliation.Curves.Local.Derivations

universe u

namespace Foliation.AllRanks.Local.DenseTowers

open Curves.Local.ThickTowers

noncomputable section

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K} {D : Derivation k Ω Ω}

theorem isBreadthBlock_comp_finCast {L : IntermediateField k Ω} {q q' : ℕ} (e : q = q') (y : Fin q' → Ω) :
    IsBreadthBlock K L (fun t : Fin q => y (Fin.cast e t)) ↔ IsBreadthBlock K L y := by
  subst e; rfl

theorem orth_comp_finCast {L : IntermediateField k Ω} {q q' : ℕ} (e : q = q') (ω : Fin q' → BoundedDifferentials L) :
    IsValuationOrthogonal L (fun t : Fin q => ω (Fin.cast e t)) ↔ IsValuationOrthogonal L ω := by
  subst e; rfl

namespace AdaptedTowerData

variable (A : AdaptedTowerData F D)

def toCyclicBlockSetting : CyclicBlockSetting K := ⟨A.tieField, A.fixedSplitting, A.φ', A.τ / 2⟩

def toCyclicBlockData : CyclicBlockData Ω where
  length l := if h : A.tieLength + l < A.tower.numBlocks then A.tower.blockLen ⟨A.tieLength + l, h⟩ else 0
  elem l t := if h : A.tieLength + l < A.tower.numBlocks then
       (if ht : t < A.tower.blockLen ⟨A.tieLength + l, h⟩ then A.tower.generator ⟨A.tieLength + l, h⟩ ⟨t, ht⟩ else 0) else 0
  β l := if h : A.tieLength + l < A.tower.numBlocks then A.β ⟨A.tieLength + l, h⟩ else 0
  coeff l t := if h : A.tieLength + l < A.tower.numBlocks then
        (if ht : t < A.tower.blockLen ⟨A.tieLength + l, h⟩ then A.blockConst ⟨⟨A.tieLength + l, h⟩, ⟨t, ht⟩⟩ else 0) else 0
  μ l := if h : A.tieLength + l < A.tower.numBlocks then A.μ ⟨A.tieLength + l, h⟩ else 0
  ε l := if h : A.tieLength + l < A.tower.numBlocks then A.ε ⟨A.tieLength + l, h⟩ else 0

theorem toCyclicBlockData_q {l : ℕ} (h : A.tieLength + l < A.tower.numBlocks) : A.toCyclicBlockData.length l = A.tower.blockLen ⟨A.tieLength + l, h⟩ := by
  simp [toCyclicBlockData, h]

theorem toCyclicBlockData_y {l t : ℕ} (h : A.tieLength + l < A.tower.numBlocks) (ht : t < A.tower.blockLen ⟨A.tieLength + l, h⟩) :
    A.toCyclicBlockData.elem l t = A.tower.generator ⟨A.tieLength + l, h⟩ ⟨t, ht⟩ := by
  simp [toCyclicBlockData, h, ht]

theorem toCyclicBlockData_c {l t : ℕ} (h : A.tieLength + l < A.tower.numBlocks) (ht : t < A.tower.blockLen ⟨A.tieLength + l, h⟩) :
    A.toCyclicBlockData.coeff l t = A.blockConst ⟨⟨A.tieLength + l, h⟩, ⟨t, ht⟩⟩ := by
  simp [toCyclicBlockData, h, ht]

theorem toCyclicBlockData_β {l : ℕ} (h : A.tieLength + l < A.tower.numBlocks) : A.toCyclicBlockData.β l = A.β ⟨A.tieLength + l, h⟩ := by
  simp [toCyclicBlockData, h]

theorem toCyclicBlockData_μ {l : ℕ} (h : A.tieLength + l < A.tower.numBlocks) : A.toCyclicBlockData.μ l = A.μ ⟨A.tieLength + l, h⟩ := by
  simp [toCyclicBlockData, h]

theorem toCyclicBlockData_ε {l : ℕ} (h : A.tieLength + l < A.tower.numBlocks) : A.toCyclicBlockData.ε l = A.ε ⟨A.tieLength + l, h⟩ := by
  simp [toCyclicBlockData, h]

theorem toCyclicBlockData_yb {l : ℕ} (h : A.tieLength + l < A.tower.numBlocks) :
    A.toCyclicBlockData.block l = fun t => A.tower.generator ⟨A.tieLength + l, h⟩ (Fin.cast (A.toCyclicBlockData_q h) t) := by
  funext t
  have ht : (t : ℕ) < A.tower.blockLen ⟨A.tieLength + l, h⟩ := lt_of_lt_of_eq t.2 (A.toCyclicBlockData_q h)
  simp only [CyclicBlockData.block]
  rw [A.toCyclicBlockData_y h ht]; rfl

theorem range_toCyclicBlockData_yb {l : ℕ} (h : A.tieLength + l < A.tower.numBlocks) :
    Set.range (A.toCyclicBlockData.block l) = Set.range (A.tower.generator ⟨A.tieLength + l, h⟩) := by
  rw [A.toCyclicBlockData_yb h]
  ext x
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨_, rfl⟩
  · rintro ⟨s, rfl⟩; exact ⟨Fin.cast (A.toCyclicBlockData_q h).symm s, by simp⟩

theorem toCyclicBlockData_lev : ∀ l : ℕ, A.tieLength + l ≤ A.tower.numBlocks → A.toCyclicBlockData.levelField A.tieField l = A.tower.stageField F (A.tieLength + l)
  | 0, _ => rfl
  | l + 1, hl => by
    have h : A.tieLength + l < A.tower.numBlocks := by omega
    show relAlgClosureAdjoin (A.toCyclicBlockData.levelField A.tieField l) (Set.range (A.toCyclicBlockData.block l)) = A.tower.stageField F (A.tieLength + l + 1)
    rw [toCyclicBlockData_lev l h.le, A.range_toCyclicBlockData_yb h]
    simp only [BlockTower.stageField, dif_pos h]

theorem toCyclicBlockData_next {l t : ℕ} (h : A.tieLength + l < A.tower.numBlocks) (ht : t < A.tower.blockLen ⟨A.tieLength + l, h⟩) :
    A.toCyclicBlockData.cyclicSuccessor F A.φ' l t = nextTowerElem F A.tower A.blockConst A.φ' ⟨⟨A.tieLength + l, h⟩, ⟨t, ht⟩⟩ := by
  unfold CyclicBlockData.cyclicSuccessor nextTowerElem
  rw [A.toCyclicBlockData_q h]
  by_cases h1 : t + 1 < A.tower.blockLen ⟨A.tieLength + l, h⟩
  · rw [if_pos h1, dif_pos h1, A.toCyclicBlockData_y h h1]
  · rw [if_neg h1, dif_neg h1, Finset.sum_range]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [A.toCyclicBlockData_c h s.2, A.toCyclicBlockData_y h s.2]

def shiftBlockFamily (f : Fin A.tower.numBlocks → ℝ) : ℕ → ℝ := fun l => if h : A.tieLength + l < A.tower.numBlocks then f ⟨A.tieLength + l, h⟩ else 0

theorem shiftBlockFamily_of_lt (f : Fin A.tower.numBlocks → ℝ) {l : ℕ} (h : A.tieLength + l < A.tower.numBlocks) :
    A.shiftBlockFamily f l = f ⟨A.tieLength + l, h⟩ := by simp [shiftBlockFamily, h]

theorem toCyclicBlockData_μ_eq_shift : A.toCyclicBlockData.μ = A.shiftBlockFamily A.μ := rfl
theorem toCyclicBlockData_ε_eq_shift : A.toCyclicBlockData.ε = A.shiftBlockFamily A.ε := rfl

def LieDerivativeBoundsFor (E : Derivation k Ω Ω) (μ ε : Fin A.tower.numBlocks → ℝ) : Prop :=
  ∀ p : A.tower.Index, A.tieLength ≤ p.1.val → ∀ ω : BoundedDifferentials A.tieField,
    ω - boundedDifferential A.tieField (A.tower.elemAt p) ∈ spanDifferentials A.tieField (A.tower.stageField F p.1) →
    A.tower.breadthAt F p - ((ε p.1 : ℝ) : EReal) < differentialVal A.tieField ω →
    A.tower.breadthAt F p + ((A.φ' + μ p.1 : ℝ) : EReal) ≤
      differentialVal (A.tower.stageField F p.1) (restrictForm A.tieField (A.tower.stageField F p.1) (lieDerivative A.tieField E ω) -
                     boundedDifferential (A.tower.stageField F p.1) (nextTowerElem F A.tower A.blockConst A.φ' p))

theorem hS_eq_lieDerivativeBoundsFor : A.LieDerivativeBounds = A.LieDerivativeBoundsFor A.fixedSplitting A.μ A.ε := rfl

theorem lieDerivativeBoundsFor_at_iff_cyclicLieEstimate_at (E : Derivation k Ω Ω) (μ ε : Fin A.tower.numBlocks → ℝ) {l t : ℕ} (h : A.tieLength + l < A.tower.numBlocks)
    (ht : t < A.tower.blockLen ⟨A.tieLength + l, h⟩) (ω : BoundedDifferentials A.tieField) :
    (ω - boundedDifferential A.tieField (A.tower.elemAt ⟨⟨A.tieLength + l, h⟩, ⟨t, ht⟩⟩) ∈ spanDifferentials A.tieField (A.tower.stageField F (A.tieLength + l)) →
      A.tower.breadthAt F ⟨⟨A.tieLength + l, h⟩, ⟨t, ht⟩⟩ - ((ε ⟨A.tieLength + l, h⟩ : ℝ) : EReal) < differentialVal A.tieField ω →
      A.tower.breadthAt F ⟨⟨A.tieLength + l, h⟩, ⟨t, ht⟩⟩ + ((A.φ' + μ ⟨A.tieLength + l, h⟩ : ℝ) : EReal) ≤
        differentialVal (A.tower.stageField F (A.tieLength + l)) (restrictForm A.tieField (A.tower.stageField F (A.tieLength + l)) (lieDerivative A.tieField E ω) -
                       boundedDifferential (A.tower.stageField F (A.tieLength + l)) (nextTowerElem F A.tower A.blockConst A.φ' ⟨⟨A.tieLength + l, h⟩, ⟨t, ht⟩⟩))) ↔
    (ω - boundedDifferential A.tieField (A.toCyclicBlockData.elem l t) ∈ spanDifferentials A.tieField (A.toCyclicBlockData.levelField A.tieField l) →
      ((A.toCyclicBlockData.breadth A.φ' l t - A.shiftBlockFamily ε l : ℝ) : EReal) < differentialVal A.tieField ω →
      ((A.toCyclicBlockData.breadth A.φ' l t + A.φ' + A.shiftBlockFamily μ l : ℝ) : EReal) ≤
        differentialVal (A.toCyclicBlockData.levelField A.tieField l) (restrictForm A.tieField (A.toCyclicBlockData.levelField A.tieField l) (lieDerivative A.tieField E ω) -
                       boundedDifferential (A.toCyclicBlockData.levelField A.tieField l) (A.toCyclicBlockData.cyclicSuccessor F A.φ' l t))) := by
  have hb := A.breadth_eq ⟨⟨A.tieLength + l, h⟩, ⟨t, ht⟩⟩ (by simp)
  rw [A.toCyclicBlockData_lev l h.le, A.toCyclicBlockData_y h ht, A.toCyclicBlockData_next h ht, A.shiftBlockFamily_of_lt ε h, A.shiftBlockFamily_of_lt μ h, hb]
  simp only [CyclicBlockData.breadth, A.toCyclicBlockData_β h, BlockTower.elemAt]
  rw [EReal.coe_sub, show (A.β ⟨A.tieLength + l, h⟩ + (t : ℝ) * A.φ' + A.φ' + μ ⟨A.tieLength + l, h⟩ : ℝ) =
    (A.β ⟨A.tieLength + l, h⟩ + (t : ℝ) * A.φ') + (A.φ' + μ ⟨A.tieLength + l, h⟩) by ring]
  simp only [EReal.coe_add, EReal.coe_mul]

theorem lieDerivativeBoundsFor_iff_cyclicLieEstimate (E : Derivation k Ω Ω) (μ ε : Fin A.tower.numBlocks → ℝ) :
    A.LieDerivativeBoundsFor E μ ε ↔ CyclicLieEstimate F A.tieField E A.φ' A.toCyclicBlockData (A.shiftBlockFamily μ) (A.shiftBlockFamily ε) (A.tower.numBlocks - A.tieLength) := by
  constructor
  · intro H l hl t ht ω
    have h : A.tieLength + l < A.tower.numBlocks := by omega
    have ht' : t < A.tower.blockLen ⟨A.tieLength + l, h⟩ := by rwa [A.toCyclicBlockData_q h] at ht
    exact (A.lieDerivativeBoundsFor_at_iff_cyclicLieEstimate_at E μ ε h ht' ω).mp (H ⟨⟨A.tieLength + l, h⟩, ⟨t, ht'⟩⟩ (by simp) ω)
  · rintro H ⟨⟨b, hb⟩, ⟨t, ht⟩⟩ hib ω
    obtain ⟨l, rfl⟩ : ∃ l, b = A.tieLength + l := ⟨b - A.tieLength, by simp at hib; omega⟩
    have ht' : t < A.toCyclicBlockData.length l := by rwa [A.toCyclicBlockData_q hb]
    exact (A.lieDerivativeBoundsFor_at_iff_cyclicLieEstimate_at E μ ε hb ht ω).mpr (H l (by omega) t ht' ω)

theorem isAdapted_iff_cyclicLieEstimate :
    IsAdapted A ↔ CyclicLieEstimate F A.tieField A.fixedSplitting A.φ' A.toCyclicBlockData A.toCyclicBlockData.μ A.toCyclicBlockData.ε (A.tower.numBlocks - A.tieLength) :=
  A.lieDerivativeBoundsFor_iff_cyclicLieEstimate A.fixedSplitting A.μ A.ε

theorem blockConditionsUpTo_toCyclicBlockData : BlockConditionsUpTo F A.tieField A.φ' A.toCyclicBlockData (A.tower.numBlocks - A.tieLength) := by
  intro l hl
  have h : A.tieLength + l < A.tower.numBlocks := by omega
  have e := A.toCyclicBlockData_q h
  have hyt : ∀ t : Fin (A.toCyclicBlockData.length l),
      A.toCyclicBlockData.elem l t = A.tower.generator ⟨A.tieLength + l, h⟩ ⟨t, lt_of_lt_of_eq t.2 e⟩ := fun t =>
    A.toCyclicBlockData_y h (lt_of_lt_of_eq t.2 e)
  have hB1 : ∀ t : Fin (A.toCyclicBlockData.length l), breadth (A.toCyclicBlockData.levelField A.tieField l) (A.toCyclicBlockData.elem l t) =
      ((A.toCyclicBlockData.breadth A.φ' l t : ℝ) : EReal) := fun t => by
    rw [A.toCyclicBlockData_lev l h.le, hyt t]
    have := A.breadth_eq ⟨⟨A.tieLength + l, h⟩, ⟨t, lt_of_lt_of_eq t.2 e⟩⟩ (by simp)
    simp only [BlockTower.breadthAt, BlockTower.elemAt] at this
    rw [this]; simp [CyclicBlockData.breadth, A.toCyclicBlockData_β h]
  refine ⟨fun t => ?_, ?_, hB1, ?_, fun t => ?_, fun t => ?_, ?_, ?_⟩
  · rw [hyt t]; exact (A.maxThick.1 ⟨A.tieLength + l, h⟩).2.1 ⟨t, lt_of_lt_of_eq t.2 e⟩
  · rw [A.toCyclicBlockData_lev l h.le, A.toCyclicBlockData_yb h, isBreadthBlock_comp_finCast]
    exact A.maxThick.1 ⟨A.tieLength + l, h⟩
  · have h2 := (A.differentials_orthogonal ⟨A.tieLength + l, h⟩ (by simp)).2
    rw [A.toCyclicBlockData_lev l h.le]
    have : (fun t : Fin (A.toCyclicBlockData.length l) => boundedDifferential (A.tower.stageField F (A.tieLength + l)) (A.toCyclicBlockData.elem l t)) =
        fun t => boundedDifferential (A.tower.stageField F (A.tieLength + l)) (A.tower.generator ⟨A.tieLength + l, h⟩ (Fin.cast e t)) := by
      funext t; rw [hyt t]; rfl
    rw [this]
    exact (orth_comp_finCast e (fun t => boundedDifferential (A.tower.stageField F (A.tieLength + l)) (A.tower.generator ⟨A.tieLength + l, h⟩ t))).mpr h2
  · rw [← hB1 t, A.toCyclicBlockData_lev l h.le, hyt t]
    have := (A.differentials_orthogonal ⟨A.tieLength + l, h⟩ (by simp)).1 ⟨t, lt_of_lt_of_eq t.2 e⟩
    rw [this]; rfl
  · have h3 := A.blockConst_mem ⟨⟨A.tieLength + l, h⟩, ⟨t, lt_of_lt_of_eq t.2 e⟩⟩ (by simp)
    have hq : ((A.toCyclicBlockData.length l : ℕ) : ℝ) = (A.tower.blockLen ⟨A.tieLength + l, h⟩ : ℝ) := by exact_mod_cast e
    rw [A.toCyclicBlockData_c h (lt_of_lt_of_eq t.2 e), hq]
    exact h3
  · rw [A.toCyclicBlockData_μ h]; exact A.μ_pos _ (by simp)
  · rw [A.toCyclicBlockData_ε h]; exact A.ε_pos _ (by simp)

theorem isAdapted_iff_splittingStructureUpTo : IsAdapted A ↔ SplittingStructureUpTo K F A.toCyclicBlockSetting A.toCyclicBlockData (A.tower.numBlocks - A.tieLength) :=
  ⟨fun H => ⟨A.blockConditionsUpTo_toCyclicBlockData, A.isAdapted_iff_cyclicLieEstimate.mp H⟩, fun H => A.isAdapted_iff_cyclicLieEstimate.mpr H.2⟩

end AdaptedTowerData

end

end Foliation.AllRanks.Local.DenseTowers
