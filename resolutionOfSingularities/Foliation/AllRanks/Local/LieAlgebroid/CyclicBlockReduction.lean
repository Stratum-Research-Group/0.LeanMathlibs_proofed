import Foliation.AllRanks.Local.LieAlgebroid.LiftAndSlopeInequalities

universe u

namespace Foliation.AllRanks.Local.LieAlgebroid

open IsLocalRing Curves.Local.Derivations Curves.Local.ThickTowers Statement.RationalCharts Slicing Splitting

def ExistsUnitChartOfSlopeInequalities : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E) (ch : FrameAndBasisChoice D ρ), ch.IsAdmissible n → ImageLiesInContinuous D →
    ∀ bd : ResidueAlgebroidData ρ D.numBoundary ch.firstNormalRank ch.complementLength, bd.IsOfChoice ch → bd.toAlgebroid.IsLieRinehart → bd.firstNormalModule.IsFlat → bd.secondNormalModule.IsFlat →
    (∀ j l l', bd.secondConnectionMatrix j l l' ∈ D.residueField) → (∀ j l l', ch.complementDegreeClass l' ≠ ch.complementDegreeClass l + ch.basisDegreeClass j → bd.secondConnectionMatrix j l l' = 0) →
    ∀ (g : Fin ρ → Ω) (X : Derivation k E E), (∀ j, g j ∈ D.residueField) → (∀ j, ch.basisDegreeClass j ≠ 0 → g j = 0) →
      IsHomogeneousDerivation D 0 X → IsFoliationLogDerivation D X → HasResidueCoordinates D ch.basis X g → IsResidueDerivation D X (bd.toAlgebroid.anchor g) →

      bd.toAlgebroid.anchorOrder g < bd.toAlgebroid.horizontalOrder ch.frameOfResidueField g →

      CyclicSlopesExceedPhi bd.toAlgebroid bd.firstNormalModule g → CyclicSlopesExceedPhi bd.toAlgebroid bd.secondNormalModule g →
      ∃ (C : RationalChart D) (cg : Fin C.r → ℤ) (p0 : Fin C.c), IsSlicingWitness D C X 0 cg p0

theorem existsUnitChartOfPhiLtTau_of_slopeInequalities (h4 : ResidueConnectionsFlat.{u}) (hC : ExistsUnitChartOfSlopeInequalities.{u}) : ExistsUnitChartOfPhiLtTau.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D ch hok hIm bd hbd T₁ T₂ hT₁ hT₂ g hgK hg0 hlt
  obtain ⟨X, hh, htt, hfc, hanc⟩ := exists_isFoliationLogDerivation_lift_of_rational_degree_zero hok bd hbd g hgK hg0
  obtain ⟨hA, hf1, hf2, hhor, h1, h2⟩ := slope_inequalities_of_anchorOrder_lt_tau h4 hok hIm bd hbd T₁ T₂ hT₁ hT₂ g hlt
  obtain ⟨-, -, hfl⟩ := h4 k Ω E n ρ D ch hok hIm bd.anchor hbd.isResidueDerivation
  obtain ⟨hB2K, hB2deg, -⟩ := hfl bd hbd
  obtain ⟨C, cg, p0, h⟩ := hC k Ω E n ρ D ch hok hIm bd hbd hA hf1 hf2 hB2K hB2deg g X hgK hg0 hh htt hfc hanc hhor h1 h2
  exact ⟨C, X, cg, p0, h⟩

section Split

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E] [Algebra k E]

structure IsCyclicBlockCompletion (D : UniformizationData k Ω E) (X : Derivation k E E) {e' : ℕ} (nl : Fin e' → E)
    (bl : Fin e' → Fin D.numBoundary → ℤ) (pos blk : Fin e' → ℕ) (qlen : ℕ → ℕ) (α : ℕ → ℕ → Ω) : Prop where
  position_lt_length : ∀ l, pos l < qlen (blk l)
  existsUnique_position : ∀ l, ∀ j < qlen (blk l), ∃! l', blk l' = blk l ∧ pos l' = j
  degree_eq_of_same_block : ∀ l l', blk l = blk l' → gradingDegree D (bl l) = gradingDegree D (bl l')
  αKT : ∀ l, ∀ j < qlen (blk l), α (blk l) j ∈ D.residueField
  sub_next_mem : ∀ l l', blk l' = blk l → pos l' = pos l + 1 → MemMaxSqAddBoundary D (X (nl l) - nl l')
  last_eq_companion : ∀ l, pos l + 1 = qlen (blk l) → ∃ β : Fin e' → E, (∀ l', β l' ∈ D.boundaryNormalization) ∧
    (∀ l', blk l' ≠ blk l → β l' = 0) ∧ (∀ l', blk l' = blk l → IsResidue D (β l') (α (blk l) (pos l'))) ∧
    MemMaxSqAddBoundary D (X (nl l) + ∑ l', β l' * nl l')

end Split

def ExistsCyclicBlockCompletion : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E) (ch : FrameAndBasisChoice D ρ), ch.IsAdmissible n → ImageLiesInContinuous D →
    ∀ bd : ResidueAlgebroidData ρ D.numBoundary ch.firstNormalRank ch.complementLength, bd.IsOfChoice ch →
    (∀ j l l', bd.secondConnectionMatrix j l l' ∈ D.residueField) → (∀ j l l', ch.complementDegreeClass l' ≠ ch.complementDegreeClass l + ch.basisDegreeClass j → bd.secondConnectionMatrix j l l' = 0) →
    ∀ (g : Fin ρ → Ω) (X : Derivation k E E), (∀ j, g j ∈ D.residueField) → (∀ j, ch.basisDegreeClass j ≠ 0 → g j = 0) →
      IsHomogeneousDerivation D 0 X → IsFoliationLogDerivation D X → HasResidueCoordinates D ch.basis X g → IsResidueDerivation D X (bd.toAlgebroid.anchor g) →
      bd.toAlgebroid.anchorOrder g < bd.toAlgebroid.horizontalOrder ch.frameOfResidueField g → CyclicSlopesExceedPhi bd.toAlgebroid bd.secondNormalModule g →
      ∃ (nl : Fin ch.complementLength → E) (bl : Fin ch.complementLength → Fin D.numBoundary → ℤ) (pos blk : Fin ch.complementLength → ℕ) (qlen : ℕ → ℕ)
        (α : ℕ → ℕ → Ω), IsHomogeneousParameterCompletion D nl bl ∧ IsCyclicBlockCompletion D X nl bl pos blk qlen α ∧
        ∀ l, bd.toAlgebroid.anchorOrder g < cyclicSlope (fun j : Fin (qlen (blk l)) => α (blk l) j)

def ExistsUnitChartOfCyclicBlockCompletion : Prop :=
  ∀ (k Ω E : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
    [Algebra k E] (n ρ : ℕ) (D : UniformizationData k Ω E) (ch : FrameAndBasisChoice D ρ), ch.IsAdmissible n → ImageLiesInContinuous D →
    ∀ bd : ResidueAlgebroidData ρ D.numBoundary ch.firstNormalRank ch.complementLength, bd.IsOfChoice ch → bd.toAlgebroid.IsLieRinehart → bd.firstNormalModule.IsFlat → bd.secondNormalModule.IsFlat →
    ∀ (g : Fin ρ → Ω) (X : Derivation k E E), (∀ j, g j ∈ D.residueField) → (∀ j, ch.basisDegreeClass j ≠ 0 → g j = 0) →
      IsHomogeneousDerivation D 0 X → IsFoliationLogDerivation D X → HasResidueCoordinates D ch.basis X g → IsResidueDerivation D X (bd.toAlgebroid.anchor g) →

      bd.toAlgebroid.anchorOrder g < bd.toAlgebroid.horizontalOrder ch.frameOfResidueField g → CyclicSlopesExceedPhi bd.toAlgebroid bd.firstNormalModule g →

      ∀ (nl : Fin ch.complementLength → E) (bl : Fin ch.complementLength → Fin D.numBoundary → ℤ) (pos blk : Fin ch.complementLength → ℕ) (qlen : ℕ → ℕ)
        (α : ℕ → ℕ → Ω), IsHomogeneousParameterCompletion D nl bl → IsCyclicBlockCompletion D X nl bl pos blk qlen α →
        (∀ l, bd.toAlgebroid.anchorOrder g < cyclicSlope (fun j : Fin (qlen (blk l)) => α (blk l) j)) →
      ∃ (C : RationalChart D) (cg : Fin C.r → ℤ) (p0 : Fin C.c), IsSlicingWitness D C X 0 cg p0

theorem existsUnitChartOfSlopeInequalities_of_cyclicBlocks (h8 : ExistsCyclicBlockCompletion.{u}) (h9 : ExistsUnitChartOfCyclicBlockCompletion.{u}) : ExistsUnitChartOfSlopeInequalities.{u} := by
  intro k Ω E _ _ _ _ _ _ _ n ρ D ch hok hIm bd hbd hA hf1 hf2 hB2K hB2deg g X hgK hg0 hh htt hfc hanc hhor h1 h2
  obtain ⟨nl, bl, pos, blk, qlen, α, hP, hB, hs⟩ :=
    h8 k Ω E n ρ D ch hok hIm bd hbd hB2K hB2deg g X hgK hg0 hh htt hfc hanc hhor h2
  exact h9 k Ω E n ρ D ch hok hIm bd hbd hA hf1 hf2 g X hgK hg0 hh htt hfc hanc hhor h1 nl bl pos blk qlen α hP hB hs

end Foliation.AllRanks.Local.LieAlgebroid
