import Desingularization.SemistableReduction.KnudsenMumfordWaterman.IndexDecrease

open Classical

namespace Desingularization.SemistableReduction.RationalConeComplexes

def IsIntegerRat (q : ℚ) : Prop := ∃ k : ℤ, q = k

noncomputable def coordsOf {r : ℕ} (B : Finset (RatVec r)) (g : RatVec r → ℚ) (p : RatVec r) : RatVec r → ℚ :=
  if h : ∃ a, IsCoordinates B g p a then h.choose else 0

structure SubdivisionStepData (n : ℕ) (r : Fin n → ℕ) where
  X : RationalConeComplex n r
  s : WeightedPointConfig n r
  M : CellFamily n r
  e : ℕ
  N : ℕ
  ν : (i : Fin n) → RatVec (r i) → ℕ
  A' : (i : Fin n) → Finset (RatVec (r i))

noncomputable def SubdivisionStepData.coords {n : ℕ} {r : Fin n → ℕ} (D : SubdivisionStepData n r) (i : Fin n) (p a : RatVec (r i)) : ℚ :=
  coordsOf (D.s.A i) (D.s.w i) p a

noncomputable def SubdivisionStepData.support {n : ℕ} {r : Fin n → ℕ} (D : SubdivisionStepData n r) (i : Fin n) (p : RatVec (r i)) :
    Finset (RatVec (r i)) := (D.s.A i).filter fun a => 0 < D.coords i p a

noncomputable def SubdivisionStepData.weightOfCoords {n : ℕ} {r : Fin n → ℕ} (D : SubdivisionStepData n r) (i : Fin n) (p : RatVec (r i)) : ℚ :=
  ∑ a ∈ D.s.A i, D.coords i p a * D.s.w i a

noncomputable def markedPointOf {n : ℕ} {r : Fin n → ℕ} (M : CellFamily n r) (i : Fin n) (ρ : Finset (RatVec (r i))) :
    RatVec (r i) := if h : (M i ∩ halfOpenBox ρ).Nonempty then h.some else 0

noncomputable def SubdivisionStepData.markedPoint {n : ℕ} {r : Fin n → ℕ} (D : SubdivisionStepData n r) (i : Fin n) (ρ : Finset (RatVec (r i))) :
    RatVec (r i) := markedPointOf D.M i ρ

noncomputable def SubdivisionStepData.markedCoeffOn {n : ℕ} {r : Fin n → ℕ} (D : SubdivisionStepData n r) (i : Fin n) (ρ : Finset (RatVec (r i)))
    (p : RatVec (r i)) : ℚ :=
  if h : (D.support i (D.markedPoint i ρ)).Nonempty then
    (D.support i (D.markedPoint i ρ)).inf' h fun a => D.coords i p a / D.coords i (D.markedPoint i ρ) a
  else 0

noncomputable def SubdivisionStepData.markedCoeff {n : ℕ} {r : Fin n → ℕ} (D : SubdivisionStepData n r) (i : Fin n) (p : RatVec (r i)) : ℚ :=
  D.markedCoeffOn i (D.support i p) p

noncomputable def SubdivisionStepData.residualCoeff {n : ℕ} {r : Fin n → ℕ} (D : SubdivisionStepData n r) (i : Fin n) (p a : RatVec (r i)) : ℚ :=
  D.coords i p a - D.markedCoeff i p * D.coords i (D.markedPoint i (D.support i p)) a

noncomputable def SubdivisionStepData.partialSum {n : ℕ} {r : Fin n → ℕ} (D : SubdivisionStepData n r) (i : Fin n) (p : RatVec (r i)) (t : ℕ) : ℚ :=
  ∑ a ∈ (D.s.A i).filter (fun a => D.ν i a ≤ t), D.residualCoeff i p a

noncomputable def SubdivisionStepData.partialSumSqDiff {n : ℕ} {r : Fin n → ℕ} (D : SubdivisionStepData n r) (i : Fin n) (p : RatVec (r i)) : ℚ :=
  ∑ t' ∈ Finset.range (D.N + 1), ∑ t ∈ Finset.range t', (D.partialSum i p t' - D.partialSum i p t) ^ 2

noncomputable def SubdivisionStepData.concaveWeight {n : ℕ} {r : Fin n → ℕ} (D : SubdivisionStepData n r) (i : Fin n) (p : RatVec (r i)) : ℚ :=
  -(((D.N : ℚ) ^ 2 * (D.e : ℚ) ^ 2 + 1) * D.markedCoeff i p ^ 2) - D.partialSumSqDiff i p

structure SubdivisionStepData.IsAdmissible {n : ℕ} {r : Fin n → ℕ} (D : SubdivisionStepData n r) : Prop where
  good : D.X.IsAdmissible
  st : D.s.IsAdapted D.X
  simp : D.s.IsSimplicial
  mark : IsCompatibleBoxSelection D.X D.s D.M
  epos : 1 ≤ D.e
  ediv : ∀ i ρ, D.s.IsSimplex i ρ → Marks D.M i ρ →
    ∃ t : ℕ, (D.e : ℚ) * D.s.c = t * D.X.l i (D.markedPoint i ρ)
  nuBetweenOneAndN : ∀ i, ∀ a ∈ D.s.A i, 1 ≤ D.ν i a ∧ D.ν i a ≤ D.N
  injOnA : ∀ i, Set.InjOn (D.ν i) (D.s.A i)
  compatibleTransition : ∀ j i, D.X.le j i → ∀ a ∈ D.s.A j, D.ν i (D.X.g j i a) = D.ν j a
  pts : ∀ i p, p ∈ D.A' i ↔ p ∈ D.X.cellCone i ∧ D.X.l i p = D.e * D.s.c ∧ IsIntegerRat (D.markedCoeff i p) ∧ ∀ a, IsIntegerRat (D.residualCoeff i p a)

def SimplexCoordsAreCoords : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (D : SubdivisionStepData n r), D.IsAdmissible → ∀ i, ∀ p ∈ D.X.cellCone i,
  IsCoordinates (D.s.A i) (D.s.w i) p (D.coords i p)

def SimplexCoordsCompatible : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (D : SubdivisionStepData n r), D.IsAdmissible → ∀ j i, D.X.le j i → ∀ p ∈ D.X.cellCone j,
  (∀ a ∈ D.s.A j, D.coords i (D.X.g j i p) (D.X.g j i a) = D.coords j p a) ∧
  ∀ b, b ∉ (D.s.A j).image (D.X.g j i) → D.coords i (D.X.g j i p) b = 0

def MarkedPointOfSubset : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (X : RationalConeComplex n r) (s : WeightedPointConfig n r) (M : CellFamily n r), X.IsAdmissible → s.IsAdapted X →
  s.IsSimplicial → IsCompatibleBoxSelection X s M → ∀ i ω ρ, s.IsSimplex i ρ → ω ⊆ ρ →
  ((markedPointOf M i ρ ∈ finiteCone ω → markedPointOf M i ω = markedPointOf M i ρ) ∧ (markedPointOf M i ρ ∉ finiteCone ω → markedPointOf M i ω = 0))

def MarkedPointMapFace : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (X : RationalConeComplex n r) (s : WeightedPointConfig n r) (M : CellFamily n r), X.IsAdmissible → s.IsAdapted X →
  s.IsSimplicial → IsCompatibleBoxSelection X s M → ∀ j i, X.le j i → ∀ ρ, s.IsSimplex j ρ →
  markedPointOf M i (ρ.image (X.g j i)) = X.g j i (markedPointOf M j ρ)

def MarkedPointDecompositionOnSimplex : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (D : SubdivisionStepData n r), D.IsAdmissible → ∀ i ρ, D.s.IsSimplex i ρ → ∀ p ∈ finiteCone ρ,
  D.markedCoeff i p = D.markedCoeffOn i ρ p ∧ 0 ≤ D.markedCoeff i p ∧ (¬ Marks D.M i ρ → D.markedCoeff i p = 0) ∧
  (∀ a, D.residualCoeff i p a = D.coords i p a - D.markedCoeff i p * D.coords i (D.markedPoint i ρ) a) ∧ (∀ a, 0 ≤ D.residualCoeff i p a) ∧
  (∀ a, a ∉ ρ → D.residualCoeff i p a = 0) ∧ p = D.markedCoeff i p • D.markedPoint i ρ + ∑ a ∈ ρ, D.residualCoeff i p a • a

def MarkedPointDecompositionCompatible : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (D : SubdivisionStepData n r), D.IsAdmissible → ∀ j i, D.X.le j i → ∀ p ∈ D.X.cellCone j,
  D.markedCoeff i (D.X.g j i p) = D.markedCoeff j p ∧ (∀ a ∈ D.s.A j, D.residualCoeff i (D.X.g j i p) (D.X.g j i a) = D.residualCoeff j p a) ∧
  (∀ b, b ∉ (D.s.A j).image (D.X.g j i) → D.residualCoeff i (D.X.g j i p) b = 0) ∧
  (∀ t, D.partialSum i (D.X.g j i p) t = D.partialSum j p t) ∧ D.weightOfCoords i (D.X.g j i p) = D.weightOfCoords j p

def ExistsMarkingStepData : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (X : RationalConeComplex n r) (s : WeightedPointConfig n r) (M : CellFamily n r), X.IsAdmissible → s.IsAdapted X →
  s.IsSimplicial → IsCompatibleBoxSelection X s M → ∃ e N ν A', (SubdivisionStepData.mk X s M e N ν A').IsAdmissible

def RefinedStateOfCompatibleWeights : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (D : SubdivisionStepData n r), D.IsAdmissible → ∀ w'' : (i : Fin n) → RatVec (r i) → ℚ,
  (∀ j i, D.X.le j i → ∀ a ∈ D.A' j, w'' i (D.X.g j i a) = w'' j a) →
  (WeightedPointConfig.mk (D.e * D.s.c) D.A' w'').IsAdapted D.X

def RefinedPointsGenerateSimplexCone : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (D : SubdivisionStepData n r), D.IsAdmissible → ∀ i ρ, D.s.IsSimplex i ρ →
  finiteCone ((D.A' i).filter fun p => p ∈ finiteCone ρ) = finiteCone ρ

def SubdivisionStepData.IsChart {n : ℕ} {r : Fin n → ℕ} (D : SubdivisionStepData n r) (i : Fin n) (ρ R : Finset (RatVec (r i))) : Prop :=
  IsFullContactSet (D.s.A i) (D.s.w i) ρ ∧ ((¬ Marks D.M i ρ ∧ R = ρ) ∨
    (Marks D.M i ρ ∧ ∃ b ∈ ρ, 0 < D.coords i (D.markedPoint i ρ) b ∧ R = ρ.erase b))

noncomputable def SubdivisionStepData.chartGenerators {n : ℕ} {r : Fin n → ℕ} (D : SubdivisionStepData n r) (i : Fin n) (ρ R : Finset (RatVec (r i))) :
    Finset (RatVec (r i)) := insert (D.markedPoint i ρ) R

noncomputable def SubdivisionStepData.chartRefinedPoints {n : ℕ} {r : Fin n → ℕ} (D : SubdivisionStepData n r) (i : Fin n) (ρ R : Finset (RatVec (r i))) :
    Finset (RatVec (r i)) := (D.A' i).filter fun p => p ∈ finiteCone (D.chartGenerators i ρ R)

def ChartCoeffsOfCombination : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (D : SubdivisionStepData n r), D.IsAdmissible → ∀ i ρ R, D.IsChart i ρ R →
  ∀ (ξ : ℚ) (η : RatVec (r i) → ℚ), 0 ≤ ξ → (∀ a, 0 ≤ η a) → (¬ Marks D.M i ρ → ξ = 0) →
  D.markedCoeff i (ξ • D.markedPoint i ρ + ∑ a ∈ R, η a • a) = ξ ∧
  (∀ a ∈ R, D.residualCoeff i (ξ • D.markedPoint i ρ + ∑ a ∈ R, η a • a) a = η a) ∧
  ∀ a, a ∉ R → D.residualCoeff i (ξ • D.markedPoint i ρ + ∑ a ∈ R, η a • a) a = 0

def ChartContactAndCover : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (D : SubdivisionStepData n r), D.IsAdmissible → ∀ i ρ,
  IsFullContactSet (D.s.A i) (D.s.w i) ρ → Marks D.M i ρ →
  (∀ R, D.IsChart i ρ R → ∃ m, IsContactSet ((D.A' i).filter fun p => p ∈ finiteCone ρ) (D.markedCoeff i) m (D.chartRefinedPoints i ρ R)) ∧
  ∀ p ∈ finiteCone ρ, ∃ R, D.IsChart i ρ R ∧ p ∈ finiteCone (D.chartRefinedPoints i ρ R)

def TightSimplexBoundedSpread : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (D : SubdivisionStepData n r), D.IsAdmissible → ∀ i ρ R, D.IsChart i ρ R →
  ∀ S, IsTight (D.chartRefinedPoints i ρ R) (D.concaveWeight i) S → ∀ p ∈ S, ∀ p' ∈ S,
  |D.markedCoeff i p - D.markedCoeff i p'| ≤ 1 ∧ (D.markedCoeff i p = D.markedCoeff i p' →
    (∀ t, D.partialSum i p' t - D.partialSum i p t = 0 ∨ D.partialSum i p' t - D.partialSum i p t = 1) ∨
    (∀ t, D.partialSum i p t - D.partialSum i p' t = 0 ∨ D.partialSum i p t - D.partialSum i p' t = 1))

def TightSimplexLatticeSaturated : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (D : SubdivisionStepData n r), D.IsAdmissible → ∀ i ρ R, D.IsChart i ρ R →
  ∀ S, IsTight (D.chartRefinedPoints i ρ R) (D.concaveWeight i) S → IsLinearIndep S →
  ∀ p ∈ intSpan (D.chartGenerators i ρ R), p ∈ D.X.lattice i (D.e * D.s.c) → p ∈ ratSpan S → p ∈ intSpan S

def SubdivisionStepData.IsAdmissibleRefinedWeights {n : ℕ} {r : Fin n → ℕ} (D : SubdivisionStepData n r) (w' : (i : Fin n) → RatVec (r i) → ℚ) : Prop :=
  (WeightedPointConfig.mk (D.e * D.s.c) D.A' w').IsAdapted D.X ∧ (WeightedPointConfig.mk (D.e * D.s.c) D.A' w').IsSimplicial ∧
  ∀ i S, IsTight (D.A' i) (w' i) S → ∃ ρ R, D.IsChart i ρ R ∧ IsTight (D.chartRefinedPoints i ρ R) (D.concaveWeight i) S

def ExistsRefinedWeightsTightInChart : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (D : SubdivisionStepData n r), D.IsAdmissible →
  ∃ w'' : (i : Fin n) → RatVec (r i) → ℚ, (WeightedPointConfig.mk (D.e * D.s.c) D.A' w'').IsAdapted D.X ∧
  ∀ i S, IsTight (D.A' i) (w'' i) S → ∃ ρ R, D.IsChart i ρ R ∧ IsTight (D.chartRefinedPoints i ρ R) (D.concaveWeight i) S

def IndexLeOnTightSimplex : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (D : SubdivisionStepData n r), D.IsAdmissible → ∀ i ρ R, D.IsChart i ρ R →
  ∀ S, IsTight (D.chartRefinedPoints i ρ R) (D.concaveWeight i) S → IsLinearIndep S →
  D.X.index i (D.e * D.s.c) S ≤ D.X.index i D.s.c ρ ∧
  (Marks D.M i ρ → D.X.index i (D.e * D.s.c) S < D.X.index i D.s.c ρ)

def SubdivisionStepData.inducedFamily {n : ℕ} {r : Fin n → ℕ} (D : SubdivisionStepData n r) (M' : CellFamily n r) : CellFamily n r := fun i =>
  {m' | m' ∈ D.X.lattice i (D.e * D.s.c) ∧ ∃ (ω : Finset (RatVec (r i))) (m : RatVec (r i)), D.s.IsSimplex i ω ∧
    ¬ Marks D.M i ω ∧ m ∈ M' i ∧ m ∈ halfOpenBox ω ∧ m' ∈ finiteCone ω ∧ m' - m ∈ intSpan ω}

def InducedFamilyIsMarking : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (D : SubdivisionStepData n r), D.IsAdmissible → ∀ w', D.IsAdmissibleRefinedWeights w' →
  ∀ M', IsCompatibleBoxSelection D.X D.s M' → IsCompatibleBoxSelection D.X (WeightedPointConfig.mk (D.e * D.s.c) D.A' w') (D.inducedFamily M')

def InducedFamilyMarksOfIndexEq : Prop := ∀ (n : ℕ) (r : Fin n → ℕ) (D : SubdivisionStepData n r), D.IsAdmissible → ∀ i ρ R, D.IsChart i ρ R →
  ∀ S, IsTight (D.chartRefinedPoints i ρ R) (D.concaveWeight i) S → IsLinearIndep S → ¬ Marks D.M i ρ →
  D.X.index i (D.e * D.s.c) S = D.X.index i D.s.c ρ →
  ∀ M', IsCompatibleBoxSelection D.X D.s M' → Marks M' i ρ → Marks (D.inducedFamily M') i S

theorem IsFullContactSet.isTight {r : ℕ} {B : Finset (RatVec r)} {g : RatVec r → ℚ} {C : Finset (RatVec r)}
    (h : IsFullContactSet B g C) : IsTight B g C := by
  obtain ⟨⟨m, hm, hC⟩, -⟩ := h
  exact ⟨fun a ha => ((hC a).1 ha).1, m, hm, fun a ha => ((hC a).1 ha).2⟩

theorem indexDecreaseOfMarking_of_existsMarkingStepData (hex : ExistsMarkingStepData) (hExistsRefinedWeightsTight : ExistsRefinedWeightsTightInChart) (h34 : ExistsGenericWeights) (hps : IndexLeOnTightSimplex) (hInducedFamilyIsMarking : InducedFamilyIsMarking) (hInducedFamilyMarksOfIndexEq : InducedFamilyMarksOfIndexEq) : IndexDecreaseOfMarking := by
  intro n r X s M hX h1 h2 hM
  obtain ⟨e, N, ν, A', hD⟩ := hex n r X s M hX h1 h2 hM
  set D : SubdivisionStepData n r := SubdivisionStepData.mk X s M e N ν A' with hDdef
  obtain ⟨w'', hw1, hw2⟩ := hExistsRefinedWeightsTight n r D hD
  obtain ⟨w', hw3, hw4, hw5⟩ := h34 n r X _ hX hw1
  have hAdmissibleRefined' : D.IsAdmissibleRefinedWeights w' := ⟨hw3, hw4, fun i S hS => hw2 i S (hw5 i S hS)⟩
  refine ⟨WeightedPointConfig.mk (D.e * D.s.c) D.A' w', D.inducedFamily, hw3, hw4, fun M' hM' => hInducedFamilyIsMarking n r D hD w' hAdmissibleRefined' M' hM', ?_⟩
  intro i S hS
  obtain ⟨ρ, R, hch, hT⟩ := hAdmissibleRefined'.2.2 i S hS
  have hI : IsLinearIndep S := hw4 i S hS
  obtain ⟨hle, hlt⟩ := hps n r D hD i ρ R hch S hT hI
  refine ⟨ρ, hch.1.isTight, hle, hlt, fun he M' hM' hmk => ?_⟩
  refine hInducedFamilyMarksOfIndexEq n r D hD i ρ R hch S hT hI (fun hmarked => ?_) he M' hM' hmk
  exact absurd (hlt hmarked) (by simpa using he.ge)

end Desingularization.SemistableReduction.RationalConeComplexes
