import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def CubePullbackIdeals : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j), IsCubeVariables i v N → BoundaryIdealIsPrincipal F →
  IsSeparatedVariety (cubeModelSpace i F.X F.π v N) ∧ ∀ J : IdealSheaf vk K, IsCoherentIdealSheaf F.X J →
    IsCoherentIdealSheaf (cubeModelSpace i F.X F.π v N) (pullbackIdeal i F.X J) ∧
    (∀ π₀ : IdealSheaf vk K, IsCosupportedIn F.X J π₀ → IsCosupportedIn (cubeModelSpace i F.X F.π v N) (pullbackIdeal i F.X J) (pullbackIdeal i F.X π₀)) ∧
    ∀ {j' : ℕ} (G' : TorusGrading vk K' j'), (∀ f, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous F.G f → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G' (i f)) → (∀ a, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G' (v a)) →
      G'.IsCoveredByHomogeneousCharts (cubeModelSpace i F.X F.π v N) ∧ (F.G.IsHomogeneousIdeal F.X J → G'.IsHomogeneousIdeal (cubeModelSpace i F.X F.π v N) (pullbackIdeal i F.X J))

def CubeIsFrame : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j), IsCubeVariables i v N → BoundaryIdealIsPrincipal F →
  ∀ {j' : ℕ} (G' : TorusGrading vk K' j'), (∀ f, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous F.G f → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G' (i f)) → (∀ a, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G' (v a)) →
  ∃ F' : EquivariantVarietyWithBoundary vk K' j', F'.X = cubeModelSpace i F.X F.π v N ∧ F'.G = G' ∧ F'.π = pullbackIdeal i F.X F.π ∧ BoundaryIdealIsPrincipal F'

def CubeBlowupLiesOverBlowup : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j : ℕ} (F : EquivariantVarietyWithBoundary vk K j), IsCubeVariables i v N → BoundaryIdealIsPrincipal F →
  ∀ s, F.IsAdmissibleIdeal F.X s → ∀ y' ∈ normalizedBlowup (cubeModelSpace i F.X F.π v N) (pullbackIdeal i F.X s), ∃ y ∈ normalizedBlowup F.X s, Dominates y' (y.map (i.restrictScalars vk.integer)) ∧
    (∀ y₁ ∈ normalizedBlowup F.X s, Dominates y' (y₁.map (i.restrictScalars vk.integer)) → y₁ = y) ∧
    (∃ g, g ∈ y ∧ g ≠ 0 ∧ pullback F.X F.π y = span y {g} ∧ y' ∈ spec (cubeChartOfGenerator i y g v N)) ∧
    ∀ J : IdealSheaf vk K, pullback (cubeModelSpace i F.X F.π v N) (pullbackIdeal i F.X J) y' = span y' (i '' pullback F.X J y)

def FamilyLiftsToCube : Prop := ∀ (A : LocalizedFrame vk) {K' : Type u} [Field K'] [Algebra k K'] (i : A.K →ₐ[k] K') (ι : Type) [Fintype ι]
  (v : ι → K') (N : ι → ℕ) {j' : ℕ} (F' : EquivariantVarietyWithBoundary vk K' j'), IsCubeVariables i v N → F'.X = cubeModelSpace i A.F.X A.F.π v N →
  F'.π = pullbackIdeal i A.F.X A.F.π → ∀ m ∈ A.c.M, ∃ m' : PresentationFamily F'.X,
    (∀ R' ∈ F'.X, (∀ p' ∈ m'.presentationsAt R', ∃ p ∈ m.presentationsAt (R'.comap (i.restrictScalars vk.integer)), ExtendsPresentationFixingVars i v p p') ∧
      (∀ p ∈ m.presentationsAt (R'.comap (i.restrictScalars vk.integer)), ∃ p' ∈ m'.presentationsAt R', ExtendsPresentationFixingVars i v p p')) ∧
    m'.StabilizesIdeal F'.X (pullback F'.X F'.π) ∧
    (∀ l, ∀ R' ∈ spec (m'.A l), (m'.p l).T ∈ monomials (pullback F'.X F'.π) R') ∧
    ∀ (K₀ : Subfield A.K) (K₀' : Subfield K'), (∀ f ∈ K₀, i f ∈ K₀') → (∀ a, v a ∈ K₀') →
      (∀ a b, ∀ R ∈ spec (m.A a) ∩ spec (m.A b), ∃ c, IsChangeOfParameters R c ∧ (∀ s d, MvPowerSeries.coeff d (c s) ∈ K₀) ∧
        ∀ f, (m.p b).τ f = MvPowerSeries.subst c ((m.p a).τ f)) →
      ∀ a b, ∀ R' ∈ spec (m'.A a) ∩ spec (m'.A b), ∃ c, IsChangeOfParameters R' c ∧ (∀ s d, MvPowerSeries.coeff d (c s) ∈ K₀') ∧
        ∀ f, (m'.p b).τ f = MvPowerSeries.subst c ((m'.p a).τ f)

def CommutationLiftsToCube : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) (R : Subalgebra vk.integer K) (R' : Subalgebra vk.integer K') (p q : LocalPresentation vk K) (p' q' : LocalPresentation vk K'),
  IsCubeVariables i v N → R.map (i.restrictScalars vk.integer) ≤ R' → CommuteUpToSubstitution R p q → ExtendsPresentationFixingVars i v p p' → ExtendsPresentationFixingVars i v q q' → CommuteUpToSubstitution R' p' q' ∧
    ∀ (K₀ : Subfield K) (K₀' : Subfield K'), (∀ f ∈ K₀, i f ∈ K₀') → (∀ a, v a ∈ K₀') → CommuteUpToSubstitutionOverSubfield K₀ R p q → CommuteUpToSubstitutionOverSubfield K₀' R' p' q'

def TorusCommutationLiftsToCube : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j j' : ℕ} (G : TorusGrading vk K j) (G' : TorusGrading vk K' j') (σ : Fin j' ≃ Fin j ⊕ ι)
  (R : Subalgebra vk.integer K) (R' : Subalgebra vk.integer K') (tor q : LocalPresentation vk K) (tor' q' : LocalPresentation vk K'),
  IsCubeVariables i v N → (∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e) → IsTorusPresentation G tor →
  IsTorusPresentation G' tor' → R.map (i.restrictScalars vk.integer) ≤ R' → (∀ a, v a ∈ R') → CommuteUpToSubstitution R tor q → ExtendsPresentationFixingVars i v q q' → CommuteUpToSubstitution R' tor' q' ∧
    ∀ (K₀ : Subfield K) (K₀' : Subfield K'), (∀ f ∈ K₀, i f ∈ K₀') → (∀ a, v a ∈ K₀') → CommuteUpToSubstitutionOverSubfield K₀ R tor q → CommuteUpToSubstitutionOverSubfield K₀' R' tor' q'

def LogSubmersiveLiftsToCube : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j j' : ℕ} (G : TorusGrading vk K j) (G' : TorusGrading vk K' j') (σ : Fin j' ≃ Fin j ⊕ ι)
  (R : Subalgebra vk.integer K) (R' : Subalgebra vk.integer K') (π : IdealSheaf vk K) (π' : IdealSheaf vk K') (g : K) (tor q : LocalPresentation vk K) (tor' q' : LocalPresentation vk K'),
  IsCubeVariables i v N → (∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e) → IsTorusPresentation G tor →
  IsTorusPresentation G' tor' → ExtendsPresentationFixingVars i v q q' →
  (∃ K₀ : Subfield K, IsFieldOfDefinition vk K₀ ∧ (∀ f ∈ K₀, ∀ d, coeff d (tor.τ f) ∈ K₀) ∧ ∀ f ∈ K₀, ∀ d, coeff d (q.τ f) ∈ K₀) →
  IsPoint R → g ∈ R → g ≠ 0 → π R = span R {g} → R' ∈ spec (cubeChartOfGenerator i R g v N) →
  Dominates R' (R.map (i.restrictScalars vk.integer)) → π' R' = span R' {i g} → HasLogCoordinates π' R' →
  MapsCoeffsInto tor'.τ R' → MapsCoeffsInto q'.τ R' → (∀ f ∈ π' R', HasCoeffsIn (radical R' (π' R')) (tor'.τ f) ∧ HasCoeffsIn (radical R' (π' R')) (q'.τ f)) →
  LogSubmersive π R (expansionOfList [tor, q]) → LogSubmersive π' R' (expansionOfList [tor', q'])

def ChainLiftsToCube : Prop := ∀ (A : LocalizedFrame vk) {K' : Type u} [Field K'] [Algebra k K'] (i : A.K →ₐ[k] K') (ι : Type) [Fintype ι]
  (v : ι → K') (N : ι → ℕ) {j' : ℕ} (F' : EquivariantVarietyWithBoundary vk K' j') (σ : Fin j' ≃ Fin A.j ⊕ ι), IsCubeVariables i v N →
  F'.X = cubeModelSpace i A.F.X A.F.π v N → F'.π = pullbackIdeal i A.F.X A.F.π →
  (∀ l e, (F'.G.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i A.F.G v l e) →
  ∃ c' : PresentationChain F' F'.X, LiftsFamilies i v A.c.M c'.M
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
