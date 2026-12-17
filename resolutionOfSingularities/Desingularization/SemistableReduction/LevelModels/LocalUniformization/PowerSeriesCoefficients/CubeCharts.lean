import Desingularization.SemistableReduction.LevelModels.LocalUniformization.LocalizedFrames.BallFamilies
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussPointChains
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

section
variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

def cubeChart (i : K →ₐ[k] K') (R : Subalgebra vk.integer K) (π : IdealSheaf vk K) (v : ι → K') (N : ι → ℕ) : Subalgebra vk.integer K' :=
  GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((R.map (i.restrictScalars vk.integer) : Set K') ∪ Set.range v ∪ ⋃ a, (fun f => i f / v a) '' idealPow π (N a) R))

def cubeChartOfGenerator (i : K →ₐ[k] K') (A : Subalgebra vk.integer K) (g : K) (v : ι → K') (N : ι → ℕ) : Subalgebra vk.integer K' :=
  GlobalPrincipalization.normalization (Algebra.adjoin vk.integer ((A.map (i.restrictScalars vk.integer) : Set K') ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)))

def cubeGradedPiece [Fintype ι] {j : ℕ} (i : K →ₐ[k] K') (G : TorusGrading vk K j) (v : ι → K') (l : Fin j → ℤ) (e : ι → ℤ) : Set K' :=
  {x | ∃ f ∈ G.pc l, x = i f * ∏ a, v a ^ e a}

def mapCoeffs (i : K →ₐ[k] K') {σ : Type} (F : MvPowerSeries σ K) : MvPowerSeries σ K' := fun d => i (coeff d F)

def IsCubeVariables (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ) : Prop :=
  (∀ a, 0 < N a) ∧ AlgebraicIndependent i.fieldRange v ∧ IntermediateField.adjoin k (Set.range i ∪ Set.range v) = ⊤
end

variable {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

def CubeGradingDetermined : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j j' : ℕ} (G : TorusGrading vk K j) (G' : TorusGrading vk K' j') (σ : Fin j' ≃ Fin j ⊕ ι),
  IsCubeVariables i v N → (∀ l (e : ι → ℤ) f, f ∈ G.pc l → i f * ∏ a, v a ^ e a ∈ G'.pc (fun b => Sum.elim l e (σ b))) →
  (∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e) ∧ G'.degreeZeroTrdeg = G.degreeZeroTrdeg ∧
    G'.rank = G.rank + Fintype.card ι

def ExistsCubeGrading : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) {j : ℕ} (G : TorusGrading vk K j), IsCubeVariables i v N →
  ∃ (G' : TorusGrading vk K' (j + Fintype.card ι)) (σ : Fin (j + Fintype.card ι) ≃ Fin j ⊕ ι),
    ∀ l e, (G'.pc (fun b => Sum.elim l e (σ b)) : Set K') = cubeGradedPiece i G v l e

def CubePointLiesOverUniquePoint : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) (X : ModelSpace vk K) (π : IdealSheaf vk K), IsCubeVariables i v N → IsSeparatedVariety X → IsCoherentIdealSheaf X π →
  (∀ R ∈ X, IsPrincipalAt π R) → ∀ R' ∈ cubeModelSpace i X π v N, ∃ R ∈ X, Dominates R' (R.map (i.restrictScalars vk.integer)) ∧ R' ∈ spec (cubeChart i R π v N) ∧
    (∀ R₁ ∈ X, Dominates R' (R₁.map (i.restrictScalars vk.integer)) → R₁ = R) ∧ IsLocalSubalgebra (R'.comap (i.restrictScalars vk.integer)) ∧ Dominates (R'.comap (i.restrictScalars vk.integer)) R ∧
    (∀ J : IdealSheaf vk K, pullbackIdeal i X J R' = span R' (i '' J R)) ∧
    (∀ g, π R = span R {g} → cubeChart i R π v N = cubeChartOfGenerator i R g v N ∧
      ∀ a, v a ∈ R' ∧ v a ≠ 0 ∧ i g ^ N a / v a ∈ R' ∧ i g ∈ radical R' {v a}) ∧
    ((1 : K') ∈ pullbackIdeal i X π R' → (1 : K) ∈ π R ∧ R'.comap (i.restrictScalars vk.integer) ∈ spec R)

def CubeChartsOverPrincipalChart : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) (X : ModelSpace vk K) (π : IdealSheaf vk K) (A₀ : Subalgebra vk.integer K) (g : K),
  IsCubeVariables i v N → IsSeparatedVariety X → IsCoherentIdealSheaf X π → GlobalPrincipalization.IsAffineChart A₀ → spec A₀ ⊆ X → g ∈ A₀ → g ≠ 0 →
  (∀ R ∈ spec A₀, π R = span R {g}) →
  GlobalPrincipalization.IsAffineChart (cubeChartOfGenerator i A₀ g v N) ∧
  spec (cubeChartOfGenerator i A₀ g v N) = {R' | R' ∈ cubeModelSpace i X π v N ∧ ∃ R ∈ spec A₀, Dominates R' (R.map (i.restrictScalars vk.integer))} ∧
  ∀ {j j' : ℕ} (G : TorusGrading vk K j) (G' : TorusGrading vk K' j'), G.IsHomogeneousSubalgebra A₀ → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G g → (∀ f, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G f → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G' (i f)) →
    (∀ a, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsHomogeneous G' (v a)) → G'.IsHomogeneousSubalgebra (cubeChartOfGenerator i A₀ g v N)

def CubeOverGoodPointIsGood : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) (R : Subalgebra vk.integer K) (π : IdealSheaf vk K) (g : K) (π' : IdealSheaf vk K'),
  IsCubeVariables i v N → IsPoint R → g ∈ R → g ≠ 0 → π R = span R {g} → HasLogCoordinates π R →
  ∀ R' ∈ spec (cubeChartOfGenerator i R g v N), Dominates R' (R.map (i.restrictScalars vk.integer)) → π' R' = span R' {i g} → HasLogCoordinates π' R'

def CubeTaylorMapsSubstitution : Prop := ∀ {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra k K'] (i : K →ₐ[k] K') (ι : Type)
  [Fintype ι] (v : ι → K') (N : ι → ℕ) (R : Subalgebra vk.integer K) (π : IdealSheaf vk K) (g : K) (π' : IdealSheaf vk K'),
  IsCubeVariables i v N → IsPoint R → g ∈ R → g ≠ 0 → π R = span R {g} →
  ∀ R' ∈ spec (cubeChartOfGenerator i R g v N), Dominates R' (R.map (i.restrictScalars vk.integer)) → π' R' = span R' {i g} →
  ∀ (C : LogCoordinates R (π R)) (C' : LogCoordinates R' (π' R')) (τ : K →ₐ[k] MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K)
    (τ' : K' →ₐ[k] MvPowerSeries (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) K'),
  (∀ f, constantCoeff (τ f) = f) → IsLogTranslation C 1 τ → (∀ f, constantCoeff (τ' f) = f) → IsLogTranslation C' 1 τ' →
  (∃ c : (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) → MvPowerSeries (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) K',
    (∀ l, HasCoeffsIn R' (c l) ∧ constantCoeff (c l) = 0) ∧ ∀ f, τ' (i f) = subst c (mapCoeffs i (τ f))) ∧
  (∃ c : (Fin C'.r ⊕ Fin C'.c ⊕ Fin C'.d) → MvPowerSeries (Fin C.r ⊕ Fin C.c ⊕ Fin C.d) K',
    (∀ l, HasCoeffsIn R' (c l) ∧ constantCoeff (c l) = 0) ∧ ∀ f, mapCoeffs i (τ f) = subst c (τ' (i f)))
end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
