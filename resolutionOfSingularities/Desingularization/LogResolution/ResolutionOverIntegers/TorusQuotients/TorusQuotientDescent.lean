import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

def torusQuotient (W : PointSpace k K') : PointSpace k K := (fun R' => comapBase R') '' W

def IsRadiusTorsorFrame {j : ℕ} (F : EquivariantBoundaryVariety k K j) (V' : PointSpace k K) (Nn Dd : IdealSheaf k K) (r : ℕ) (T : K')
    (F' : EquivariantBoundaryVariety k K' (j + 1)) : Prop :=
  Transcendental K T ∧ IntermediateField.adjoin K {T} = ⊤ ∧
  F'.X = radiusTorsorOfIdeals F.G V' Nn Dd r T ∧ (∀ R' ∈ F'.X, F'.π R' = pullToExtension V' (pullback F.X F.π) R') ∧ F'.p = F.p ∧
  (∀ l f, f ∈ F.G.pc l → algebraMap K K' f ∈ F'.G.pc (Fin.snoc l 0)) ∧ T ∈ F'.G.pc (Fin.snoc 0 1) ∧
  ∀ A m₁ m₂, IsRadiusTorsorChartData F.G V' Nn Dd A m₁ m₂ →
    ∀ R' ∈ spec (radiusTorsorChart A m₁ m₂ r T), IsUnitIn R' (algebraMap K K' (m₂ / m₁) * T ^ r)

def RadiusTorsorHypotheses {j : ℕ} (F : EquivariantBoundaryVariety k K j) (V' : PointSpace k K) (Nn Dd : IdealSheaf k K) : Prop :=
  IsCoherentIdeal V' Nn ∧ IsCoherentIdeal V' Dd ∧ F.G.IsHomogeneousIdeal V' Nn ∧ F.G.IsHomogeneousIdeal V' Dd ∧ (∀ R ∈ V', Nn R ⊆ Dd R) ∧
  ∀ R ∈ V', (∃ m ∈ boundaryMonoid (pullback F.X F.π) R, Nn R = spanIn R {m}) ∧ ∃ m ∈ boundaryMonoid (pullback F.X F.π) R, Dd R = spanIn R {m}

def IsCubeFrame {j : ℕ} (F : EquivariantBoundaryVariety k K j) (c₀ : ℕ) (μ : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) : Prop :=
  Transcendental K μ ∧ IntermediateField.adjoin K {μ} = ⊤ ∧
  F'.X = cube F.X F.π c₀ μ ∧ (∀ R' ∈ F'.X, F'.π R' = pullToExtension F.X F.π R') ∧ F'.p = F.p ∧
  (∀ l f, f ∈ F.G.pc l → algebraMap K K' f ∈ F'.G.pc (Fin.snoc l 0)) ∧ μ ∈ F'.G.pc (Fin.snoc 0 1)

def weightIdeal {j : ℕ} (G : TorusGrading k K' (j + 1)) (l : ℤ) : IdealSheaf k K' := fun R' =>
  spanIn R' {f | f ∈ R' ∧ ∃ d : Fin j → ℤ, f ∈ G.pc (Fin.snoc d l)}

def weightIdealProduct {j : ℕ} (G : TorusGrading k K' (j + 1)) (r : ℕ) : IdealSheaf k K' :=
  (List.range r).foldr (fun l J => idealMul (weightIdeal G l) J) (fun R' => spanIn R' {1})

end

variable (k : Type u) [CommRing k]

def ModelsDescendToTorusQuotient : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (j : ℕ) (F : EquivariantBoundaryVariety k K j) (W V' : PointSpace k K) (Nn Dd : IdealSheaf k K)
  (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety k K' (j + 1)) (Jp : IdealSheaf k K'),
  F.IsBlowupModel W → IsOpenSubspace V' W → V'.Nonempty → F.G.IsCoveredByHomogeneousCharts V' → 0 < r → RadiusTorsorHypotheses F V' Nn Dd → IsRadiusTorsorFrame F V' Nn Dd r T F' →
  F'.IsAdmissibleIdeal F'.X Jp →
  F'.G.IsCoveredByHomogeneousCharts (normalizedBlowup F'.X Jp) ∧
  (∃ Jbar, F.IsAdmissibleIdeal V' Jbar ∧ torusQuotient (K := K) (normalizedBlowup F'.X Jp) = normalizedBlowup V' Jbar ∧
    ∀ w' ∈ F'.tube F'.X, ∀ w, w'.RestrictsTo w → idealNorm V' Jbar w = idealNorm F'.X Jp w' ^ r) ∧
  (∀ O', IsOpenSubspace O' (normalizedBlowup F'.X Jp) → F'.G.IsCoveredByHomogeneousCharts O' →
    IsOpenSubspace (torusQuotient (K := K) O') (torusQuotient (K := K) (normalizedBlowup F'.X Jp)) ∧ O' = {R' | R' ∈ normalizedBlowup F'.X Jp ∧ comapBase (K := K) R' ∈ torusQuotient (K := K) O'}) ∧
  ∀ (O' : PointSpace k K') (I : IdealSheaf k K), IsOpenSubspace O' (normalizedBlowup F'.X Jp) → F'.G.IsCoveredByHomogeneousCharts O' → IsCoherentIdeal V' I →
    (∀ R' ∈ O', IsPrincipalAt (pullToExtension V' I) R') → ∀ R ∈ torusQuotient (K := K) O', IsPrincipalAt (pullback V' I) R

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
