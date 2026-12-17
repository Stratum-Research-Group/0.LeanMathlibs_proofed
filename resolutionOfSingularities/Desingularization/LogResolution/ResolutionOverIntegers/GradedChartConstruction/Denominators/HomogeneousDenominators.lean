import Desingularization.LogResolution.ResolutionOverIntegers.GradedChartConstruction.Denominators.MonomialDenominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions

universe u

variable (k : Type u) [CommRing k]

def HomogeneousLocalizationFraction : Prop := ∀ (L : Type u) [Field L] [Algebra k L] {j : ℕ} (G : TorusGrading k L j) (B : Subalgebra k L)
  (P : Ideal B), P.IsPrime → G.IsHomogeneous B → ∀ h ∈ localizationAt B P, ∀ l', h ∈ G.pc l' →
  ∃ y ∈ B, ∃ t : B, t ∉ P ∧ ∃ ls, y ∈ G.pc (l' + ls) ∧ (t : L) ∈ G.pc ls ∧ h = y / t

def NormalizationIsHomogeneous : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] (F₀ : EquivariantBoundaryVariety k K 0) {l : ℕ} (X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (A : Subalgebra k K'),
  X'.F.G.IsHomogeneous A → (∀ x : K', IsIntegral A x → x ∈ ⨆ d, X'.F.G.pc d) → X'.F.G.IsHomogeneous (normalization A)

def NormalizedBlowupGeneratorChart : Prop := ∀ (L : Type u) [Field L] [Algebra k L] (Ag : Subalgebra k L) (Q : Ideal Ag) (S : Set L)
  (j : L) (R1 : Subalgebra k L), Q.IsPrime → IsIntegrallyClosedIn k Ag → S ⊆ Ag → j ∈ spanIn (localizationAt Ag Q) S → j ≠ 0 →
  R1 ∈ spec (normalization (Algebra.adjoin k (((localizationAt Ag Q : Subalgebra k L) : Set L) ∪
    (fun f => f / j) '' spanIn (localizationAt Ag Q) S))) →
  ∃ g ∈ S, g ≠ 0 ∧ IsUnitIn R1 (g / j) ∧
    R1 ∈ spec (normalization (Algebra.adjoin k ((Ag : Set L) ∪ (fun f => f / g) '' S)))

def GradedNormalizedBlowupDenominator : Prop := ∀ (L : Type u) [Field L] [Algebra k L] {j : ℕ} (G : TorusGrading k L j) (Ag R1 : Subalgebra k L)
  (S : Set L) (g : L), IsIntegrallyClosedIn k Ag → G.IsHomogeneous Ag → S ⊆ Ag → (∀ s ∈ S, ∃ d, s ∈ G.pc d) → g ∈ S → g ≠ 0 →
  G.IsHomogeneous (normalization (Algebra.adjoin k ((Ag : Set L) ∪ (fun f => f / g) '' S))) →
  R1 ∈ spec (normalization (Algebra.adjoin k ((Ag : Set L) ∪ (fun f => f / g) '' S))) →
  ∀ h ∈ R1, ∀ l', h ∈ G.pc l' →
    ∃ x ∈ Ag, ∃ y ∈ Ag, ∃ ls, ∃ m : ℕ, x ∈ G.pc (l' + ls) ∧ y ∈ G.pc ls ∧ h = x / y ∧ IsUnitIn R1 (y / g ^ m)

end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators
