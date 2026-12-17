import Desingularization.LogResolution.RegularSystemMonomials.Transversalization
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalStructure
import Desingularization.SemistableReduction.SeriesFamilies.TorificChartMonoid
import Desingularization.Statements
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.LogResolution.RegularSystemMonomials
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.SingularLocusIdeals
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]
def ExtendsToLogCoordinates (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (S : Subalgebra k K) {c : ℕ} (y : Fin c → K) : Prop :=
  ∃ (C : _root_.Desingularization.LogRegularModels.LogCoordinates S (π S)) (b : Fin c ↪ Fin C.c), Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C ∧ ∀ l, C.y (b l) = y l
end

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

def IsLogChartOfUnramified : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ),
  A.FG → Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A → Q.FG → (∀ a, ∀ n : ℕ, 0 < n → n • a ∈ Q → a ∈ Q) →
  AddSubgroup.closure (Q : Set (Fin r → ℤ)) = ⊤ → _root_.Desingularization.SemistableReduction.BallFamilies.IsFormallyUnramifiedInclusion (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra e Q y W) A → Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialsLinearIndependent (k := k) e Q y W →
  a₀ ∈ Q → (∀ a ∈ Q, ∃ n : ℕ, n • a₀ - a ∈ Q) → (∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, _root_.Desingularization.LogRegularModels.radical R (π R) = _root_.Desingularization.LogRegularModels.radical R {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀}) →
  Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π A e Q y W a₀

def IsLogChartOfDilatation : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ m : Fin r → ℤ)
  (B : Finset (Fin c)), Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π A e Q y W a₀ → m ∈ Q →
  (∀ R ∈ _root_.Desingularization.LogRegularModels.spec (Algebra.adjoin k ((A : Set K) ∪ (fun i => y i / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e m) '' (B : Set (Fin c)))),
    _root_.Desingularization.LogRegularModels.radical R (π' R) = _root_.Desingularization.LogRegularModels.radical R {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀}) →
  Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π' (Algebra.adjoin k ((A : Set K) ∪ (fun i => y i / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e m) '' (B : Set (Fin c)))) e Q
    (fun i => if i ∈ B then y i / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e m else y i) W a₀

def IsLogChartOfPromotion : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π π' : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (A : Subalgebra k K) (r c d : ℕ)
  (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin (c + 1) → K) (W : Fin d → K) (a₀ : Fin r → ℤ)
  (l : Fin (c + 1)) (t : Kˣ), Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π A e Q y W a₀ → (t : K) = y l →
  (∀ R ∈ _root_.Desingularization.LogRegularModels.spec A, _root_.Desingularization.LogRegularModels.radical R (π' R) = _root_.Desingularization.LogRegularModels.radical R {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀ * y l}) →
  ∃ Q' : AddSubmonoid (Fin (r + 1) → ℤ), (∀ a, a ∈ Q' ↔ Fin.init a ∈ Q ∧ 0 ≤ a (Fin.last r)) ∧
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π' A (Fin.snoc (α := fun _ => Kˣ) e t) Q' (fun i => y (l.succAbove i)) W
      (Fin.snoc (α := fun _ => ℤ) a₀ 1)

def FreeOfLogChartNonUnits : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (A S : Subalgebra k K) (r c d c' : ℕ)
  (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c → K) (W : Fin d → K) (a₀ : Fin r → ℤ)
  (b : Fin c' ↪ Fin c), Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π A e Q y W a₀ → S ∈ _root_.Desingularization.LogRegularModels.spec A → π S ⊆ S → _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π S →
  (∀ l, y (b l) ∈ _root_.Desingularization.LogRegularModels.nonUnits S) → Desingularization.LogResolution.RegularSystemMonomials.ExtendsToLogCoordinates π S fun l => y (b l)

def CenterIdealEqSpanOfExtends : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (S ξ : Subalgebra k K) (c : ℕ)
  (y : Fin c → K), Desingularization.SemistableReduction.BirationalAlgebra.IsPoint S → Desingularization.LogResolution.RegularSystemMonomials.ExtendsToLogCoordinates π S y → ξ ∈ _root_.Desingularization.LogRegularModels.spec S → _root_.Desingularization.LogRegularModels.nonUnits ξ = _root_.Desingularization.LogRegularModels.spanIn ξ (Set.range y) →
  Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ S = _root_.Desingularization.LogRegularModels.spanIn S (Set.range y)

def ExistsLogChartOfTransverseCut : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ R : Subalgebra k K) (c : ℕ) (g : K),
  Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R → ξ ∈ _root_.Desingularization.LogRegularModels.spec R → g ∈ R → g ≠ 0 → π R = _root_.Desingularization.LogRegularModels.spanIn R {g} → Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut π ξ R c →
  ∃ (A : Subalgebra k K) (r c₁ d : ℕ) (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) (y : Fin c₁ → K) (W : Fin d → K)
    (a₀ : Fin r → ℤ) (b : Fin c ↪ Fin c₁), Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart (Desingularization.SemistableReduction.Cubes.principalIdeal g) A e Q y W a₀ ∧ R ∈ _root_.Desingularization.LogRegularModels.spec A ∧
    (∀ a, a ∈ Q ↔ ∀ i, 0 ≤ a i) ∧ _root_.Desingularization.LogRegularModels.IsUnitIn A (g / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀) ∧
    (∀ m ∈ _root_.Desingularization.LogRegularModels.monomials π R, ∃ a ∈ Q, _root_.Desingularization.LogRegularModels.IsUnitIn R (m / Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a)) ∧
    Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R = _root_.Desingularization.LogRegularModels.spanIn R (Set.range fun l => y (b l)) ∧ _root_.Desingularization.LogRegularModels.nonUnits ξ = _root_.Desingularization.LogRegularModels.spanIn ξ (Set.range fun l => y (b l))

def TransverseCutOfLocalBlowup : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ R S : Subalgebra k K) (c : ℕ) (g : K),
  Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R → Desingularization.SemistableReduction.BirationalAlgebra.IsPoint S → ξ ∈ _root_.Desingularization.LogRegularModels.spec R → g ∈ R → g ≠ 0 → π R = _root_.Desingularization.LogRegularModels.spanIn R {g} → π S = _root_.Desingularization.LogRegularModels.spanIn S {g} → Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut π ξ R c →
  Desingularization.SemistableReduction.Cubes.IsLogBlowupPoint π R S → _root_.Desingularization.LogRegularModels.IsRegularWithNormalCrossings π S → S ≤ ξ → Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut π ξ S c

def DilatationPreservesTransverseCut : Prop := ∀ (K : Type u) [Field K] [Algebra k K] (X : _root_.Desingularization.LogRegularModels.Model k K) (π a : _root_.Desingularization.LogRegularModels.IdealSheaf k K) (ξ R R' : Subalgebra k K)
  (c : ℕ) (g : K), _root_.Desingularization.LogRegularModels.IsNormalVariety X → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X π → _root_.Desingularization.LogRegularModels.IsCoherentIdeal X a → R ∈ X → ξ ∈ _root_.Desingularization.LogRegularModels.spec R → g ≠ 0 → π R = _root_.Desingularization.LogRegularModels.spanIn R {g} → _root_.Desingularization.LogRegularModels.IsUnitIn ξ g →
  a R = _root_.Desingularization.LogRegularModels.spanIn R (Desingularization.SemistableReduction.SingularLocusIdeals.closureIdeal ξ R ∪ π R) → Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut π ξ R c → R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup X a → _root_.Desingularization.LogRegularModels.Dominates R' R →
  _root_.Desingularization.LogRegularModels.IsLogRegular (_root_.Desingularization.LogRegularModels.pullback X π) R' ∧ (R' ≤ ξ → Desingularization.LogResolution.RegularSystemMonomials.IsTransverseCut (_root_.Desingularization.LogRegularModels.pullback X π) ξ R' c ∧ _root_.Desingularization.LogRegularModels.pullback X a R' ⊆ _root_.Desingularization.LogRegularModels.pullback X π R')

end Desingularization.LogResolution.RegularSystemMonomials
