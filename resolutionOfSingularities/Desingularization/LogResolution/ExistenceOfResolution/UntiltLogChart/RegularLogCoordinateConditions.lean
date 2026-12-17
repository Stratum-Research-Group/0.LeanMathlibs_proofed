import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDimensionOverFinite.ChartDimensionCondition
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ZariskiChartConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLogCoordinateConditions
section

universe u

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsLogLiftOfTrivialEquation (kb : Type u) [CommRing kb] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra kb K] [FaithfulSMul kb K] (j : ℕ) (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb K j) (U U' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace kb K)
    (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart F.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) U) (c' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart F.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) U') (R R' : Subalgebra kb K),
    c.C.g = 0 → c'.C.g = 0 →
    R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A → R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c'.A → R ≤ R' → (∀ x ∈ R, x ∈ R' → (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' x → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x)) →
    c.A ≤ R' → (1 : K) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R' →
    (∀ i ∈ c.C.xs, ∃ (a : Fin c'.n → ℕ) (w : K), w ∈ R' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' w ∧ (∀ l, l ∉ c'.C.xs → a l = 0) ∧
      ((c.σ (c.C.coord i) : c.A) : K) = (∏ l, ((c'.σ (c'.C.coord l) : c'.A) : K) ^ a l) * w) →
    ∃ (c'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart F.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) U') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom F.p c.C c''.C), c''.C.g = 0 ∧ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c''.A ∧
      c.A ≤ c''.A ∧ (∀ s, ((c''.σ (L.Φ s) : c''.A) : K) = ((c.σ s : c.A) : K)) ∧
      ((Int.castRingHom c'.S).FiniteType → L.Φ.FiniteType) ∧
      ∃ h : c''.n = c'.n, (∀ i, i ∈ c''.C.xs ↔ finCongr h i ∈ c'.C.xs) ∧
        (∀ i, c''.C.α i = c'.C.α (finCongr h i)) ∧
        ∀ i, ((c''.σ (c''.C.coord i) : c''.A) : K) = ((c'.σ (c'.C.coord (finCongr h i)) : c'.A) : K)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasUniqueRingHoms (k : Type u) [CommRing k] : Prop := ∀ (B : Type u) [CommRing B] (f g : k →+* B), f = g

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsFiniteTypeChartWithRegularLogCoords (k : Type u) [CommRing k] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasUniqueRingHoms k →
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K j) (W U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K)
    (R : Subalgebra k K),
    F.IsBlowupModel W → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace U W → R ∈ U → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) R → (1 : K) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R →
    ∃ c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart F.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) U, R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A ∧ (∃ f : k →+* c.S, f.FiniteType) ∧
      ((F.p : K) = 0 → c.C.g = 0) ∧
      ∃ (_ : IsLocalRing R) (h : ∀ l ∈ c.C.xs, ((c.σ (c.C.coord l) : c.A) : K) ∈ R)
        (hm : ∀ l : c.C.xs, (⟨_, h l l.2⟩ : R) ∈ IsLocalRing.maximalIdeal R),
        LinearIndependent (IsLocalRing.ResidueField R)
          (fun l : c.C.xs => (IsLocalRing.maximalIdeal R).toCotangent ⟨_, hm l⟩)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsChartWithRegularLogCoordsByChar (k : Type u) [CommRing k] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasUniqueRingHoms k →
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K j) (W U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K)
    (R : Subalgebra k K),
    F.IsBlowupModel W → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsOpenSubspace U W → R ∈ U → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) R → (1 : K) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R →
    ∃ c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart F.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) U, R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A ∧
      ((F.p : K) ≠ 0 → ∃ f : k →+* c.S, f.FiniteType) ∧
      ((F.p : K) = 0 → c.C.g = 0 ∧ (Int.castRingHom c.S).FiniteType) ∧
      ∃ (_ : IsLocalRing R) (h : ∀ l ∈ c.C.xs, ((c.σ (c.C.coord l) : c.A) : K) ∈ R)
        (hm : ∀ l : c.C.xs, (⟨_, h l l.2⟩ : R) ∈ IsLocalRing.maximalIdeal R),
        LinearIndependent (IsLocalRing.ResidueField R)
          (fun l : c.C.xs => (IsLocalRing.maximalIdeal R).toCotangent ⟨_, hm l⟩)

def _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ExistsLogLiftRefiningChart (k : Type u) [CommRing k] : Prop :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.HasUniqueRingHoms k →
  ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (j : ℕ) (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K j) (U U' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K)
    (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart F.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) U) (c' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart F.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) U') (R R' : Subalgebra k K),
    R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c.A → R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c'.A → R ≤ R' → (∀ x ∈ R, x ∈ R' → (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' x → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R x)) →
    c.A ≤ R' → (1 : K) ∉ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π R' →
    (∀ i ∈ c.C.xs, ∃ (a : Fin c'.n → ℕ) (w : K), w ∈ R' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' w ∧ (∀ l, l ∉ c'.C.xs → a l = 0) ∧
      ((c.σ (c.C.coord i) : c.A) : K) = (∏ l, ((c'.σ (c'.C.coord l) : c'.A) : K) ^ a l) * w) →
    ∃ (c'' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart F.p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.pullback F.X F.π) U') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom F.p c.C c''.C), R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec c''.A ∧
      c.A ≤ c''.A ∧ (∀ s, ((c''.σ (L.Φ s) : c''.A) : K) = ((c.σ s : c.A) : K)) ∧
      (c.C.g = 0 → c'.C.g = 0 → c''.C.g = 0) ∧
      ((∃ f : k →+* c.S, True) → (∃ f' : k →+* c'.S, f'.FiniteType) → L.Φ.FiniteType) ∧
      ∃ h : c''.n = c'.n, (∀ i, i ∈ c''.C.xs ↔ finCongr h i ∈ c'.C.xs) ∧
        (∀ i, c''.C.α i = c'.C.α (finCongr h i)) ∧
        ∀ i, ((c''.σ (c''.C.coord i) : c''.A) : K) = ((c'.σ (c'.C.coord (finCongr h i)) : c'.A) : K)

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLogCoordinateConditions
