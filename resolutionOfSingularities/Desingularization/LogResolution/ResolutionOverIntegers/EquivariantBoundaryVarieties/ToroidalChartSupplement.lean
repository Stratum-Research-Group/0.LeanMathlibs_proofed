import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
open scoped BigOperators
section
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

end

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast (k : Type u) [CommRing k] (p : ℕ) : Prop := (Ideal.span {(p : k)}).IsMaximal

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PerfectResidueFields (k : Type u) [CommRing k] (p : ℕ) : Prop :=
  ∀ m : Ideal k, m.IsMaximal → (p : k) ∈ m → ∀ a : k, ∃ b : k, b ^ p - a ∈ m

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

end

variable (k : Type u) [CommRing k]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.BoundaryPointsOfToroidalChartGood : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K)
  (A : Subalgebra k K) (p : ℕ) {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ),
  p.Prime → ¬ IsUnit (p : k) → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast k p → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α → (∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' (π R') = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.radicalIn R' {_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α}) →
  ∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e α ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R' → ∃ C : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogCoordinates R' (π R'),
    ∀ a ∈ C.Q, ∃ q ∈ Q, ∃ u, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R' u ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial C.e a = u * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChartBaseChange : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (A : Subalgebra k K) (p : ℕ)
  {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ),
  p.Prime → ¬ IsUnit (p : k) → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast k p → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α →
  ∀ (l : ℕ) (K' : Type u) [Field K'] [Algebra K K'] [Algebra k K'] [IsScalarTower k K K'] (t : Fin l → K'ˣ),
  AlgebraicIndependent K (fun i => (t i : K')) → IntermediateField.adjoin K (Set.range fun i => (t i : K')) = ⊤ →
  ∀ Q' : AddSubmonoid (Fin (r + l) → ℤ), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsToric Q' → (∀ q ∈ Q, Fin.append q 0 ∈ Q') →
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q' (Fin.append α 0) →
  ∀ e' : Fin (r + l) → K'ˣ, e' = Fin.append (fun i => Units.map (algebraMap K K' : K →* K') (e i)) t →
  ∀ A' : Subalgebra k K', A' = Algebra.adjoin k ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mapToExtensionField (K' := K') A : Set K') ∪ {f | ∃ q ∈ Q', f = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e' q}) →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A' ∧ Nonempty (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A' Q' e' (Fin.append α 0)) ∧
    ∀ Q'' : AddSubmonoid (Fin (r + l) → ℤ), Q'' ≤ Q' → (∀ q ∈ Q', ∃ n : ℕ, 0 < n ∧ n • q ∈ Q'') →
      A' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization (Algebra.adjoin k ((_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mapToExtensionField (K' := K') A : Set K') ∪ {f | ∃ q ∈ Q'', f = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e' q}))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChartMonomialStructure : Prop := ∀ (K : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] (A : Subalgebra k K) (p : ℕ)
  {r : ℕ} (Q : AddSubmonoid (Fin r → ℤ)) (e : Fin r → Kˣ) (α : Fin r → ℤ),
  p.Prime → ¬ IsUnit (p : k) → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast k p → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α → ∀ R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A,
  (∀ f ∈ R, f ≠ 0 → ∃ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsReducedMonomialExpansion R e Q s h ∧ f = ∑ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * h q) ∧
  (∀ lam : (Fin r → ℤ) →+ ℤ, (∀ q ∈ Q, 0 ≤ lam q) → (∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q) → lam q = 0) →
    (∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.nonUnitsIn R → 0 < lam q) →
    ∃ v : K → WithTop ℤ, (∀ f ∈ R, ∀ g ∈ R, v (f * g) = v f + v g ∧ min (v f) (v g) ≤ v (f + g)) ∧
      (∀ f ∈ R, v f = ⊤ ↔ f = 0) ∧
      ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsReducedMonomialExpansion R e Q s h →
        v (∑ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * h q) = s.inf (fun q => ((lam q : ℤ) : WithTop ℤ))) ∧
  (∀ m ∈ R, m ≠ 0 → (∃ n : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e (n • α) / m ∈ R) → ∃ q ∈ Q, ∃ u, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R u ∧ m = u * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q) ∧
  (∀ E, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonoidIdeal Q E → ∀ q ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet R e E ↔ ∃ b ∈ Q, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e b) ∧ q + b ∈ E) ∧
  (∀ E E', _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonoidIdeal Q E → _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonoidIdeal Q E' →
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet R e E ∩ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet R e E' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet R e (E ∩ E') ∧
    ∀ q ∈ Q, {f | f ∈ R ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * f ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet R e E} = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet R e {b | b ∈ Q ∧ q + b ∈ E}) ∧
  (∀ E, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMonoidIdeal Q E → ∀ (s : Finset (Fin r → ℤ)) (h : (Fin r → ℤ) → K), _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsReducedMonomialExpansion R e Q s h →
    ((∑ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q * h q) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet R e E ↔ ∀ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialSpanOfSet R e E))

end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
