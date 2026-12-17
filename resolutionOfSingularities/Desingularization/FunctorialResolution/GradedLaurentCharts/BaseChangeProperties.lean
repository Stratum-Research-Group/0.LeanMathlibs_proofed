import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.LocalizationAndBaseChange
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.LocalCanonicalChains
namespace Desingularization.FunctorialResolution.GradedLaurentCharts.BaseChangeProperties
open AddMonoidAlgebra

universe u

section

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.BaseChangeFlatOfMonomialLocalization : Prop :=
  ∀ (k K K' : Type u) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] (r : ℕ)
    (R X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (φ : K →+* K') (B : Set K') (c : K) (m : Fin r → ℤ),
    c ≠ 0 → AddMonoidAlgebra.single m c ∈ R → R ≤ X →
    X ≤ Algebra.adjoin k ((R : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) ∪ {_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse c m}) →
    ∀ ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R, (∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) =
        AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff)) → ψ.Flat →
    ∃ ψ' : X →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X, (∀ x : X, ((ψ' x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) =
        AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff)) ∧ ψ'.Flat

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.BaseChangePreservesSaturation : Prop :=
  ∀ (k K K' : Type u) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] (r : ℕ)
    (X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (φ : K →+* K') (B : Set K') (a : K) (μ : Fin r → ℤ) (G : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)),
    AddMonoidAlgebra.single μ a ∈ X → G ⊆ (X : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) →
    ∀ ψ : X →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X, (∀ x : X, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) =
        AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff)) → ψ.Flat →
    ∀ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X, ∀ N : ℕ,
      z * (AddMonoidAlgebra.single μ (φ a) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) ^ N ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X)
        ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero f.coeff)) '' G) →
      z ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X)
        ((fun f : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r => AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero f.coeff)) '' _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.strictTransformSet X a μ G)

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartInclusionFlat : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r) (t : K),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X → t ≠ 0 → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.weightTwoMonomial D t ∈ X → AddMonoidAlgebra.single (-(2 • Pi.single D 1)) t⁻¹ ∈ X →
    (∀ (P : Ideal X) [P.IsPrime], _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsHomogeneousIdeal X P → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D X ≤ P →
      ∃ z ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddElements D X, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D X).map (algebraMap _ (Localization.AtPrime P)) =
        Ideal.span {algebraMap _ (Localization.AtPrime P) z}) →
    (Subalgebra.inclusion (inf_le_left : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X ≤ X)).toRingHom.Flat

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ZeroPartBaseChangeFlat : Prop :=
  ∀ (k K K' : Type u) [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K'] (r : ℕ)
    (X : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r) (φ : K →+* K') (B : Set K'), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra X →
    (Subalgebra.inclusion (inf_le_left : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X ≤ X)).toRingHom.Flat →
    ∀ ψ : X →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X, (∀ x : X, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B X) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) =
        AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff)) → ψ.Flat →
    ∃ ψ' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X), (∀ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X,
        ((ψ' x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.zeroPart D X)) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K' r) =
        AddMonoidAlgebra.ofCoeff (Finsupp.mapRange φ φ.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r).coeff)) ∧ ψ'.Flat

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.TraceIdealDescendsFromLocalization : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (D : Fin r)
    (c : K) (m : Fin r → ℤ), _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsGradedSubalgebra R → (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.oddIdeal D R).FG → c ≠ 0 → AddMonoidAlgebra.single m c ∈ R →
    ∀ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m, x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverted R c m) → ∃ (N : ℕ) (y : R), y ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.traceIdeal D R ∧
      (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * AddMonoidAlgebra.single m c ^ N = y

def _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonicalUnderSquareList : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] (r : ℕ)
    (_hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    (Sj IW pw : Ideal A) [pw.IsPrime] (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C)
    (Dom : Subalgebra A (FractionRing A) → Prop) (cidx : Fin r ↪ ℕ) (Dset : Finset (Fin r))
    (A' : Type u) [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')] (P' : Ideal A') [P'.IsPrime]
    (_hkA' : ∀ c : k, algebraMap k (FractionRing A') c ∈ Set.range (algebraMap A' (FractionRing A')))
    (φ₁ φ₂ : FractionRing A →+* FractionRing A')
    (_hφ₁ : ∀ c : k, φ₁ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c)
    (_hφ₂ : ∀ c : k, φ₂ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c)
    (a : A'), a ∉ P' →
    let B := Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}
    ∀ (N N' : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r) (D : Fin r), D ∈ Dset → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Dset N →
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodeInvariant Sj IW pw CI Dom cidx Dset N' → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonical φ₁ φ₂ B N N' → ∀ F F', _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N.chart N.weightTwoCoefficients D F →
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsSquareList N'.chart N'.weightTwoCoefficients D F' →
      _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime P'
        ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (N.constants : Set (FractionRing A))) ∪ φ₂ '' (N'.constants : Set _)))
          (φ₁ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.weightTwoCoefficients F})).restrictScalars A')
        ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (N.constants : Set (FractionRing A))) ∪ φ₂ '' (N'.constants : Set _)))
          (φ₂ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N'.weightTwoCoefficients F'})).restrictScalars A')

end

end Desingularization.FunctorialResolution.GradedLaurentCharts.BaseChangeProperties
