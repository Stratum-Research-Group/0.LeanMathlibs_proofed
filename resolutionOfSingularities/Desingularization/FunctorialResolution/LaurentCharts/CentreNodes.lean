import Desingularization.FunctorialResolution.FiberPointConstruction.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChainData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GradedLaurentCharts.DegreeZeroParts
import Desingularization.FunctorialResolution.GradedLaurentCharts.IteratedInversionData
import Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebraGradings
import Desingularization.FunctorialResolution.GradedLaurentCharts.NodesAndSteps
import Desingularization.FunctorialResolution.LaurentCharts.ArcsToLaurentData
import Desingularization.FunctorialResolution.LaurentCharts.ColumnChartDefinitions
import Desingularization.FunctorialResolution.LocalCanonicalChains
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.LocalCentersOfChains
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.SncCharts.GradedCentres.GradedCentre
import Desingularization.FunctorialResolution.TowerRulesOverPerfectFields.ColorIdealMonotone
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
open AlgebraicGeometry CategoryTheory AddMonoidAlgebra

universe u

section

section

variable {k : Type u} [Field k] {A : Type u} [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] {r : ℕ}

structure _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k (FractionRing A)]
    (r : ℕ) where
  baseSubalgebra : Subalgebra A (FractionRing A)
  chart : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)
  depth : ℕ
  exceptionalGenerators : Fin depth → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r
  residual : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r
  piCoefficient : FractionRing A
  piExponent : Fin r → ℤ
  coordinateScales : Fin r → FractionRing A

noncomputable instance _root_.Desingularization.FunctorialResolution.LaurentCharts.instInhabitedCentreBlowupNode (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A]
    [Algebra k (FractionRing A)] (r : ℕ) :
    Inhabited (_root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r) :=
  ⟨{ baseSubalgebra := ⊥, chart := ⊥, depth := 0, exceptionalGenerators := Fin.elim0, residual := 1, piCoefficient := 1, piExponent := 0, coordinateScales := fun _ => 1 }⟩

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode.toInversionNode (N : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNode k A r :=
  { constants := N.baseSubalgebra, chart := N.chart, numGeneratorSets := N.depth + 1, generatorSets := _root_.Desingularization.FunctorialResolution.LaurentCharts.exceptionalGeneratorSets N.exceptionalGenerators N.residual, piCoefficient := N.piCoefficient, piExponent := N.piExponent, weightTwoCoefficients := N.coordinateScales, divisorGenerators := fun _ => ∅ }

def _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList {K : Type u} [Field K] [Algebra k K] (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) (ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (b : ℕ)
    (τ : Fin r → K) (L : List (K × (Fin r → ℤ))) : Prop :=
  L ≠ [] ∧
  (∀ p ∈ L, p.1 ≠ 0 ∧ ∃ h : single p.2 p.1 ∈ R, (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ b) ∧
  (∀ x : R, x ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ b → ∃ a : Fin L.length → R,
    (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) = ∑ i, (a i : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) * single (L.get i).2 (L.get i).1) ∧
  ∀ (c : K) (m : Fin r → ℤ), ∀ h : single m c ∈ R, (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.gradedCentre R ρ b →
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ c m ∈ Submodule.span (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart R) ((fun p => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNorm τ p.1 p.2) '' {p | p ∈ L})

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild (N : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r) (b : ℕ) (L : List (FractionRing A × (Fin r → ℤ))) (l : ℕ) :
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r :=
  let g := L.getD l (1, 0)
  { baseSubalgebra := _root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (N.baseSubalgebra : Set (FractionRing A)) {x | x ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L} ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L).getD l 1)
    chart := _root_.Desingularization.FunctorialResolution.SncCharts.GradedCentres.centreBlowupChart N.chart N.residual b g.1 g.2
    depth := N.depth + 1
    exceptionalGenerators := Fin.snoc (α := fun _ => _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r) N.exceptionalGenerators (single g.2 g.1)
    residual := N.residual * _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.monomialInverse g.1 g.2 ^ b
    piCoefficient := N.piCoefficient
    piExponent := N.piExponent
    coordinateScales := N.coordinateScales }

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreLinks (Sj IW pw : Ideal A) (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C) (cidx : Fin r ↪ ℕ)
    (C : Subalgebra A (FractionRing A)) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (cπ : FractionRing A)
    (nπ : Fin r → ℤ) (τ : Fin r → FractionRing A) : Prop :=
  (∃ h : cπ ^ 2 * ∏ D : Fin r, τ D ^ (-(nπ D)) ∈ C,
    ∀ (Q : Ideal C) [Q.IsPrime], (Sj.map (algebraMap A C) ≤ Q ↔ (⟨_, h⟩ : C) ∈ Q)) ∧
  (∀ D : Fin r, ∀ (Q : Ideal C) [Q.IsPrime], ¬ Sj.map (algebraMap A C) ≤ Q →
    (CI C (cidx D) ≤ Q ↔ ∀ x : C, (∃ h : single 0 (x : FractionRing A) ∈ R,
      (⟨_, h⟩ : R) ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.divisorIdeal D R cπ nπ) → x ∈ Q)) ∧
  (∀ m : ℕ, m ∉ Set.range cidx → ∀ (Q : Ideal C) [Q.IsPrime],
    Q.comap (algebraMap A C) ≤ pw → ¬ CI C m ≤ Q) ∧
  (∀ (Q : Ideal C) [Q.IsPrime], Q.comap (algebraMap A C) ≤ pw →
    (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
      IW.map (algebraMap A (Localization.AtPrime Q)) = Ideal.span {t}) ∧
    (∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
      Sj.map (algebraMap A (Localization.AtPrime Q)) = Ideal.span {t}) ∧
    (IW.map (algebraMap A C) ≤ Q → Sj.map (algebraMap A C) ≤ Q ∨ ∃ D, CI C (cidx D) ≤ Q))

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant (Sj IW pw : Ideal A) (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C)
    (Dom : Subalgebra A (FractionRing A) → Prop) (cidx : Fin r ↪ ℕ) (b : ℕ) (N : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r) : Prop :=
  Dom N.baseSubalgebra ∧
  ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart N.chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) = (fun x => single 0 x) '' (N.baseSubalgebra : Set (FractionRing A))) ∧
  _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant N.chart N.exceptionalGenerators N.residual N.piCoefficient N.piExponent N.coordinateScales b ∧
  _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreLinks Sj IW pw CI cidx N.baseSubalgebra N.chart N.piCoefficient N.piExponent N.coordinateScales

end

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreListExists : Prop :=
  ∀ (k K : Type u) [Field k] [Field K] [Algebra k K] (r : ℕ) (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r)) {s : ℕ}
    (e : Fin s → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (ρ : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra K r) (cπ : K) (nπ : Fin r → ℤ) (τ : Fin r → K) (b : ℕ),
    2 ≤ b → _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant R e ρ cπ nπ τ b → ∃ L, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList R ρ b τ L

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupChartStep : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] (r : ℕ)
    (_hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    (Sj IW pw : Ideal A) (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C)
    (Dom : Subalgebra A (FractionRing A) → Prop) (cidx : Fin r ↪ ℕ) (b : ℕ) (N : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r),
    (∀ (C : Subalgebra A (FractionRing A)) (G : Set (FractionRing A)) (g : FractionRing A), g ≠ 0 → g ∈ G →
      Dom C → Dom (_root_.Desingularization.FunctorialResolution.normalizedBlowupSubalgebra (C : Set (FractionRing A)) G g)) →
    2 ≤ b → _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant Sj IW pw CI Dom cidx b N → ∀ L, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList N.chart N.residual b N.coordinateScales L → ∀ l < L.length,
      Dom (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N b L l).baseSubalgebra ∧
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N b L l).chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
        (fun x => single 0 x) '' ((_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N b L l).baseSubalgebra : Set (FractionRing A))

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreLinksStep : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] (r : ℕ)
    (_hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    (Sj IW pw : Ideal A) [pw.IsPrime] (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C)
    (Dom : Subalgebra A (FractionRing A) → Prop) (cidx : Fin r ↪ ℕ) (b : ℕ) (N : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ColumnIdealsMonotone CI Dom → 2 ≤ b → _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant Sj IW pw CI Dom cidx b N →
    ∀ L, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList N.chart N.residual b N.coordinateScales L → ∀ l < L.length, Dom (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N b L l).baseSubalgebra →
      (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N b L l).chart : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) =
        (fun x => single 0 x) '' ((_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N b L l).baseSubalgebra : Set (FractionRing A)) →
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariant (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N b L l).chart (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N b L l).exceptionalGenerators (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N b L l).residual N.piCoefficient N.piExponent N.coordinateScales (b - 1) →
      _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreLinks Sj IW pw CI cidx (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N b L l).baseSubalgebra (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N b L l).chart N.piCoefficient N.piExponent N.coordinateScales

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreListCosupport : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] (r : ℕ)
    (Sj IW pw : Ideal A) (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C)
    (Dom : Subalgebra A (FractionRing A) → Prop) (cidx : Fin r ↪ ℕ) (b : ℕ) (N : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r),
    2 ≤ b → _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant Sj IW pw CI Dom cidx b N → ∀ L, _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList N.chart N.residual b N.coordinateScales L →
    ∃ e : ℕ, ∀ a ∈ Sj ^ e, algebraMap A (FractionRing A) a ∈ Submodule.span N.baseSubalgebra {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L}

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupOverlapStep : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] (r : ℕ)
    (_hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    (Sj IW pw : Ideal A) (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C)
    (Dom : Subalgebra A (FractionRing A) → Prop) (cidx : Fin r ↪ ℕ) (b : ℕ) (N N' : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r),
    2 ≤ b → _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant Sj IW pw CI Dom cidx b N → _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant Sj IW pw CI Dom cidx b N' →
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap N.toInversionNode N'.toInversionNode → ∀ L L', _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList N.chart N.residual b N.coordinateScales L → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList N'.chart N'.residual b N'.coordinateScales L' →
    Submodule.span (Algebra.adjoin A ((N.baseSubalgebra : Set (FractionRing A)) ∪ N'.baseSubalgebra)) {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L} =
        Submodule.span (Algebra.adjoin A ((N.baseSubalgebra : Set (FractionRing A)) ∪ N'.baseSubalgebra)) {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N'.coordinateScales L'} ∧
      ∀ l < L.length, ∀ l' < L'.length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N b L l).toInversionNode (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N' b L' l').toInversionNode

def _root_.Desingularization.FunctorialResolution.LaurentCharts.IsSmoothAtPrime {R R'' : Type u} [CommRing R] [CommRing R''] (ψ : R →+* R'') (P : Ideal R'') [P.IsPrime] : Prop :=
  (Localization.localRingHom (P.comap ψ) P ψ rfl).Flat ∧
  ∃ (e : ℕ) (w : Fin e → R''), Ideal.span (((Localization.localRingHom (P.comap ψ) P ψ rfl) ''
      (IsLocalRing.maximalIdeal (Localization.AtPrime (P.comap ψ)) : Set _)) ∪
      Set.range (fun i => algebraMap R'' (Localization.AtPrime P) (w i))) =
        IsLocalRing.maximalIdeal (Localization.AtPrime P) ∧
    ringKrullDim (Localization.AtPrime P) = ringKrullDim (Localization.AtPrime (P.comap ψ)) + e

def _root_.Desingularization.FunctorialResolution.LaurentCharts.SmoothBaseChangeSmoothAtPrimes : Prop :=
  ∀ (k : Type u) [Field k] (A A' : Type u) [CommRing A] [IsDomain A] [CommRing A'] [IsDomain A']
    [Algebra k (FractionRing A)] [Algebra k (FractionRing A')] (r : ℕ) (b : A →+* A'), b.Smooth →
    ∀ (φ : FractionRing A →+* FractionRing A'),
      (∀ x, φ (algebraMap A (FractionRing A) x) = algebraMap A' (FractionRing A') (b x)) →
      (∀ c : k, φ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c) →
    ∀ (a : A') (R : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)), Algebra.FiniteType k R →
      (∀ x : A, single 0 (algebraMap A (FractionRing A) x) ∈ R) →
    let B := Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}
    ∀ ψ : R →+* _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R, (∀ x : R, ((ψ x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R) : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A') r) =
        ofCoeff (Finsupp.mapRange φ φ.map_zero (x : _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r).coeff)) →
    ∀ (P : Ideal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.baseChangeChart φ B R)) [P.IsPrime], _root_.Desingularization.FunctorialResolution.LaurentCharts.IsSmoothAtPrime ψ P

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupCanonicalStep : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [IsDomain A] [Algebra k (FractionRing A)] (r : ℕ)
    (_hkA : ∀ c : k, algebraMap k (FractionRing A) c ∈ Set.range (algebraMap A (FractionRing A)))
    (Sj IW pw : Ideal A) (CI : ∀ C : Subalgebra A (FractionRing A), ℕ → Ideal C)
    (Dom : Subalgebra A (FractionRing A) → Prop) (cidx : Fin r ↪ ℕ) (b : ℕ)
    (A' : Type u) [CommRing A'] [IsDomain A'] [Algebra k (FractionRing A')] (P' : Ideal A') [P'.IsPrime]
    (_hkA' : ∀ c : k, algebraMap k (FractionRing A') c ∈ Set.range (algebraMap A' (FractionRing A')))
    (b₁ b₂ : A →+* A') (_hb₁ : b₁.Smooth) (_hb₂ : b₂.Smooth) (φ₁ φ₂ : FractionRing A →+* FractionRing A')
    (_hφb₁ : ∀ x, φ₁ (algebraMap A (FractionRing A) x) = algebraMap A' (FractionRing A') (b₁ x))
    (_hφb₂ : ∀ x, φ₂ (algebraMap A (FractionRing A) x) = algebraMap A' (FractionRing A') (b₂ x))
    (_hφ₁ : ∀ c : k, φ₁ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c)
    (_hφ₂ : ∀ c : k, φ₂ (algebraMap k (FractionRing A) c) = algebraMap k (FractionRing A') c)
    (a : A'), a ∉ P' →
    let B := Set.range (algebraMap A' (FractionRing A')) ∪ {(algebraMap A' (FractionRing A') a)⁻¹}
    ∀ (N N' : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r), 2 ≤ b → _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant Sj IW pw CI Dom cidx b N → _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant Sj IW pw CI Dom cidx b N' →
      _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonical φ₁ φ₂ B N.toInversionNode N'.toInversionNode → ∀ L L', _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList N.chart N.residual b N.coordinateScales L → _root_.Desingularization.FunctorialResolution.LaurentCharts.IsCentreList N'.chart N'.residual b N'.coordinateScales L' →
      _root_.Desingularization.FunctorialResolution.SubmodulesAgreeAtPrime P'
        ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (N.baseSubalgebra : Set (FractionRing A))) ∪ φ₂ '' (N'.baseSubalgebra : Set _)))
          (φ₁ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N.coordinateScales L})).restrictScalars A')
        ((Submodule.span (Algebra.adjoin A' ((φ₁ '' (N.baseSubalgebra : Set (FractionRing A))) ∪ φ₂ '' (N'.baseSubalgebra : Set _)))
          (φ₂ '' {g | g ∈ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.squareNormList N'.coordinateScales L'})).restrictScalars A') ∧
      ∀ l < L.length, ∀ l' < L'.length, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonical φ₁ φ₂ B (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N b L l).toInversionNode (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupChild N' b L' l').toInversionNode

def _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainChartsIntegrallyClosed : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] (r : ℕ) (C : _root_.Desingularization.FunctorialResolution.FiberPointConstruction.ChainData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (k : Type u) [Field k]
    [Algebra k (FractionRing A)] (Rg : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (τ : Fin r → FractionRing A),
    _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainLinksToLaurentSubalgebra C Rg τ → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent Rg ≤ Rg

attribute [local instance] _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.algebraFunctionField

noncomputable def _root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupRoot {A : Type u} [CommRing A] [IsDomain A] {k : Type u} [Field k] [Algebra k (FractionRing A)]
    {r : ℕ} (C : Subalgebra A (FractionRing A)) (Rg : Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing A) r)) (cπ : FractionRing A)
    (nπ : Fin r → ℤ) (τ : Fin r → FractionRing A) : _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNode k A r :=
  { baseSubalgebra := C, chart := Rg, depth := 0, exceptionalGenerators := Fin.elim0, residual := single nπ cπ, piCoefficient := cπ, piExponent := nπ, coordinateScales := τ }

def _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupRootInvariant : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X)
    [IsDomain Γ(W.variety.X, ⊤)] (w : W.variety.X) (𝔞 : Ideal Γ(W.variety.X, ⊤))
    (CI : ∀ C : Subalgebra Γ(W.variety.X, ⊤) (FractionRing Γ(W.variety.X, ⊤)), ℕ → Ideal C)
    (n : ℕ) (mc : ℕ → ℕ) (gens : ℕ → ℕ → List (FractionRing Γ(W.variety.X, ⊤))) (par : ℕ → ℕ → ℕ × ℕ)
    (r : ℕ) (cidx : Fin r ↪ ℕ) (Rg : ℕ → Subalgebra k (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r))
    (cπ : ℕ → FractionRing Γ(W.variety.X, ⊤)) (nπ : ℕ → Fin r → ℤ) (τ : ℕ → Fin r → FractionRing Γ(W.variety.X, ⊤)),
    _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.GradedChartSkeletonAt R W hW w 𝔞 CI n mc gens par r cidx Rg 1 (fun i _ => {single (nπ i) (cπ i)}) cπ nπ τ →
    (∀ i < mc n, (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.degreeZeroPart (Rg i) : Set (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.LaurentAlgebra (FractionRing Γ(W.variety.X, ⊤)) r)) =
        (fun x => single 0 x) '' (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n i : Set (FractionRing Γ(W.variety.X, ⊤))) ∧
      _root_.Desingularization.FunctorialResolution.LaurentCharts.IsLaurentChartInvariant (Rg i) (cπ i) (nπ i) (τ i) ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.integralClosureInLaurent (Rg i) ≤ Rg i) →
    ∃ b : ℕ, _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsAdmissibleChainPrefix R W hW w 𝔞 n mc gens par ∧
      ∀ i < mc n, ∀ i' < mc n,
        _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupNodeInvariant (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal CI (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.IsPrincipalNormalChart 𝔞) cidx b
          (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupRoot (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n i) (Rg i) (cπ i) (nπ i) (τ i)) ∧
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesOverlap (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupRoot (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n i) (Rg i) (cπ i) (nπ i) (τ i)).toInversionNode
          (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupRoot (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n i') (Rg i') (cπ i') (nπ i') (τ i')).toInversionNode ∧
        ∀ (Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hY : IsAffine Y.variety.X) (_hYd : IsDomain Γ(Y.variety.X, ⊤)) (y : Y.variety.X), R.IsGenericUnresolvedPoint Y y →
          ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W, b₁.morphism y = w → b₂.morphism y = w →
          ∀ (φ₁ φ₂ : FractionRing Γ(W.variety.X, ⊤) →+* FractionRing Γ(Y.variety.X, ⊤)),
            (∀ x, φ₁ (algebraMap _ _ x) = algebraMap _ _ (b₁.morphism.appTop.hom x)) →
            (∀ x, φ₂ (algebraMap _ _ x) = algebraMap _ _ (b₂.morphism.appTop.hom x)) →
            ∃ a : Γ(Y.variety.X, ⊤), a ∉ (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint Y hY y).asIdeal ∧
              _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.ChartNodesCanonical φ₁ φ₂ (Set.range (algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤))) ∪
                {(algebraMap Γ(Y.variety.X, ⊤) (FractionRing Γ(Y.variety.X, ⊤)) a)⁻¹})
                (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupRoot (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n i) (Rg i) (cπ i) (nπ i) (τ i)).toInversionNode
                (_root_.Desingularization.FunctorialResolution.LaurentCharts.centreBlowupRoot (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.normalizedBlowupChain Γ(W.variety.X, ⊤) gens par n i') (Rg i') (cπ i') (nπ i') (τ i')).toInversionNode

def _root_.Desingularization.FunctorialResolution.LaurentCharts.IteratedChartDataOfLaurentChartDataFromSteps : Prop :=
  _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreSequenceInvariantStep.{u} → _root_.Desingularization.FunctorialResolution.LaurentCharts.IteratedInversionOfCentreSequenceEnd.{u} → _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreListExists.{u} → _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupChartStep.{u} → _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreLinksStep.{u} → _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreListCosupport.{u} →
    _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupOverlapStep.{u} → _root_.Desingularization.FunctorialResolution.LaurentCharts.SmoothBaseChangeSmoothAtPrimes.{u} → _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupCanonicalStep.{u} → _root_.Desingularization.FunctorialResolution.LaurentCharts.ChainChartsIntegrallyClosed.{u} → _root_.Desingularization.FunctorialResolution.LaurentCharts.CentreBlowupRootInvariant.{u} →
    _root_.Desingularization.FunctorialResolution.LaurentCharts.WeightDataOfLaurentData _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.colorVanishingIdeal.{u}

end

end Desingularization.FunctorialResolution.LaurentCharts.CentreNodes
