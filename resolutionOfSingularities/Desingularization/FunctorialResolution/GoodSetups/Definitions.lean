import Desingularization.FunctorialResolution.ChainConstruction.Definitions
import Desingularization.FunctorialResolution.FormalTubes.EtaleCoordinateChart.FamilyData
import Desingularization.FunctorialResolution.GradedLaurentCharts.ChartChains
import Desingularization.FunctorialResolution.GroupoidQuotient.QuotientConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.EtaleChartConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.JetBasisChangeIdeal
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FittingValueAtArcs
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetTransitionCondition
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartSubalgebra
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.PieceDimensionBoundCondition
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimension
import Desingularization.FunctorialResolution.Ingredients.NormalizedBlowupProperties
import Desingularization.FunctorialResolution.JetGroupoidData
import Desingularization.FunctorialResolution.JetTubes.JetSetup.Defs
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.NormalizedReesAlgebra.Definitions
import Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule.PrincipalizationInputs
import Desingularization.FunctorialResolution.ProofSteps.JetNeighborhoodsAndCharts
import Desingularization.FunctorialResolution.SetupOverBase.StepConditions
import Desingularization.FunctorialResolution.SncCharts.Definitions
import Desingularization.FunctorialResolution.SncCharts.Ingredients.NormalCrossingsAndDescent
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.GoodSetups.Definitions
universe u

open Polynomial

section

section

variable {A K : Type u} [CommRing A] [CommRing K] [Algebra A K]

def _root_.Desingularization.FunctorialResolution.GoodSetups.FractionsCompatible (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] : Prop := True

def _root_.Desingularization.FunctorialResolution.GoodSetups.IsCartierOnCharts (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) : Prop :=
  ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
    Q.chartParameter h₁ h₂ ∈ nonZeroDivisors (Q.Chart h₁ h₂) ∧
    Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂}

def _root_.Desingularization.FunctorialResolution.GoodSetups.IsSmoothOffCenter (k : Type u) [Field k] [Algebra k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) : Prop :=
  ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
    letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
    letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
    Algebra.Smooth k[X] (Localization.Away (Q.chartParameter h₁ h₂))

def _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodChart (k : Type u) [Field k] [Algebra k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {n n' : ℕ} {m₁ m₂ : K}
    (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)) (D h h₃ : ℕ) : Prop :=
  letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
  letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
  Algebra.Smooth k[X] (Localization.Away (Q.chartParameter h₁ h₂)) ∧
  (∀ P : PrimeSpectrum (Localization.Away (Q.chartParameter h₁ h₂)),
    Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away (Q.chartParameter h₁ h₂))
      P.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away (Q.chartParameter h₁ h₂)))) = D) ∧
  Q.chartParameter h₁ h₂ ^ h ∈ _root_.Desingularization.FunctorialResolution.FormalTubes.fittingIdeal (Q.Chart h₁ h₂) (KaehlerDifferential k[X] (Q.Chart h₁ h₂)) D ∧
  ∀ F : _root_.Desingularization.FunctorialResolution.FormalTubes.GenericallySmoothFamily k (Q.Chart h₁ h₂), F.parameter = Q.chartParameter h₁ h₂ → _root_.Desingularization.FunctorialResolution.FormalTubes.AnnihilatesH1Cotangent F h₃

def _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData {B KB : Type u} [CommRing B] [CommRing KB] [Algebra B KB] [Algebra A B] (φ : K →+* KB) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K)
    (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) : Prop :=
  φ.comp (algebraMap A K) = (algebraMap B KB).comp (algebraMap A B) ∧ QB.baseIdeal = Q.baseIdeal.map (algebraMap A B) ∧
  ∃ Φ : TensorProduct A B Q.bigradedAlgebra ≃ₐ[B] QB.bigradedAlgebra, ∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (b : B),
    ((Φ (b ⊗ₜ Q.generator hx) : QB.bigradedAlgebra) : AddMonoidAlgebra KB (ℕ × ℕ)) = AddMonoidAlgebra.single ν (algebraMap B KB b * φ x)

abbrev _root_.Desingularization.FunctorialResolution.GoodSetups.IsPieceDecomposition (k : Type u) [Field k] [Algebra k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (s : Finset ℕ) (ed : ℕ → K) : Prop :=
  _root_.Desingularization.FunctorialResolution.ChainConstruction.IsDimensionDecomposition k Q s ed

def _root_.Desingularization.FunctorialResolution.GoodSetups.SplitsAlong (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) {ι : Type} (N : ι → Submodule A K) : Prop :=
  iSupIndep N ∧ ∀ ν, ∀ x ∈ Q.piece ν, ∃ (s : Finset ι) (y : ι → K), (∀ a ∈ s, y a ∈ Q.piece ν ∧ y a ∈ N a) ∧ x = ∑ a ∈ s, y a

def _root_.Desingularization.FunctorialResolution.GoodSetups.HasNonunitPieceCharts (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) : Prop :=
  ∀ e ∈ Q.piece 0, IsIdempotentElem e → (∀ a : A, algebraMap A K a * e = 0 → 1 - a ∉ Q.baseIdeal) →
    ∃ (c c' : K) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)), c * e = c ∧ ¬ IsUnit (Q.chartParameter hc hc')

def _root_.Desingularization.FunctorialResolution.GoodSetups.IsJetFieldData (k : Type u) [Field k] [Algebra k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (q m : ℕ) (J : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q))
    (κ' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m) (w : Fin J.rank → K) (σV : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q →ₐ[k] A) {d : ℕ}
    (τ : Fin d → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q) (t : Fin d → A) : Prop :=
  Q.IsJetBasis q m κ' J w ∧ Q.IsPresentedInDegree J.degreeBound ∧
  (∀ x : A, κ' ⟨_, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal q x⟩ = Ideal.Quotient.mk _ (x ^ q)) ∧
  (∀ c, Ideal.Quotient.mk (Q.baseIdeal ^ m) (σV c) = κ' c) ∧
  @Algebra.Etale (MvPolynomial (Fin d) k) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q) _ _ (MvPolynomial.aeval τ).toRingHom.toAlgebra ∧
  (MvPolynomial.aeval (fun i => Ideal.Quotient.mk Q.baseIdeal (t i)) : MvPolynomial (Fin d) k →ₐ[k] A ⧸ Q.baseIdeal).toRingHom.Etale ∧
  ∀ i, τ i = ⟨_, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal q (t i)⟩

def _root_.Desingularization.FunctorialResolution.GoodSetups.IsJetWeighting {R : Type u} [CommRing R] (J : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation R) {Γ : Type} [AddCommMonoid Γ] (wt : Fin J.rank → Γ) : Prop :=
  (∀ i j l, J.DegreesInRange i j → J.mulCoeff i j l ≠ 0 → wt l = wt i + wt j) ∧ (∀ l, J.unitCoeff l ≠ 0 → wt l = 0) ∧
  ∀ i l, J.levelMap i l ≠ 0 → wt l = wt i

end

def _root_.Desingularization.FunctorialResolution.GoodSetups.BaseChangeBasicProperties : Prop :=
  ∀ (A K B KB : Type u) [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB] [Algebra B KB]
    [Algebra A B] (φ : K →+* KB) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB), _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ Q QB →
    (∀ ν x, x ∈ Q.piece ν → φ x ∈ QB.piece ν) ∧ (∀ ν, QB.piece ν = Submodule.span B (φ '' (Q.piece ν : Set K))) ∧
    (Q.bigradedAlgebra.FG → QB.bigradedAlgebra.FG) ∧ (∀ n₁, Q.IsPresentedInDegree n₁ → QB.IsPresentedInDegree n₁) ∧
    ∀ (C KC : Type u) [CommRing C] [CommRing KC] [Algebra C KC] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
      (ψ : KB →+* KC) (QC : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData C KC), _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData ψ QB QC → _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData (ψ.comp φ) Q QC

def _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothNeighborhoodWithSection : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [IsReduced A] (IS : Ideal A) [IS.IsPrime],
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra k A') (_ : IsScalarTower k A A'),
      Algebra.Etale A A' ∧ Algebra.FiniteType k A' ∧ IsReduced A' ∧ (IS.map (algebraMap A A')).IsPrime ∧
      (IS.map (algebraMap A A')).comap (algebraMap A A') = IS ∧
      (IsRegularLocalRing (Localization.AtPrime IS) → IsDomain A') ∧
      ∃ (ρ : A' ⧸ IS.map (algebraMap A A') →ₐ[k] A') (d : ℕ) (t : Fin d → A'),
        (∀ x, Ideal.Quotient.mk _ (ρ x) = x) ∧
        (MvPolynomial.aeval (fun i => Ideal.Quotient.mk (IS.map (algebraMap A A')) (t i)) :
          MvPolynomial (Fin d) k →ₐ[k] A' ⧸ IS.map (algebraMap A A')).toRingHom.Etale

def _root_.Desingularization.FunctorialResolution.GoodSetups.JetsSplitByWeight : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A] [Algebra.FiniteType k A]
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (e m n₁ : ℕ), Q.baseIdeal.IsPrime → (∀ ν, (Q.piece ν).FG) → m ≤ p ^ e →
    ∀ {ι : Type} (N : ι → Submodule A K), _root_.Desingularization.FunctorialResolution.GoodSetups.SplitsAlong Q N →
    ∃ g : A, g ∉ Q.baseIdeal ∧
      letI : Algebra (Localization.Away g) (Localization.Away (algebraMap A K g)) :=
        (Localization.awayMap (algebraMap A K) g).toAlgebra
      ∀ (Q' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData (Localization.Away g) (Localization.Away (algebraMap A K g))),
        Q'.baseIdeal = Q.baseIdeal.map (algebraMap A (Localization.Away g)) →
        (∀ ν, Q'.piece ν = Submodule.span (Localization.Away g)
          (algebraMap K (Localization.Away (algebraMap A K g)) '' (Q.piece ν : Set K))) →
        ∀ κ' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q'.baseIdeal (p ^ e) →ₐ[k] Localization.Away g ⧸ Q'.baseIdeal ^ m,
          (∀ x, κ' ⟨_, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.pow_mem_frobeniusPowerSubalgebra k Q'.baseIdeal (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e))) →
          ∃ (J : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q'.baseIdeal (p ^ e))) (w : Fin J.rank → Localization.Away (algebraMap A K g))
            (wt : Fin J.rank → ι), J.degreeBound = n₁ ∧ Q'.IsJetBasis (p ^ e) m κ' J w ∧
            ∀ i, ∃ x ∈ N (wt i), w i = algebraMap K (Localization.Away (algebraMap A K g)) x

def _root_.Desingularization.FunctorialResolution.GoodSetups.JetFieldsExistAfterBaseChange : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A K : Type u) [CommRing A]
    [CommRing K] [Algebra A K] [Algebra k A] [Algebra.FiniteType k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K), Q.baseIdeal.IsPrime →
    (∀ ν, (Q.piece ν).FG) → ∀ ρ : A ⧸ Q.baseIdeal →ₐ[k] A, (∀ x, Ideal.Quotient.mk _ (ρ x) = x) →
    ∀ (d : ℕ) (t : Fin d → A),
      (MvPolynomial.aeval (fun i => Ideal.Quotient.mk Q.baseIdeal (t i)) : MvPolynomial (Fin d) k →ₐ[k] A ⧸ Q.baseIdeal).toRingHom.Etale →
    ∀ {ι : Type} (N : ι → Submodule A K), _root_.Desingularization.FunctorialResolution.GoodSetups.SplitsAlong Q N →
    ∀ (e m : ℕ), 1 ≤ m → m ≤ p ^ e → ∀ n₁ : ℕ, Q.IsPresentedInDegree n₁ →
    ∃ g' : A, g' ∉ Q.baseIdeal ∧
      ∀ (B KB : Type u) [CommRing B] [CommRing KB] [Algebra B KB] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
        [IsLocalization.Away g' B] (φ : K →+* KB) (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB), _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ Q QB →
        ∃ (J : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e))) (κ' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e) →ₐ[k] B ⧸ QB.baseIdeal ^ m) (w : Fin J.rank → KB)
          (wt : Fin J.rank → ι) (σV : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e) →ₐ[k] B) (τ : Fin d → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e)),
          J.degreeBound = n₁ ∧ _root_.Desingularization.FunctorialResolution.GoodSetups.IsJetFieldData k QB (p ^ e) m J κ' w σV τ (fun i => algebraMap A B (t i)) ∧
          ∀ i, ∃ x ∈ N (wt i), w i = φ x

def _root_.Desingularization.FunctorialResolution.GoodSetups.JetFieldsLocalize : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (B KB : Type u) [CommRing B]
    [CommRing KB] [Algebra B KB] [Algebra k B] [Algebra.FiniteType k B] (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB), QB.baseIdeal.IsPrime →
    ∀ (e m : ℕ), 1 ≤ m → m ≤ p ^ e →
    ∀ (J : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e))) (κ' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e) →ₐ[k] B ⧸ QB.baseIdeal ^ m) (w : Fin J.rank → KB)
      (σV : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e) →ₐ[k] B) (d : ℕ) (τ : Fin d → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e)) (t : Fin d → B),
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsJetFieldData k QB (p ^ e) m J κ' w σV τ t →
    ∀ (f : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e)), σV f ∉ QB.baseIdeal →
    ∀ (B' KB' : Type u) [CommRing B'] [CommRing KB'] [Algebra B' KB'] [Algebra B B'] [Algebra k B']
      [IsScalarTower k B B'] [IsLocalization.Away (σV f) B'] (φ : KB →+* KB') (QB' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B' KB'), _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ QB QB' →
    ∃ (ι : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e) →ₐ[k] _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal (p ^ e)) (κ'' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal (p ^ e) →ₐ[k] B' ⧸ QB'.baseIdeal ^ m)
      (σV' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB'.baseIdeal (p ^ e) →ₐ[k] B'),
      (∀ x : B, (ι ⟨_, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.pow_mem_frobeniusPowerSubalgebra k QB.baseIdeal (p ^ e) x⟩ : B' ⧸ QB'.baseIdeal) =
        Ideal.Quotient.mk _ (algebraMap B B' x ^ (p ^ e))) ∧
      (∀ c, σV' (ι c) = algebraMap B B' (σV c)) ∧
      _root_.Desingularization.FunctorialResolution.GoodSetups.IsJetFieldData k QB' (p ^ e) m (J.map ι.toRingHom) κ'' (fun i => φ (w i)) σV' (fun i => ι (τ i))
        (fun i => algebraMap B B' (t i))

def _root_.Desingularization.FunctorialResolution.GoodSetups.ChartConstantBoundsExist : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K), Q.bigradedAlgebra.FG → _root_.Desingularization.FunctorialResolution.GoodSetups.IsSmoothOffCenter k Q →
    ∃ h h₃ : ℕ, _root_.Desingularization.FunctorialResolution.SetupOverBase.ChartConstantBounds k Q h h₃

def _root_.Desingularization.FunctorialResolution.GoodSetups.DomainHasSinglePiece : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [CommRing K] [IsDomain K] [Algebra A K] [Algebra k A]
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K), _root_.Desingularization.FunctorialResolution.GoodSetups.IsSmoothOffCenter k Q → ∃ D : ℕ, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HasRelativeDimension k Q D ∧ _root_.Desingularization.FunctorialResolution.GoodSetups.IsPieceDecomposition k Q {D} (fun _ => 1)

def _root_.Desingularization.FunctorialResolution.GoodSetups.SplitsOfPieceDecomposition : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K)
    (s : Finset ℕ) (ed : ℕ → K), _root_.Desingularization.FunctorialResolution.GoodSetups.IsPieceDecomposition k Q s ed →
    _root_.Desingularization.FunctorialResolution.GoodSetups.SplitsAlong Q (fun D : s => LinearMap.eqLocus (LinearMap.mulRight A (ed D)) LinearMap.id)

def _root_.Desingularization.FunctorialResolution.GoodSetups.RelativeDimensionAddsUnderSmoothBaseChange : Prop :=
  ∀ (k : Type u) [Field k] (A K B KB : Type u) [CommRing A] [CommRing K] [Algebra A K] [CommRing B] [CommRing KB]
    [Algebra B KB] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B] [Algebra.Smooth A B] (l : ℕ),
    Module.Free B (KaehlerDifferential A B) → Module.finrank B (KaehlerDifferential A B) = l →
    ∀ (φ : K →+* KB) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB), _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ Q QB →
    ∀ (D : ℕ) (e : K), e ∈ Q.piece 0 → IsIdempotentElem e →
      (∀ Qe : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (Localization.Away e), _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IsRestriction Q e Qe → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HasRelativeDimension k Qe D) →
      ∀ QBe : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B (Localization.Away (φ e)), _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IsRestriction QB (φ e) QBe → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HasRelativeDimension k QBe (D + l)

def _root_.Desingularization.FunctorialResolution.GoodSetups.PieceChartsSmoothOfRelativeDimension : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (D : ℕ) (e : K), e ∈ Q.piece 0 → IsIdempotentElem e →
    (∀ Qe : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (Localization.Away e), _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IsRestriction Q e Qe → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HasRelativeDimension k Qe D) →
    ∀ {n n' : ℕ} {w₁ w₂ : K} (h₁ : w₁ ∈ Q.piece (n + 1, 0)) (h₂ : w₂ ∈ Q.piece (0, n' + 1)), w₁ * e = w₁ →
      letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
      letI := _root_.Desingularization.FunctorialResolution.FormalTubes.polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
      Algebra.Smooth k[X] (Localization.Away (Q.chartParameter h₁ h₂)) ∧
      ∀ P : PrimeSpectrum (Localization.Away (Q.chartParameter h₁ h₂)),
        Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away (Q.chartParameter h₁ h₂))
          P.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away (Q.chartParameter h₁ h₂)))) = D

def _root_.Desingularization.FunctorialResolution.GoodSetups.BaseChangeChartsGood : Prop :=
  ∀ (k : Type u) [Field k] (A K C KC : Type u) [CommRing A] [CommRing K] [Algebra A K] [CommRing C] [CommRing KC]
    [Algebra C KC] [Algebra k A] [Algebra k C] [Algebra A C] [IsScalarTower k A C] [Algebra.FiniteType k A]
    [Algebra.FiniteType k C] [IsReduced K] (M : Submonoid A) [IsLocalization M C] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K), Q.bigradedAlgebra.FG →
    ∀ h h₃ : ℕ, _root_.Desingularization.FunctorialResolution.SetupOverBase.ChartConstantBounds k Q h h₃ → ∀ (s : Finset ℕ) (ed : ℕ → K), _root_.Desingularization.FunctorialResolution.GoodSetups.IsPieceDecomposition k Q s ed →
    ∀ (φ : K →+* KC) (QC : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData C KC), _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ Q QC →
    ∀ a ∈ s, ∀ b ∈ s, ∀ (n n' : ℕ) (m₁ m₂ : KC) (h₁ : m₁ ∈ QC.piece (n + 1, 0)) (h₂ : m₂ ∈ QC.piece (0, n' + 1)),
      m₁ * φ (ed a) = m₁ → m₂ * φ (ed b) = m₂ → _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodChart k QC h₁ h₂ (if a = b then a else 0) h h₃

def _root_.Desingularization.FunctorialResolution.GoodSetups.PieceDimensionLeJetRankAdd : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    [Algebra.FiniteType k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (q m d : ℕ) (t : Fin d → A), Q.baseIdeal ≠ ⊤ → Q.bigradedAlgebra.FG → _root_.Desingularization.FunctorialResolution.GoodSetups.IsCartierOnCharts Q → _root_.Desingularization.FunctorialResolution.GoodSetups.HasNonunitPieceCharts Q →
    (MvPolynomial.aeval (fun i => Ideal.Quotient.mk Q.baseIdeal (t i)) : MvPolynomial (Fin d) k →ₐ[k] A ⧸ Q.baseIdeal).toRingHom.Etale →
    1 ≤ m → ∀ (κ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m) (J : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)) (w : Fin J.rank → K),
      Q.IsJetBasis q m κ J w → Q.IsPresentedInDegree J.degreeBound →
    ∀ (e : K) (D : ℕ), e ∈ Q.piece 0 → IsIdempotentElem e → (∃ i, w i * e = w i) →
      (∀ Qe : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (Localization.Away e), _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.IsRestriction Q e Qe → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HasRelativeDimension k Qe D) → D ≤ J.rank + d

def _root_.Desingularization.FunctorialResolution.GoodSetups.TubeExistsOfChartBounds : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [Algebra k A] [CommRing K] [Algebra A K] [IsReduced K]
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (q m : ℕ) [IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] (S : _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m), _root_.Desingularization.FunctorialResolution.GoodSetups.IsCartierOnCharts Q →
    ∀ Dij : Fin S.jetData.rank → Fin S.jetData.rank → ℕ,
    (∀ (i j : Fin S.jetData.rank) (a' b' : ℕ), S.jetData.degree i = (a' + 1, 0) → S.jetData.degree j = (0, b' + 1) →
      ∀ (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)),
        _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodChart k Q h₁ h₂ (Dij i j) S.fittingExponent S.h₃ ∧ Dij i j ≤ S.jetData.rank + S.dim) →
    Nonempty S.TubeCover

def _root_.Desingularization.FunctorialResolution.GoodSetups.JetWeightsOfSplitting : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K)
    {Γ : Type} [AddCommMonoid Γ] (N : Γ → Submodule A K), _root_.Desingularization.FunctorialResolution.GoodSetups.SplitsAlong Q N → (1 : K) ∈ N 0 →
    (∀ a b x y, x ∈ N a → y ∈ N b → x * y ∈ N (a + b)) →
    ∀ (q m : ℕ) (κ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q →ₐ[k] A ⧸ Q.baseIdeal ^ m) (J : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)) (w : Fin J.rank → K)
      (wt : Fin J.rank → Γ), Q.IsJetBasis q m κ J w → (∀ i, w i ∈ N (wt i)) → _root_.Desingularization.FunctorialResolution.GoodSetups.IsJetWeighting J wt

def _root_.Desingularization.FunctorialResolution.GoodSetups.HasTorusOfJetWeights : Prop :=
  ∀ (k R : Type u) [Field k] [CommRing R] [Algebra k R] (J : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation R) (r : ℕ) (wt : Fin J.rank → Fin r →₀ ℕ),
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsJetWeighting J wt → _root_.Desingularization.FunctorialResolution.SncCharts.Ingredients.ContainsDiagonalTorus k R J.rank r (fun i D => (wt i D : ℤ)) (J.basisChangeIdeal k)

def _root_.Desingularization.FunctorialResolution.GoodSetups.HasSetupPackage (k : Type u) [Field k] {B KB : Type u} [CommRing B] [Algebra k B] [CommRing KB] [Algebra B KB]
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) {ι : Type} (P : ι → KB → Prop) : Prop :=
  ∃ (q m : ℕ) (dom : IsDomain (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)) (S : @_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup k _ B KB _ _ _ _ Q q m dom)
    (_ : @_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeCover k _ B KB _ _ _ _ Q q m dom S) (wt : Fin (@_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.jetData k _ B KB _ _ _ _ Q q m dom S).rank → ι),
    S.groupoidIdeal = S.jetData.basisChangeIdeal k ∧ ∀ i, P (wt i) (S.jetElements i)

def _root_.Desingularization.FunctorialResolution.GoodSetups.JetPackageAfterLocalization : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A] [Algebra.FiniteType k A] [IsReduced K]
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K), Q.bigradedAlgebra.FG → ∀ h h₃ : ℕ, _root_.Desingularization.FunctorialResolution.SetupOverBase.ChartConstantBounds k Q h h₃ → ∀ (s : Finset ℕ) (ed : ℕ → K), _root_.Desingularization.FunctorialResolution.GoodSetups.IsPieceDecomposition k Q s ed →
    ∀ (B KB : Type u) [CommRing B] [CommRing KB] [Algebra B KB] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
      [Algebra.FiniteType k B] (g' : A) [IsLocalization.Away g' B] (φ : K →+* KB) (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB),
      _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ Q QB → QB.baseIdeal.IsPrime →
    ∀ (M e m : ℕ), 3 * h + h₃ + 2 ≤ M → m = 2 * M → m ≤ p ^ e →
    ∀ (J : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e))) (κ' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e) →ₐ[k] B ⧸ QB.baseIdeal ^ m) (w : Fin J.rank → KB)
      (σV : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e) →ₐ[k] B) (d : ℕ) (τ : Fin d → _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e)) (t : Fin d → B),
      _root_.Desingularization.FunctorialResolution.GoodSetups.IsJetFieldData k QB (p ^ e) m J κ' w σV τ t →
    ∀ piece : Fin J.rank → ℕ, (∀ i, piece i ∈ s) → (∀ i, w i * φ (ed (piece i)) = w i) →
    ∀ f : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e), σV f ∉ QB.baseIdeal →
      (∀ (R' : Type u) [CommRing R'] [IsDomain R'] [Algebra k R'] (ψ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e) →ₐ[k] R'),
        @IsLocalization.Away _ _ f R' _ (ψ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e) →+* R').toAlgebra →
        ∃ (L N : ℕ) (n₀ : ℤ) (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (_root_.Desingularization.FunctorialResolution.GroupoidQuotient.GeneralLinearVariables J.rank) k))
          (IB aB : Ideal (MvPolynomial (Fin L) k)) (κ : Fin L → MvPolynomial (Fin J.rank × Fin J.rank) R')
          (c1 : MvPolynomial (Fin L) k →ₐ[k] _root_.Desingularization.FunctorialResolution.GroupoidQuotient.MatrixCoordinateLocalization R' J.rank 1),
          _root_.Desingularization.FunctorialResolution.JetGroupoidData k R' (J.map (ψ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e) →+* R'))
            ((J.map (ψ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k QB.baseIdeal (p ^ e) →+* R')).basisChangeIdeal k) 1 1 L N n₀ ρ IB aB κ c1) →
    ∀ (B' KB' : Type u) [CommRing B'] [CommRing KB'] [Algebra B' KB'] [Algebra B B'] [Algebra k B']
      [IsScalarTower k B B'] [IsLocalization.Away (σV f) B'] [Algebra.FiniteType k B'] [IsReduced B'] [IsReduced KB']
      (φ' : KB →+* KB') (QB' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B' KB'), _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ' QB QB' → _root_.Desingularization.FunctorialResolution.GoodSetups.IsCartierOnCharts QB' → _root_.Desingularization.FunctorialResolution.GoodSetups.HasNonunitPieceCharts QB' → _root_.Desingularization.FunctorialResolution.GoodSetups.FractionsCompatible B' KB' →
      _root_.Desingularization.FunctorialResolution.GoodSetups.HasSetupPackage k QB' (fun (i : Fin J.rank) y => y = φ' (w i))

def _root_.Desingularization.FunctorialResolution.GoodSetups.LocalSetupPackageExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A] [Algebra.FiniteType k A] [IsReduced K]
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K), Q.baseIdeal.IsPrime → Q.bigradedAlgebra.FG → (∀ ν, (Q.piece ν).FG) → _root_.Desingularization.FunctorialResolution.GoodSetups.IsSmoothOffCenter k Q →
    ∀ ρ : A ⧸ Q.baseIdeal →ₐ[k] A, (∀ x, Ideal.Quotient.mk _ (ρ x) = x) → ∀ (d : ℕ) (t : Fin d → A),
      (MvPolynomial.aeval (fun i => Ideal.Quotient.mk Q.baseIdeal (t i)) : MvPolynomial (Fin d) k →ₐ[k] A ⧸ Q.baseIdeal).toRingHom.Etale →
    ∀ (s : Finset ℕ) (ed : ℕ → K), _root_.Desingularization.FunctorialResolution.GoodSetups.IsPieceDecomposition k Q s ed →
    ∀ {ι : Type} (N : ι → Submodule A K), _root_.Desingularization.FunctorialResolution.GoodSetups.SplitsAlong Q N → (∀ a, ∃ D ∈ s, ∀ x ∈ N a, x * ed D = x) →
    ∃ g' : A, g' ∉ Q.baseIdeal ∧
      ∀ (B KB : Type u) [CommRing B] [CommRing KB] [Algebra B KB] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
        [IsLocalization.Away g' B] (φ : K →+* KB) (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB), _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ Q QB →
      ∃ h : B, h ∉ QB.baseIdeal ∧
        ∀ (B' KB' : Type u) [CommRing B'] [CommRing KB'] [Algebra B' KB'] [Algebra B B'] [Algebra k B']
          [IsScalarTower k B B'] [IsLocalization.Away h B'] [Algebra.FiniteType k B'] [IsReduced B'] [IsReduced KB']
          (φ' : KB →+* KB') (QB' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B' KB'), _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ' QB QB' → _root_.Desingularization.FunctorialResolution.GoodSetups.IsCartierOnCharts QB' → _root_.Desingularization.FunctorialResolution.GoodSetups.HasNonunitPieceCharts QB' → _root_.Desingularization.FunctorialResolution.GoodSetups.FractionsCompatible B' KB' →
          _root_.Desingularization.FunctorialResolution.GoodSetups.HasSetupPackage k QB' (fun a y => ∃ x ∈ N a, y = φ' (φ x))

def _root_.Desingularization.FunctorialResolution.GoodSetups.JetTransitionPointExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (e m : ℕ), 0 < m → m ≤ p ^ e →
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K),
  ∀ (κ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e) →ₐ[k] A ⧸ Q.baseIdeal ^ m),
    (∀ x : A, κ ⟨_, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e))) →
  ∀ (J : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e))) (w : Fin J.rank → K), Q.IsJetBasis (p ^ e) m κ J w → Q.IsPresentedInDegree J.degreeBound →
  ∀ (B KB : Type u) [CommRing B] [CommRing KB] [Algebra B KB] [Algebra k B]
    (a b : A →ₐ[k] B),
  ∀ (φa φb : K →+* KB) (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB), @_root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData A K _ _ _ B KB _ _ _ (a : A →+* B).toAlgebra φa Q QB →
    @_root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData A K _ _ _ B KB _ _ _ (b : A →+* B).toAlgebra φb Q QB →
  ∀ (l : ℕ) (β : Fin l → B) (aT bT : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e) →ₐ[k] _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β)
    (can : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β →ₐ[k] B ⧸ (Q.baseIdeal.map a) ^ m)
    (aM bM : A ⧸ Q.baseIdeal ^ m →ₐ[k] B ⧸ (Q.baseIdeal.map a) ^ m),
    (∀ x : A, aM (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (a x)) →
    (∀ x : A, bM (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (b x)) →
    can.comp aT = aM.comp κ → can.comp bT = bM.comp κ →
    (letI : Algebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)) (A ⧸ Q.baseIdeal ^ m) := κ.toRingHom.toAlgebra
     letI : Algebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β) := (aT : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e) →+* _).toAlgebra
     letI : Algebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)) (B ⧸ (Q.baseIdeal.map a) ^ m) := (aM.toRingHom.comp κ.toRingHom).toAlgebra
     ∀ (aMS : A ⧸ Q.baseIdeal ^ m →ₐ[_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)] B ⧸ (Q.baseIdeal.map a) ^ m)
       (canS : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β →ₐ[_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)] B ⧸ (Q.baseIdeal.map a) ^ m),
       (∀ x, aMS x = aM x) → (∀ y, canS y = can y) →
       Function.Bijective (Algebra.TensorProduct.productMap aMS canS)) →
    (letI : Algebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)) (A ⧸ Q.baseIdeal ^ m) := κ.toRingHom.toAlgebra
     letI : Algebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)) (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β) := (bT : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e) →+* _).toAlgebra
     letI : Algebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)) (B ⧸ (Q.baseIdeal.map a) ^ m) := (bM.toRingHom.comp κ.toRingHom).toAlgebra
     ∀ (bMS : A ⧸ Q.baseIdeal ^ m →ₐ[_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)] B ⧸ (Q.baseIdeal.map a) ^ m)
       (canS : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β →ₐ[_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)] B ⧸ (Q.baseIdeal.map a) ^ m),
       (∀ x, bMS x = bM x) → (∀ y, canS y = can y) →
       Function.Bijective (Algebra.TensorProduct.productMap bMS canS)) →
    ∃ xT : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.FrameGroupoidRing k (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e)) J.rank →+* _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerAdjoinSubalgebra k (Q.baseIdeal.map a) (p ^ e) l β,
      _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.IsPointOf (J.basisChangeIdeal k) xT ∧ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointSource xT = (aT : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e) →+* _) ∧ _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointTarget xT = (bT : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal (p ^ e) →+* _) ∧
      ∀ i, φa (w i) - ∑ s : {s // J.degree s = J.degree i},
          algebraMap B KB (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.quotientLift _ (can (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.pointMatrix xT s.1 i))) * φb (w s.1) ∈ (Q.baseIdeal.map a) ^ m • QB.piece (J.degree i)

def _root_.Desingularization.FunctorialResolution.GoodSetups.ChartFittingIdealNormalizedBlowupBaseChange : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    [Algebra.FiniteType k A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K), Q.bigradedAlgebra.FG →
    ∀ (c c' : K) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)) (R₀ : Type u) [CommRing R₀]
      (ρ : R₀ →+* Q.Chart hc hc'), Function.Injective ρ →
      (∀ z : Q.Chart hc hc', (∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)),
          z = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j) ↔
        z ∈ Set.range ρ) →
    ∀ D : ℕ,
      let TF : Ideal (Q.Chart hc hc') := Ideal.span {Q.chartParameter hc hc'} * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartFittingIdeal k Q hc hc' D
      Ideal.map ρ (Ideal.comap ρ TF) = TF ∧
      ∀ g ∈ Ideal.comap ρ TF,
        letI : Algebra R₀ (Q.Chart hc hc') := ρ.toAlgebra
        ∃ Φ : TensorProduct R₀ (Q.Chart hc hc')
            (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra (Ideal.comap ρ TF) g) ≃ₐ[Q.Chart hc hc'] _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra TF (ρ g),
          ∀ y : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra (Ideal.comap ρ TF) g,
            ((Φ (1 ⊗ₜ y) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChartSubalgebra TF (ρ g)) : Localization.Away (ρ g)) =
              Localization.awayMap ρ g (y : Localization.Away g)

def _root_.Desingularization.FunctorialResolution.GoodSetups.ChartFittingIdealBaseChange : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A K B KB : Type u) [CommRing A] [CommRing K] [Algebra A K] [CommRing B]
    [CommRing KB] [Algebra B KB] [Algebra k A] [Algebra k B] [Algebra A B] [IsScalarTower k A B]
    [Algebra.FiniteType k A] [Algebra.Smooth A B] (l : ℕ),
    Module.Free B (KaehlerDifferential A B) → Module.finrank B (KaehlerDifferential A B) = l →
    ∀ (φK : K →+* KB) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB), Q.bigradedAlgebra.FG → _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φK Q QB →
    ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1))
      (h₁B : φK m₁ ∈ QB.piece (n + 1, 0)) (h₂B : φK m₂ ∈ QB.piece (0, n' + 1))
      (ψ : Q.Chart h₁ h₂ →+* QB.Chart h₁B h₂B),
      (∀ (ν : ℕ × ℕ) (x : K) (hx : x ∈ Q.piece ν) (hxB : φK x ∈ QB.piece ν),
        ψ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) (Q.generator hx)) = algebraMap QB.bigradedAlgebra (QB.Chart h₁B h₂B) (QB.generator hxB)) →
      (∀ a : A, ψ (algebraMap A (Q.Chart h₁ h₂) a) = algebraMap B (QB.Chart h₁B h₂B) (algebraMap A B a)) →
      ∀ D : ℕ,
        Ideal.map ψ (Ideal.span {Q.chartParameter h₁ h₂} * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartFittingIdeal k Q h₁ h₂ D) =
          Ideal.span {QB.chartParameter h₁B h₂B} * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.chartFittingIdeal k QB h₁B h₂B (D + l)

def _root_.Desingularization.FunctorialResolution.GoodSetups.NonunitPieceChartsExist : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [IsNoetherianRing A] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K)
    (𝔈 : Submodule A K) (IS : Ideal A), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS → 𝔈.FG → (∃ x ∈ 𝔈, x ∈ nonZeroDivisors K) →
    (∃ g ∈ IS, algebraMap A K g ∈ nonZeroDivisors K) → _root_.Desingularization.FunctorialResolution.GoodSetups.HasNonunitPieceCharts Q

noncomputable def _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (𝔟 : Submodule A K) (f : K) :
    Subalgebra A (Localization.Away f) :=
  (integralClosure (Algebra.adjoin A {x | ∃ g ∈ 𝔟, x = algebraMap K (Localization.Away f) g *
    IsLocalization.Away.invSelf f}) (Localization.Away f)).restrictScalars A

def _root_.Desingularization.FunctorialResolution.GoodSetups.NormalizedBlowupChartEmbedsInReesChart : Prop :=
  ∀ (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] (𝔈 : Submodule A K) (IS : Ideal A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K),
    _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS → ∀ (c c' : K) (hc : c ∈ Q.piece (0 + 1, 0)) (hc' : c' ∈ Q.piece (0, 0 + 1)),
      c ∈ 𝔈 → c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS →
      ∃ ρ : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c') →+* Q.Chart hc hc', Function.Injective ρ ∧
        (∀ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)) (y : _root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c')),
          (y : Localization.Away (c * c')) = algebraMap K _ x * IsLocalization.Away.invSelf (c * c') ^ j →
            ρ y = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j) ∧
        ∀ z : Q.Chart hc hc', (∃ (j : ℕ) (x : K) (hx : x ∈ Q.piece (j, j)),
            z = algebraMap Q.bigradedAlgebra (Q.Chart hc hc') (Q.generator hx) * IsLocalization.Away.invSelf (Q.generator hc * Q.generator hc') ^ j) ↔
          z ∈ Set.range ρ

def _root_.Desingularization.FunctorialResolution.GoodSetups.NormalizedBlowupChartRegularOffCenter : Prop :=
  ∀ (k : Type u) [Field k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    [Algebra.FiniteType k A] (𝔈 : Submodule A K) (IS : Ideal A) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K), _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS → Q.bigradedAlgebra.FG →
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsSmoothOffCenter k Q → ∀ c ∈ 𝔈, ∀ c' ∈ 𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS,
      ∀ (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GoodSetups.normalizedBlowupChartAway (𝔈 * (𝔈 * _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.ofIdeal IS)) (c * c'))) [𝔓.IsPrime],
        ¬ IS.map (algebraMap A _) ≤ 𝔓 → IsRegularLocalRing (Localization.AtPrime 𝔓)

def _root_.Desingularization.FunctorialResolution.GoodSetups.IsReesDatum {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K) (𝔈 : Submodule A K)
    (IS : Ideal A) : Prop :=
  IsArtinianRing K ∧ IsReduced K ∧ _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q 𝔈 IS ∧ 𝔈.FG ∧ (∃ x ∈ 𝔈, IsUnit x) ∧
  (∃ g ∈ IS, IsUnit (algebraMap A K g)) ∧ Q.bigradedAlgebra.FG ∧ (∀ ν, (Q.piece ν).FG) ∧
  ∀ y : K, ∃ (n : ℕ) (x₁ x₂ : K), x₁ ∈ 𝔈 ^ n ∧ x₂ ∈ 𝔈 ^ n ∧ IsUnit x₂ ∧ y * x₂ = x₁

section

variable {A : Type u} [CommRing A] {r : ℕ}

def _root_.Desingularization.FunctorialResolution.GoodSetups.IsPolynomialReesData (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (𝔞 𝔟 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) : Prop :=
  _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsIntegralClosureReesData Q (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.weightedMonomialSubmodule (𝔟 ^ 1 * IS ^ 1) 𝔞 𝔡 d) IS

def _root_.Desingularization.FunctorialResolution.GoodSetups.IsMonomialMapOver {B : Type u} [CommRing B] (f : A →+* B) (φ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r) : Prop :=
  φ.comp (algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) =
    (algebraMap (MvPolynomial (Fin r) B) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)).comp (MvPolynomial.map f)

noncomputable def _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule (A : Type u) [CommRing A] (r : ℕ) (a : Fin r →₀ ℕ) : Submodule A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) :=
  Submodule.span A {y | ∃ e ∈ nonZeroDivisors A, ∃ c : A,
    algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (MvPolynomial.C e) * y =
      algebraMap (MvPolynomial (Fin r) A) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) (MvPolynomial.monomial a c)}

def _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodOffCenterOnBlowupCharts (𝔞 𝔟 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) : Prop :=
  ∀ f ∈ 𝔟, ∀ (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 f)) [𝔓.IsPrime],
    ¬ (IS.map (algebraMap A _) ≤ 𝔓) → _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.IsMonomialRegular (C := Localization.AtPrime 𝔓) 𝔞 𝔡 d

def _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts (𝔟 J : Ideal A) : Prop :=
  ∀ f ∈ 𝔟, ∀ (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 f)) [𝔓.IsPrime],
    ∃ g ∈ nonZeroDivisors (Localization.AtPrime 𝔓), J.map (algebraMap A (Localization.AtPrime 𝔓)) = Ideal.span {g}

def _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodPolynomialBase (𝔞 𝔟 IS I : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) : Prop :=
  (∃ 𝔧 : Ideal A, 𝔟 = 𝔞 * 𝔧) ∧ Even d ∧ _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodOffCenterOnBlowupCharts 𝔞 𝔟 IS 𝔡 d ∧ _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts 𝔟 𝔞 ∧ _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts 𝔟 IS ∧ _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts 𝔟 I ∧ (∀ D, _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts 𝔟 (𝔡 D)) ∧
  (∃ x ∈ 𝔞, x ∈ nonZeroDivisors A) ∧ (∃ x ∈ 𝔟, x ∈ nonZeroDivisors A) ∧ (∃ x ∈ IS, x ∈ nonZeroDivisors A) ∧
  ∃ N e : ℕ, (↑(𝔞 ^ N * IS ^ e) : Set A) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet 𝔟 ∧ (𝔟 : Set A) ⊆ _root_.Desingularization.FunctorialResolution.Ingredients.integralClosureSet (𝔞 ^ N * IS)

end

def _root_.Desingularization.FunctorialResolution.GoodSetups.PolynomialReesDataExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [IsReduced A] {r : ℕ} (𝔞 𝔟 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ),
    ∃ Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r), _root_.Desingularization.FunctorialResolution.GoodSetups.IsPolynomialReesData Q 𝔞 𝔟 IS 𝔡 d ∧ Q.bigradedAlgebra.FG ∧ (∀ ν, (Q.piece ν).FG) ∧ _root_.Desingularization.FunctorialResolution.GoodSetups.IsCartierOnCharts Q ∧
      (Even d → _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodOffCenterOnBlowupCharts 𝔞 𝔟 IS 𝔡 d → _root_.Desingularization.FunctorialResolution.GoodSetups.IsSmoothOffCenter k Q) ∧
      ((∃ x ∈ 𝔞, x ∈ nonZeroDivisors A) → (∃ x ∈ 𝔟, x ∈ nonZeroDivisors A) → (∃ x ∈ IS, x ∈ nonZeroDivisors A) →
        _root_.Desingularization.FunctorialResolution.GoodSetups.HasNonunitPieceCharts Q)

def _root_.Desingularization.FunctorialResolution.GoodSetups.PolynomialReesDataBaseChange : Prop :=
  ∀ (k : Type u) [Field k] (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] [Algebra A B]
    [IsScalarTower k A B] [Algebra.FiniteType k A] [IsReduced A] [Algebra.Smooth A B] (r : ℕ),
    ∃ φ : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r →+* _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r, _root_.Desingularization.FunctorialResolution.GoodSetups.IsMonomialMapOver (algebraMap A B) φ ∧ (∀ a, ∀ x ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r a, φ x ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule B r a) ∧
      ∀ (𝔞 𝔟 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)) (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)),
        _root_.Desingularization.FunctorialResolution.GoodSetups.IsPolynomialReesData Q 𝔞 𝔟 IS 𝔡 d → _root_.Desingularization.FunctorialResolution.GoodSetups.IsPolynomialReesData QB (𝔞.map (algebraMap A B)) (𝔟.map (algebraMap A B)) (IS.map (algebraMap A B))
          (fun D => (𝔡 D).map (algebraMap A B)) d → _root_.Desingularization.FunctorialResolution.GoodSetups.IsBaseChangeData φ Q QB

def _root_.Desingularization.FunctorialResolution.GoodSetups.PolynomialReesDataSplitsByWeight : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [IsReduced A] {r : ℕ} (𝔞 𝔟 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r)),
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsPolynomialReesData Q 𝔞 𝔟 IS 𝔡 d → _root_.Desingularization.FunctorialResolution.GoodSetups.SplitsAlong Q (_root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r) ∧ (1 : _root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField A r) ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r 0 ∧
      ∀ a b x y, x ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r a → y ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r b → x * y ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule A r (a + b)

def _root_.Desingularization.FunctorialResolution.GoodSetups.GoodOffCenterMulPrincipal : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] {r : ℕ} (𝔞 𝔧 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ),
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodOffCenterOnBlowupCharts 𝔞 𝔞 IS 𝔡 d →
    (∀ a ∈ 𝔞, ∀ (𝔮 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a)) [𝔮.IsPrime], ¬ (IS.map (algebraMap A _) ≤ 𝔮) →
      ∃ g ∈ nonZeroDivisors (Localization.AtPrime 𝔮), 𝔧.map (algebraMap A (Localization.AtPrime 𝔮)) = Ideal.span {g}) →
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodOffCenterOnBlowupCharts 𝔞 (𝔞 * 𝔧) IS 𝔡 d

def _root_.Desingularization.FunctorialResolution.GoodSetups.GoodPolynomialBaseSmoothPullback : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A B : Type u) [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    [Algebra.FiniteType k A] [IsReduced A] [Algebra.FiniteType k B] [IsReduced B] (f : A →ₐ[k] B),
    (f : A →+* B).Smooth → ∀ {r : ℕ} (𝔞 𝔟 IS I : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ), _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodPolynomialBase 𝔞 𝔟 IS I 𝔡 d →
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodPolynomialBase (𝔞.map f) (𝔟.map f) (IS.map f) (I.map f) (fun D => (𝔡 D).map f) d

def _root_.Desingularization.FunctorialResolution.GoodSetups.MonomialFractionsCompatible : Prop := ∀ (B : Type u) [CommRing B] (r : ℕ), _root_.Desingularization.FunctorialResolution.GoodSetups.FractionsCompatible B (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B r)

def _root_.Desingularization.FunctorialResolution.GoodSetups.HasRingSetupPackage (k : Type u) [Field k] {A : Type u} (B' : Type u) [CommRing A] [CommRing B'] [Algebra k B']
    (f : A →+* B') {r : ℕ} (𝔞 𝔟 IS : Ideal A) (𝔡 : Fin r → Ideal A) (d : ℕ) : Prop :=
  ∃ (Q : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B' (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField B' r)) (D : ℕ), _root_.Desingularization.FunctorialResolution.GoodSetups.IsPolynomialReesData Q (𝔞.map f) (𝔟.map f) (IS.map f) (fun E => (𝔡 E).map f) d ∧
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HasRelativeDimension k Q D ∧ _root_.Desingularization.FunctorialResolution.GoodSetups.HasSetupPackage k Q (fun a y => y ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule B' r a)

def _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothNeighborhoodWithPackage : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A : Type u) [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] {r : ℕ} (𝔞 𝔟 IS I : Ideal A) [IS.IsPrime] (𝔡 : Fin r → Ideal A) (d : ℕ),
    IsRegularLocalRing (Localization.AtPrime IS) → _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodPolynomialBase 𝔞 𝔟 IS I 𝔡 d →
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra A B) (_ : Algebra k B) (_ : IsScalarTower k A B)
      (_ : Algebra.FiniteType k B) (h : B),
      (algebraMap A B).Smooth ∧ (IS.map (algebraMap A B)).IsPrime ∧
      (IS.map (algebraMap A B)).comap (algebraMap A B) = IS ∧ h ∉ IS.map (algebraMap A B) ∧
      ∀ (B' : Type u) [CommRing B'] [Algebra B B'] [Algebra k B'] [IsScalarTower k B B'] [IsLocalization.Away h B']
        [Algebra.FiniteType k B'] [IsReduced B'], _root_.Desingularization.FunctorialResolution.GoodSetups.HasRingSetupPackage k B' ((algebraMap B B').comp (algebraMap A B)) 𝔞 𝔟 IS 𝔡 d

section

open AlgebraicGeometry CategoryTheory

noncomputable abbrev _root_.Desingularization.FunctorialResolution.GoodSetups.globalSectionsAlgebra {k : Type u} [Field k] {s : ℕ} (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) : Algebra k Γ(W.variety.X, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ W.variety.s.appTop).hom.toAlgebra

attribute [local instance] _root_.Desingularization.FunctorialResolution.GoodSetups.globalSectionsAlgebra

variable {k : Type u} [Field k] {s j : ℕ}

def _root_.Desingularization.FunctorialResolution.GoodSetups.IsPushedFromNormalization (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (𝔞 : Ideal Γ(W.variety.X, ⊤)) {r : ℕ} (cidx : Fin r ↪ ℕ) (d : ℕ)
    (𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤)) : Prop :=
  ∃ (N : Scheme.{u}) (ν : N ⟶ (R.tower W).Y j), IsFinite ν ∧ _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalScheme N ∧
    (∃ U : ((R.tower W).Y j).Opens, Dense (U : Set ((R.tower W).Y j)) ∧ IsIso (ν ∣_ U) ∧
      Dense ((ν ⁻¹ᵁ U : N.Opens) : Set N)) ∧
    _root_.Desingularization.FunctorialResolution.Ingredients.IsNormalizedBlowup (ν ≫ (R.tower W).p j) (Scheme.IdealSheafData.ofIdealTop 𝔞) ∧
    ∀ D, (Scheme.IdealSheafData.ofIdealTop (𝔡 D)).comap (ν ≫ (R.tower W).p j) =
      ((Scheme.IdealSheafData.ofIdealTop 𝔞).comap (ν ≫ (R.tower W).p j)) ^ d *
        _root_.Desingularization.FunctorialResolution.SncCharts.reducedClosureIdeal (ν ⁻¹' (R.tower W).B j (cidx D))

def _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodBase (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) (w : W.variety.X) (𝔞 𝔟 : Ideal Γ(W.variety.X, ⊤))
    {r : ℕ} (cidx : Fin r ↪ ℕ) (d : ℕ) (𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤)) : Prop :=
  R.IsGenericUnresolvedPoint W w ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal ∧ _root_.Desingularization.FunctorialResolution.GoodSetups.IsPushedFromNormalization R W 𝔞 cidx d 𝔡 ∧
  (∀ m ∉ Set.range cidx, (R.tower W).B j m = ∅) ∧
  _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodPolynomialBase 𝔞 𝔟 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) (W.ideal.ideal ⟨⊤, isAffineOpen_top W.variety.X⟩) 𝔡 d ∧
  ∀ Y : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s, IsAffine Y.variety.X → ∀ b₁ b₂ : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom Y W,
    𝔞.map b₁.morphism.appTop.hom = 𝔞.map b₂.morphism.appTop.hom ∧ 𝔟.map b₁.morphism.appTop.hom = 𝔟.map b₂.morphism.appTop.hom ∧
    ∀ D, (𝔡 D).map b₁.morphism.appTop.hom = (𝔡 D).map b₂.morphism.appTop.hom

structure _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j) (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (w : W.variety.X) where
  isAffine : IsAffine W.variety.X
  isDomain : IsDomain Γ(W.variety.X, ⊤)
  baseIdeal : Ideal Γ(W.variety.X, ⊤)
  chartIdeal : Ideal Γ(W.variety.X, ⊤)
  rank : ℕ
  componentIndex : Fin rank ↪ ℕ
  degree : ℕ
  componentIdeal : Fin rank → Ideal Γ(W.variety.X, ⊤)
  isGoodBase : _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodBase R W isAffine w baseIdeal chartIdeal componentIndex degree componentIdeal
  reesData : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData Γ(W.variety.X, ⊤) (_root_.Desingularization.FunctorialResolution.NormalizedReesAlgebra.MonomialFractionField Γ(W.variety.X, ⊤) rank)
  isPolynomialReesData : _root_.Desingularization.FunctorialResolution.GoodSetups.IsPolynomialReesData reesData baseIdeal chartIdeal (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) componentIdeal degree
  relativeDimension : ℕ
  hasRelativeDimension : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HasRelativeDimension k reesData relativeDimension
  hasSetupPackage : _root_.Desingularization.FunctorialResolution.GoodSetups.HasSetupPackage k reesData (fun a y => y ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.weightSubmodule Γ(W.variety.X, ⊤) rank a)

def _root_.Desingularization.FunctorialResolution.GoodSetups.GoodOffCenterOfPushed : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s), IsAffine W.variety.X → ∀ (𝔞 : Ideal Γ(W.variety.X, ⊤)) {r : ℕ} (cidx : Fin r ↪ ℕ) (d : ℕ)
    (𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤)), _root_.Desingularization.FunctorialResolution.GoodSetups.IsPushedFromNormalization R W 𝔞 cidx d 𝔡 → _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodOffCenterOnBlowupCharts 𝔞 𝔞 (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W) 𝔡 d

def _root_.Desingularization.FunctorialResolution.GoodSetups.GoodBaseExistsNearGeneralPoint : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X), R.IsGenericUnresolvedPoint V ξ →
    ∃ (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) (_ : IsDomain Γ(W.variety.X, ⊤)) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) (_ : a.morphism w = ξ)
      (𝔞 𝔟 : Ideal Γ(W.variety.X, ⊤)) (r : ℕ) (cidx : Fin r ↪ ℕ) (d : ℕ) (𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤)),
      _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodBase R W hW w 𝔞 𝔟 cidx d 𝔡

def _root_.Desingularization.FunctorialResolution.GoodSetups.PushedFromNormalizationPullback : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W W' : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s), IsAffine W.variety.X → IsAffine W'.variety.X → ∀ (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W' W) (𝔞 : Ideal Γ(W.variety.X, ⊤)) {r : ℕ}
    (cidx : Fin r ↪ ℕ) (d : ℕ) (𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤)), _root_.Desingularization.FunctorialResolution.GoodSetups.IsPushedFromNormalization R W 𝔞 cidx d 𝔡 →
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsPushedFromNormalization R W' (𝔞.map b.morphism.appTop.hom) cidx d (fun D => (𝔡 D).map b.morphism.appTop.hom)

def _root_.Desingularization.FunctorialResolution.GoodSetups.GoodBasePullsBack : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W W' : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) (hW' : IsAffine W'.variety.X) (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W' W) (w : W.variety.X) (w' : W'.variety.X)
    (𝔞 𝔟 : Ideal Γ(W.variety.X, ⊤)) {r : ℕ} (cidx : Fin r ↪ ℕ) (d : ℕ) (𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤)),
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodBase R W hW w 𝔞 𝔟 cidx d 𝔡 → R.IsGenericUnresolvedPoint W' w' → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W' = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W' hW' w').asIdeal →
    _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodBase R W' hW' w' (𝔞.map b.morphism.appTop.hom) (𝔟.map b.morphism.appTop.hom) cidx d (fun D => (𝔡 D).map b.morphism.appTop.hom)

def _root_.Desingularization.FunctorialResolution.GoodSetups.SmoothBaseChangeRealizedGeometrically : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) (w : W.variety.X), R.IsGenericUnresolvedPoint W w → _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W hW w).asIdeal →
    ∀ (B : Type u) [CommRing B] [Algebra k B] [Algebra.FiniteType k B] [IsReduced B] (f : Γ(W.variety.X, ⊤) →ₐ[k] B),
      (f : Γ(W.variety.X, ⊤) →+* B).Smooth → ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map f).IsPrime → ((_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map f).comap f = _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W →
      ∃ (W' : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW' : IsAffine W'.variety.X) (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W' W) (w' : W'.variety.X) (e : B ≃ₐ[k] Γ(W'.variety.X, ⊤)),
        b.morphism w' = w ∧ (∀ x, b.morphism.appTop.hom x = e (f x)) ∧ R.IsGenericUnresolvedPoint W' w' ∧
        _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W' = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.primeAtPoint W' hW' w').asIdeal ∧ _root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W' = (_root_.Desingularization.FunctorialResolution.GradedLaurentCharts.singularLocusIdeal R W).map b.morphism.appTop.hom

def _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetupExistsOverGoodBase : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (hW : IsAffine W.variety.X) [IsDomain Γ(W.variety.X, ⊤)] (w : W.variety.X) (𝔞 𝔟 : Ideal Γ(W.variety.X, ⊤)) {r : ℕ}
    (cidx : Fin r ↪ ℕ) (d : ℕ) (𝔡 : Fin r → Ideal Γ(W.variety.X, ⊤)), _root_.Desingularization.FunctorialResolution.GoodSetups.IsGoodBase R W hW w 𝔞 𝔟 cidx d 𝔡 →
    ∃ (W' : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (b : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W' W) (w' : W'.variety.X) (_ : b.morphism w' = w), Nonempty (_root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W' w')

def _root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetupExistsNearGeneralPoint : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (s j : ℕ) (R : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.TowerRule k s j)
    (V : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (ξ : V.variety.X), R.IsGenericUnresolvedPoint V ξ →
    ∃ (W : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInput k s) (a : _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.PrincipalizationInputHom W V) (w : W.variety.X) (_ : a.morphism w = ξ), Nonempty (_root_.Desingularization.FunctorialResolution.GoodSetups.GoodSetup R W w)

end

end

end Desingularization.FunctorialResolution.GoodSetups.Definitions
