import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.AdaptedJetConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimension
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.ProofSteps

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.JetTubes

def ReesChartsExist : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A : Type u) [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    [IsReduced A] (𝔞 IS : Ideal A) (ea eb : ℕ), 1 ≤ ea → 1 ≤ eb →
    ∃ Q : BigradedData A (FractionRing A), IsReesData Q (𝔞 ^ ea * IS ^ eb) IS ∧ Q.bigradedAlgebra.FG ∧
      (∀ (Λ : Type u) [CommRing Λ] (P : Q.FibrePoint Λ) (t : Λ), P.HasParameter t → ∀ a ∈ Q.baseIdeal, t ∣ P.eval (algebraMap A Q.bigradedAlgebra a)) ∧
      (∀ (n n' : ℕ) (m₁ m₂ : FractionRing A) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
        Ideal.map (algebraMap A (Q.Chart h₁ h₂)) Q.baseIdeal = Ideal.span {Q.chartParameter h₁ h₂}) ∧
      (NormalizedBlowupSmoothAway k (K := FractionRing A) 𝔞 IS →
        ∀ (n n' : ℕ) (m₁ m₂ : FractionRing A) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
          letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
          letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
          Algebra.Smooth k[X] (Localization.Away (Q.chartParameter h₁ h₂)))

def EtaleJetNeighborhoodsExist : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (A : Type u) [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A] [IsReduced A] (𝔠 IS : Ideal A) (Q : BigradedData A (FractionRing A)),
    IsReesData Q 𝔠 IS → Q.bigradedAlgebra.FG → IS.IsPrime → Algebra.Smooth k (A ⧸ IS) →
    ∀ (d : ℕ) (t : Fin d → A),
      (MvPolynomial.aeval (fun i => Ideal.Quotient.mk IS (t i)) : MvPolynomial (Fin d) k →ₐ[k] A ⧸ IS).toRingHom.Etale →
    ∀ (s : Finset ℕ) (ed : ℕ → FractionRing A), (∀ D ∈ s, ed D ∈ Q.piece 0 ∧ IsIdempotentElem (ed D)) →
      (∀ D ∈ s, ∀ D' ∈ s, D ≠ D' → ed D * ed D' = 0) → ∑ D ∈ s, ed D = 1 →
    ∃ (A' : Type u) (_ : CommRing A') (_ : Algebra A A') (_ : Algebra k A') (_ : IsScalarTower k A A'),
      Algebra.Etale A A' ∧ (IS.map (algebraMap A A')).IsPrime ∧
      (IS.map (algebraMap A A')).comap (algebraMap A A') = IS ∧ Algebra.FiniteType k A' ∧ IsReduced A' ∧
      ∃ r : A ⧸ IS →ₐ[k] A', (∀ x : A, r (Ideal.Quotient.mk IS x) - algebraMap A A' x ∈ IS.map (algebraMap A A')) ∧
      ∀ (e m : ℕ), 1 ≤ m → m ≤ p ^ e →
      ∀ Q' : BigradedData A' (FractionRing A'), IsReesData Q' (𝔠.map (algebraMap A A')) (IS.map (algebraMap A A')) →
      ∀ n₁ : ℕ, Q'.IsPresentedInDegree n₁ →
      ∃ g' : A', g' ∉ IS.map (algebraMap A A') ∧
      ∀ (B : Type u) [CommRing B] [Algebra A' B] [Algebra k B] [IsScalarTower k A' B] [IsLocalization.Away g' B]
        (QB : BigradedData B (FractionRing B)),
        let ab : A →+* B := (algebraMap A' B).comp (algebraMap A A')
        IsReesData QB (𝔠.map ab) (IS.map ab) →
        ∃ (_ : IsDomain (powerSubalgebra k QB.baseIdeal (p ^ e))) (J : JetPresentation (powerSubalgebra k QB.baseIdeal (p ^ e)))
          (κ' : powerSubalgebra k QB.baseIdeal (p ^ e) →ₐ[k] B ⧸ QB.baseIdeal ^ m) (w : Fin J.rank → FractionRing B) (piece : Fin J.rank → ℕ)
          (σV : powerSubalgebra k QB.baseIdeal (p ^ e) →ₐ[k] B) (τ : Fin d → powerSubalgebra k QB.baseIdeal (p ^ e)) (φK : FractionRing A →+* FractionRing B),
          φK.comp (algebraMap A (FractionRing A)) = (algebraMap B (FractionRing B)).comp ab ∧
          QB.IsJetBasis (p ^ e) m κ' J w ∧ QB.IsPresentedInDegree J.degreeBound ∧ J.degreeBound = n₁ ∧ QB.bigradedAlgebra.FG ∧ QB.baseIdeal.IsRadical ∧
          (∀ x : B, κ' ⟨_, pow_mem_frobeniusPowerSubalgebra k QB.baseIdeal (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e))) ∧
          (∀ c, Ideal.Quotient.mk (QB.baseIdeal ^ m) (σV c) = κ' c) ∧
          @Algebra.Etale (MvPolynomial (Fin d) k) (powerSubalgebra k QB.baseIdeal (p ^ e)) _ _ (MvPolynomial.aeval τ).toRingHom.toAlgebra ∧
          (MvPolynomial.aeval (fun i => Ideal.Quotient.mk QB.baseIdeal (ab (t i))) :
            MvPolynomial (Fin d) k →ₐ[k] B ⧸ QB.baseIdeal).toRingHom.Etale ∧
          (∀ i, τ i = ⟨_, pow_mem_frobeniusPowerSubalgebra k QB.baseIdeal (p ^ e) (ab (t i))⟩) ∧
          (∀ i, piece i ∈ s) ∧ ∀ i, w i * φK (ed (piece i)) = w i

def _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.map {R R' : Type u} [CommRing R] [CommRing R'] (J : JetPresentation R) (f : R →+* R') :
    JetPresentation R' where
  rank := J.rank
  degree := J.degree
  degreeBound := J.degreeBound
  degree_le := J.degree_le
  mulCoeff i j l := f (J.mulCoeff i j l)
  mulCoeff_degree i j l h := J.mulCoeff_degree i j l (fun h0 => h (by rw [h0, map_zero]))
  unitCoeff l := f (J.unitCoeff l)
  unitCoeff_degree l h := J.unitCoeff_degree l (fun h0 => h (by rw [h0, map_zero]))
  levelMap i l := f (J.levelMap i l)
  levelMap_degree i l h := J.levelMap_degree i l (fun h0 => h (by rw [h0, map_zero]))
  levelMap_mulCoeff i j hi hr s := by
    have := congrArg f (J.levelMap_mulCoeff i j hi hr s)
    simpa [map_sum, map_mul] using this

def JetDataLocalizes : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p] (B : Type u) [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B] [IsReduced B] (𝔠 : Ideal B) (QB : BigradedData B (FractionRing B)),
    IsReesData QB 𝔠 QB.baseIdeal → QB.baseIdeal.IsPrime → ∀ (e m : ℕ), 1 ≤ m → m ≤ p ^ e →
    ∀ (J : JetPresentation (powerSubalgebra k QB.baseIdeal (p ^ e))) (κ' : powerSubalgebra k QB.baseIdeal (p ^ e) →ₐ[k] B ⧸ QB.baseIdeal ^ m) (w : Fin J.rank → FractionRing B)
      (σV : powerSubalgebra k QB.baseIdeal (p ^ e) →ₐ[k] B),
    QB.IsJetBasis (p ^ e) m κ' J w → QB.IsPresentedInDegree J.degreeBound →
    (∀ x : B, κ' ⟨_, pow_mem_frobeniusPowerSubalgebra k QB.baseIdeal (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e))) →
    (∀ c, Ideal.Quotient.mk (QB.baseIdeal ^ m) (σV c) = κ' c) →
    ∀ (d : ℕ) (τ : Fin d → powerSubalgebra k QB.baseIdeal (p ^ e)) (t : Fin d → B),
    @Algebra.Etale (MvPolynomial (Fin d) k) (powerSubalgebra k QB.baseIdeal (p ^ e)) _ _ (MvPolynomial.aeval τ).toRingHom.toAlgebra →
    (MvPolynomial.aeval (fun i => Ideal.Quotient.mk QB.baseIdeal (t i)) : MvPolynomial (Fin d) k →ₐ[k] B ⧸ QB.baseIdeal).toRingHom.Etale →
    (∀ i, τ i = ⟨_, pow_mem_frobeniusPowerSubalgebra k QB.baseIdeal (p ^ e) (t i)⟩) →
    ∀ (f : powerSubalgebra k QB.baseIdeal (p ^ e)), σV f ∉ QB.baseIdeal → ∀ (B' : Type u) [CommRing B'] [Algebra B B'] [Algebra k B']
      [IsScalarTower k B B'] [IsLocalization.Away (σV f) B'] (QB' : BigradedData B' (FractionRing B')),
      IsReesData QB' (𝔠.map (algebraMap B B')) (QB.baseIdeal.map (algebraMap B B')) →
    ∃ (ι : powerSubalgebra k QB.baseIdeal (p ^ e) →ₐ[k] powerSubalgebra k QB'.baseIdeal (p ^ e))
      (κ'' : powerSubalgebra k QB'.baseIdeal (p ^ e) →ₐ[k] B' ⧸ QB'.baseIdeal ^ m)
      (σV' : powerSubalgebra k QB'.baseIdeal (p ^ e) →ₐ[k] B') (φK : FractionRing B →+* FractionRing B'),
      (∀ x : B, (ι ⟨_, pow_mem_frobeniusPowerSubalgebra k QB.baseIdeal (p ^ e) x⟩ : B' ⧸ QB'.baseIdeal) =
        Ideal.Quotient.mk _ (algebraMap B B' x ^ (p ^ e))) ∧
      φK.comp (algebraMap B (FractionRing B)) = (algebraMap B' (FractionRing B')).comp (algebraMap B B') ∧
      QB'.IsJetBasis (p ^ e) m κ'' (J.map ι.toRingHom) (fun i => φK (w i)) ∧ QB'.IsPresentedInDegree J.degreeBound ∧
      (∀ x : B', κ'' ⟨_, pow_mem_frobeniusPowerSubalgebra k QB'.baseIdeal (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e))) ∧
      (∀ c, σV' (ι c) = algebraMap B B' (σV c)) ∧
      (∀ c, Ideal.Quotient.mk (QB'.baseIdeal ^ m) (σV' c) = κ'' c) ∧
      @Algebra.Etale (MvPolynomial (Fin d) k) (powerSubalgebra k QB'.baseIdeal (p ^ e)) _ _
        (MvPolynomial.aeval (fun i => ι (τ i))).toRingHom.toAlgebra ∧
      (MvPolynomial.aeval (fun i => Ideal.Quotient.mk QB'.baseIdeal (algebraMap B B' (t i))) :
        MvPolynomial (Fin d) k →ₐ[k] B' ⧸ QB'.baseIdeal).toRingHom.Etale ∧
      (∀ i, ι (τ i) = ⟨_, pow_mem_frobeniusPowerSubalgebra k QB'.baseIdeal (p ^ e) (algebraMap B B' (t i))⟩)

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)]

abbrev _root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.blowupChart (S : JetSetup k A K Q q m) (i j : Fin S.jetData.rank) {a' b' : ℕ} (hi : S.jetData.degree i = (a' + 1, 0))
    (hj : S.jetData.degree j = (0, b' + 1)) : Type u :=
  Q.Chart (hi ▸ S.isJetOf.1 i : S.jetElements i ∈ Q.piece (a' + 1, 0)) (hj ▸ S.isJetOf.1 j : S.jetElements j ∈ Q.piece (0, b' + 1))

end

def UniformFittingBounds : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K] (Q : BigradedData A K), Q.bigradedAlgebra.FG →
    (∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
      letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
      Algebra.Smooth k[X] (Localization.Away (Q.chartParameter h₁ h₂))) →
    ∃ h h₃ : ℕ, ∀ (n n' : ℕ) (m₁ m₂ : K) (h₁ : m₁ ∈ Q.piece (n + 1, 0)) (h₂ : m₂ ∈ Q.piece (0, n' + 1)),
      letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
      (∀ D : ℕ, (letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
          ∀ P : PrimeSpectrum (Localization.Away (Q.chartParameter h₁ h₂)),
          Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away (Q.chartParameter h₁ h₂))
            P.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away (Q.chartParameter h₁ h₂)))) = D) →
        (letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
         Q.chartParameter h₁ h₂ ^ h ∈ fittingIdeal (Q.Chart h₁ h₂) (KaehlerDifferential k[X] (Q.Chart h₁ h₂)) D)) ∧
      ∀ F : GenericallySmoothFamily k (Q.Chart h₁ h₂), F.parameter = Q.chartParameter h₁ h₂ → AnnihilatesH1Cotangent F h₃

def BlowupChartsSmooth : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A] (Q : BigradedData A (FractionRing A)) (q m : ℕ)
    [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A (FractionRing A) Q q m) (𝔞 : Ideal A) (a b : ℕ),
    1 ≤ a → 1 ≤ b → IsReesData Q (𝔞 ^ a * Q.baseIdeal ^ b) Q.baseIdeal →
    ∀ (Dij : Fin S.jetData.rank → Fin S.jetData.rank → ℕ),
    (∀ (i j : Fin S.jetData.rank) (a' b' : ℕ) (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1)),
      letI : Algebra k (S.blowupChart i j hi hj) :=
        ((algebraMap A (S.blowupChart i j hi hj)).comp (algebraMap k A)).toAlgebra
      letI := polynomialAlgebraOf (k := k) (Q.chartParameter (hi ▸ S.isJetOf.1 i : S.jetElements i ∈ Q.piece (a' + 1, 0))
        (hj ▸ S.isJetOf.1 j : S.jetElements j ∈ Q.piece (0, b' + 1)))
      Algebra.Smooth k[X] (Localization.Away (Q.chartParameter (hi ▸ S.isJetOf.1 i : S.jetElements i ∈ Q.piece (a' + 1, 0))
        (hj ▸ S.isJetOf.1 j : S.jetElements j ∈ Q.piece (0, b' + 1)))) ∧
      (∀ P : PrimeSpectrum (Localization.Away (Q.chartParameter (hi ▸ S.isJetOf.1 i : S.jetElements i ∈ Q.piece (a' + 1, 0))
          (hj ▸ S.isJetOf.1 j : S.jetElements j ∈ Q.piece (0, b' + 1)))),
        Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away (Q.chartParameter
          (hi ▸ S.isJetOf.1 i : S.jetElements i ∈ Q.piece (a' + 1, 0)) (hj ▸ S.isJetOf.1 j : S.jetElements j ∈ Q.piece (0, b' + 1))))
          P.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away (Q.chartParameter
            (hi ▸ S.isJetOf.1 i : S.jetElements i ∈ Q.piece (a' + 1, 0)) (hj ▸ S.isJetOf.1 j : S.jetElements j ∈ Q.piece (0, b' + 1)))))) = Dij i j) ∧
      Dij i j ≤ S.jetData.rank + S.dim ∧
      (letI := polynomialAlgebraOf (k := k) (Q.chartParameter (hi ▸ S.isJetOf.1 i : S.jetElements i ∈ Q.piece (a' + 1, 0))
        (hj ▸ S.isJetOf.1 j : S.jetElements j ∈ Q.piece (0, b' + 1)))
       Q.chartParameter (hi ▸ S.isJetOf.1 i : S.jetElements i ∈ Q.piece (a' + 1, 0)) (hj ▸ S.isJetOf.1 j : S.jetElements j ∈ Q.piece (0, b' + 1)) ^ S.fittingExponent ∈
        fittingIdeal (S.blowupChart i j hi hj) (KaehlerDifferential k[X] (S.blowupChart i j hi hj)) (Dij i j)) ∧
      ∀ F : GenericallySmoothFamily k (S.blowupChart i j hi hj),
        F.parameter = Q.chartParameter (hi ▸ S.isJetOf.1 i : S.jetElements i ∈ Q.piece (a' + 1, 0)) (hj ▸ S.isJetOf.1 j : S.jetElements j ∈ Q.piece (0, b' + 1)) →
        AnnihilatesH1Cotangent F S.h₃) →
    Nonempty S.TubeCover

end Desingularization.FunctorialResolution.ProofSteps
