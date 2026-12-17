import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsAfterLocalization
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimension
open Polynomial

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.FormalTubes

def AdaptedJetExists : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A] [Algebra.FiniteType k A]
    [IsReduced A] [IsLocalization (nonZeroDivisors A) K] (Q : BigradedData A K) (e m n₁ : ℕ),
    Q.baseIdeal.IsPrime → Algebra.Smooth k (A ⧸ Q.baseIdeal) → (∀ ν, (Q.piece ν).FG) → m ≤ p ^ e →
    ∀ (s : Finset ℕ) (ed : ℕ → K), (∀ D ∈ s, ed D ∈ Q.piece 0 ∧ IsIdempotentElem (ed D)) →
      (∀ D ∈ s, ∀ D' ∈ s, D ≠ D' → ed D * ed D' = 0) → ∑ D ∈ s, ed D = 1 →
    ∃ g : A, g ∉ Q.baseIdeal ∧
      letI : Algebra (Localization.Away g) (Localization.Away (algebraMap A K g)) :=
        (Localization.awayMap (algebraMap A K) g).toAlgebra
      ∀ (Q' : BigradedData (Localization.Away g) (Localization.Away (algebraMap A K g))),
        Q'.baseIdeal = Q.baseIdeal.map (algebraMap A (Localization.Away g)) →
        (∀ ν, Q'.piece ν = Submodule.span (Localization.Away g)
          (algebraMap K (Localization.Away (algebraMap A K g)) '' (Q.piece ν : Set K))) →
        ∀ κ' : powerSubalgebra k Q'.baseIdeal (p ^ e) →ₐ[k] Localization.Away g ⧸ Q'.baseIdeal ^ m,
          (∀ x, κ' ⟨_, pow_mem_frobeniusPowerSubalgebra k Q'.baseIdeal (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e))) →
          ∃ (J : JetPresentation (powerSubalgebra k Q'.baseIdeal (p ^ e))) (w : Fin J.rank → Localization.Away (algebraMap A K g))
            (piece : Fin J.rank → ℕ),
            J.degreeBound = n₁ ∧ Q'.IsJetBasis (p ^ e) m κ' J w ∧ (∀ i, piece i ∈ s) ∧
            ∀ i, w i * algebraMap K (Localization.Away (algebraMap A K g)) (ed (piece i)) = w i

def EmbeddingGeneration : Prop :=
  ∀ (k : Type u) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectField k] (A K : Type u) [CommRing A]
    [CommRing K] [Algebra A K] [Algebra k A] [Algebra.FiniteType k A] [IsReduced A]
    [IsLocalization (nonZeroDivisors A) K] (Q : BigradedData A K) (𝔞 : Ideal A) (a b e m : ℕ) (d : ℕ) (t : Fin d → A),
    1 ≤ a → 1 ≤ b → IsReesData Q (𝔞 ^ a * Q.baseIdeal ^ b) Q.baseIdeal → Q.baseIdeal.IsPrime → Algebra.Smooth k (A ⧸ Q.baseIdeal) →
    (MvPolynomial.aeval (fun i => Ideal.Quotient.mk Q.baseIdeal (t i)) : MvPolynomial (Fin d) k →ₐ[k] A ⧸ Q.baseIdeal).toRingHom.Etale →
    1 ≤ m → m ≤ p ^ e →
    ∀ (κ : powerSubalgebra k Q.baseIdeal (p ^ e) →ₐ[k] A ⧸ Q.baseIdeal ^ m) (J : JetPresentation (powerSubalgebra k Q.baseIdeal (p ^ e))) (w : Fin J.rank → K)
      (hJ : Q.IsJetBasis (p ^ e) m κ J w), Q.IsPresentedInDegree J.degreeBound →
    ∀ σ : powerSubalgebra k Q.baseIdeal (p ^ e) →ₐ[k] A, (∀ c, Ideal.Quotient.mk _ (σ c) = κ c) →
    ∀ (Dij : Fin J.rank → Fin J.rank → ℕ),
    (∀ (i j : Fin J.rank) (a' b' : ℕ) (hi : J.degree i = (a' + 1, 0)) (hj : J.degree j = (0, b' + 1)),
      let h₁ : w i ∈ Q.piece (a' + 1, 0) := hi ▸ hJ.1 i
      let h₂ : w j ∈ Q.piece (0, b' + 1) := hj ▸ hJ.1 j
      letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
      letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
      Algebra.Smooth k[X] (Localization.Away (Q.chartParameter h₁ h₂)) ∧
      (∀ P : PrimeSpectrum (Localization.Away (Q.chartParameter h₁ h₂)),
        Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away (Q.chartParameter h₁ h₂))
          P.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away (Q.chartParameter h₁ h₂)))) = Dij i j) ∧
      Dij i j ≤ J.rank + d) → Q.bigradedAlgebra.FG →
    (∀ (i j : Fin J.rank) (a' b' : ℕ) (hi : J.degree i = (a' + 1, 0)) (hj : J.degree j = (0, b' + 1)),
        let h₁ : w i ∈ Q.piece (a' + 1, 0) := hi ▸ hJ.1 i
        let h₂ : w j ∈ Q.piece (0, b' + 1) := hj ▸ hJ.1 j
        let φ₀ := chartPolynomialEval Q σ.toRingHom w J.degree hJ.1 h₁ h₂
        let xf : ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank := MvPolynomial.X (some i) * MvPolynomial.X (some j)
        letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
        letI : Algebra k (Localization.Away xf) :=
          ((algebraMap (ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank) (Localization.Away xf)).comp
            ((MvPolynomial.C : powerSubalgebra k Q.baseIdeal (p ^ e) →+* ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank).comp
              (algebraMap k (powerSubalgebra k Q.baseIdeal (p ^ e))))).toAlgebra
        ∃ (F : GenericallySmoothFamily k (Q.Chart h₁ h₂)) (E : EtaleCoordinateChart F (Localization.Away xf)),
          F.parameter = Q.chartParameter h₁ h₂ ∧ F.relativeDimension = Dij i j ∧
          E.parameter = algebraMap (ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank) (Localization.Away xf) (MvPolynomial.X none) ∧
          (∀ x : ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank, E.restriction (algebraMap _ (Localization.Away xf) x) = φ₀ x) ∧
          ∃ hR : E.numCoords = J.rank + d, ∀ l : Fin (J.rank + d), E.coord (hR ▸ l) =
            algebraMap (ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank) (Localization.Away xf)
              (Fin.append (fun l' : Fin J.rank => (MvPolynomial.X (some l') : ChartPolynomialRing k Q.baseIdeal (p ^ e) J.rank))
                (fun i' : Fin d => MvPolynomial.C ⟨_, pow_mem_frobeniusPowerSubalgebra k Q.baseIdeal (p ^ e) (t i')⟩) l)) ∧
    (∀ (Λ : Type u) [Field Λ] (P : Q.FibrePoint Λ), P.HasParameter 0 →
      ∃ (i j : Fin J.rank) (a' b' : ℕ) (_ : J.degree i = (a' + 1, 0)) (_ : J.degree j = (0, b' + 1)),
        P.eval (Q.generator (hJ.1 i)) ≠ 0 ∧ P.eval (Q.generator (hJ.1 j)) ≠ 0)

def PiecewiseRelativeDimension : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (A K : Type u) [CommRing A] [CommRing K] [Algebra A K] [Algebra k A]
    [Algebra.FiniteType k A] [IsReduced A] [IsLocalization (nonZeroDivisors A) K] (Q : BigradedData A K) (D : ℕ) (e : K),
    e ∈ Q.piece 0 → IsIdempotentElem e →
    (∀ Qe : BigradedData A (Localization.Away e), IsRestriction Q e Qe → HasRelativeDimension k Qe D) →
    ∀ {n n' : ℕ} {w₁ w₂ : K} (h₁ : w₁ ∈ Q.piece (n + 1, 0)) (h₂ : w₂ ∈ Q.piece (0, n' + 1)), w₁ * e = w₁ →
      letI : Algebra k (Q.Chart h₁ h₂) := ((algebraMap A (Q.Chart h₁ h₂)).comp (algebraMap k A)).toAlgebra
      letI := polynomialAlgebraOf (k := k) (Q.chartParameter h₁ h₂)
      Algebra.Smooth k[X] (Localization.Away (Q.chartParameter h₁ h₂)) ∧
      ∀ P : PrimeSpectrum (Localization.Away (Q.chartParameter h₁ h₂)),
        Module.finrank P.asIdeal.ResidueField (TensorProduct (Localization.Away (Q.chartParameter h₁ h₂))
          P.asIdeal.ResidueField (KaehlerDifferential k[X] (Localization.Away (Q.chartParameter h₁ h₂)))) = D

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
