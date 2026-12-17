import Desingularization.FunctorialResolution.SetupOverBase.RingStage
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.SetupOverBase

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution.GroupoidQuotient Polynomial

def ReesTubeSetupFromJetData : Prop :=
  ∀ (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (A' : Type u) [CommRing A'] [Algebra k A'] [Algebra.FiniteType k A'] [IsReduced A'] (𝔞' IS' : Ideal A')
    (Q' : BigradedData A' (FractionRing A')), IsReesData Q' (𝔞' ^ 1 * IS' ^ 1) IS' → Q'.bigradedAlgebra.FG →
    ∀ h h₃ : ℕ, ChartConstantBounds k Q' h h₃ →
    ∀ (s : Finset ℕ) (ed : ℕ → FractionRing A'), (∀ D ∈ s, ed D ∈ Q'.piece 0 ∧ IsIdempotentElem (ed D)) →
      (∀ D ∈ s, ∀ D' ∈ s, D ≠ D' → ed D * ed D' = 0) → ∑ D ∈ s, ed D = 1 →
      (∀ D ∈ s, ∀ Qe : BigradedData A' (Localization.Away (ed D)), IsRestriction Q' (ed D) Qe → HasRelativeDimension k Qe D) →
    ∀ (B : Type u) [CommRing B] [Algebra A' B] [Algebra k B] [IsScalarTower k A' B] [Algebra.FiniteType k B]
      [IsReduced B] (g' : A') [IsLocalization.Away g' B] (QB : BigradedData B (FractionRing B)),
      IsReesData QB ((𝔞'.map (algebraMap A' B)) ^ 1 * (IS'.map (algebraMap A' B)) ^ 1) (IS'.map (algebraMap A' B)) →
      QB.baseIdeal.IsPrime → Algebra.Smooth k (B ⧸ QB.baseIdeal) →
      (∃ x ∈ 𝔞'.map (algebraMap A' B), x ∈ nonZeroDivisors B) → (∃ x ∈ QB.baseIdeal, x ∈ nonZeroDivisors B) →
    ∀ (φB : FractionRing A' →+* FractionRing B),
      φB.comp (algebraMap A' (FractionRing A')) = (algebraMap B (FractionRing B)).comp (algebraMap A' B) →
    ∀ (M e m : ℕ), 3 * h + h₃ + 2 ≤ M → m = 2 * M → m ≤ p ^ e →
    ∀ (_ : IsDomain (powerSubalgebra k QB.baseIdeal (p ^ e))) (J : JetPresentation (powerSubalgebra k QB.baseIdeal (p ^ e)))
      (κ' : powerSubalgebra k QB.baseIdeal (p ^ e) →ₐ[k] B ⧸ QB.baseIdeal ^ m) (w : Fin J.rank → FractionRing B) (piece : Fin J.rank → ℕ)
      (σV : powerSubalgebra k QB.baseIdeal (p ^ e) →ₐ[k] B) (d : ℕ) (τ : Fin d → powerSubalgebra k QB.baseIdeal (p ^ e)) (t : Fin d → B),
      QB.IsJetBasis (p ^ e) m κ' J w → QB.IsPresentedInDegree J.degreeBound → 1 ≤ J.degreeBound → QB.bigradedAlgebra.FG →
      (∀ x : B, κ' ⟨_, pow_mem_frobeniusPowerSubalgebra k QB.baseIdeal (p ^ e) x⟩ = Ideal.Quotient.mk _ (x ^ (p ^ e))) →
      (∀ c, Ideal.Quotient.mk (QB.baseIdeal ^ m) (σV c) = κ' c) →
      @Algebra.Etale (MvPolynomial (Fin d) k) (powerSubalgebra k QB.baseIdeal (p ^ e)) _ _ (MvPolynomial.aeval τ).toRingHom.toAlgebra →
      (MvPolynomial.aeval (fun i => Ideal.Quotient.mk QB.baseIdeal (t i)) :
        MvPolynomial (Fin d) k →ₐ[k] B ⧸ QB.baseIdeal).toRingHom.Etale →
      (∀ i, τ i = ⟨_, pow_mem_frobeniusPowerSubalgebra k QB.baseIdeal (p ^ e) (t i)⟩) →
      (∀ i, piece i ∈ s) → (∀ i, w i * φB (ed (piece i)) = w i) →
    ∀ f : powerSubalgebra k QB.baseIdeal (p ^ e), σV f ∉ QB.baseIdeal →
      (∀ (R' : Type u) [CommRing R'] [IsDomain R'] [Algebra k R'] (φ : powerSubalgebra k QB.baseIdeal (p ^ e) →ₐ[k] R'),
        @IsLocalization.Away _ _ f R' _ (φ : powerSubalgebra k QB.baseIdeal (p ^ e) →+* R').toAlgebra →
        ∃ (L N : ℕ) (n₀ : ℤ) (ρ : Matrix (Fin L) (Fin L) (MvPolynomial (GeneralLinearVariables J.rank) k))
          (IB aB : Ideal (MvPolynomial (Fin L) k)) (κ : Fin L → MvPolynomial (Fin J.rank × Fin J.rank) R')
          (c1 : MvPolynomial (Fin L) k →ₐ[k] MatrixCoordinateLocalization R' J.rank 1),
          Desingularization.FunctorialResolution.JetGroupoidData k R' (J.map (φ : powerSubalgebra k QB.baseIdeal (p ^ e) →+* R'))
            ((J.map (φ : powerSubalgebra k QB.baseIdeal (p ^ e) →+* R')).basisChangeIdeal k) 1 1 L N n₀ ρ IB aB κ c1) →
    ∀ (B' : Type u) [CommRing B'] [Algebra B B'] [Algebra k B'] [IsScalarTower k B B']
      [IsLocalization.Away (σV f) B'] [Algebra.FiniteType k B'] [IsReduced B'],
      HasReesTubeSetup k B' (algebraMap B B') (𝔞'.map (algebraMap A' B)) (IS'.map (algebraMap A' B))

end Desingularization.FunctorialResolution.SetupOverBase
