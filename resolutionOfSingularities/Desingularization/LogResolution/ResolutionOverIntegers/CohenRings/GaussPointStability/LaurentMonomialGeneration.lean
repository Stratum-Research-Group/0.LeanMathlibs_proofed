import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.AwayToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.AmbientToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ToricChartBoundary
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ToricChartLocalization
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (toricChart FrameOverBase boundaryTube)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.AwayToricChart (laurentMonomial)
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

noncomputable def coordinateMonomial {p : ℕ} {π : IdealSheaf k K} {U : PointSpace k K} (c : ZariskiChart p π U) (a : Fin c.n → ℤ) : K' :=
  ∏ i, (algebraMap K K' ((c.xA i : c.A) : K)) ^ a i
end

variable (k : Type u) [CommRing k]

def HomogeneousEqSumLaurentMonomials : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) (F₀ : EquivariantBoundaryVariety k K 0) (l : ℕ) (X' : FrameOverBase F₀ l K'),
  F₀.p = p → (∀ R ∈ F₀.X, IsStrictNormalCrossingsPrincipal F₀.π R) →
  ∀ (c : ZariskiChart p F₀.π F₀.X) (E : Finset K'), (∀ χ ∈ E, IsLaurentMonomial c X'.v χ) →
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (toricChart c.A (E : Set K')) →
    ∀ (f : K') (d : Fin l → ℤ), f ∈ toricChart c.A (E : Set K') → f ∈ X'.F.G.pc d →
      ∃ (r : ℕ) (a : Fin r → c.A) (e : Fin r → Fin c.n → ℤ), (∀ m i, i ∉ c.C.xs → e m i = 0) ∧
        (∀ m, coordinateMonomial (K' := K') c (e m) * laurentMonomial X'.v d ∈ toricChart c.A (E : Set K')) ∧
        f = ∑ m, chartElement c (a m) * coordinateMonomial (K' := K') c (e m) * laurentMonomial X'.v d

def LaurentPolynomialValueConstOnBall : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
  [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O]
  [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) (mt : ℕ) (t : Fin mt → k), UntiltFieldIsValued V →
  ∀ (π : IdealSheaf k K) (U : PointSpace k K) (c : ZariskiChart p π U) (P Q : UntiltPoint V k K' t) (j j' : c.S →+* WittVector p O)
    (τ τ' : Fin c.n → O), IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ →
    IsChartLift c (IsScalarTower.toAlgHom k K K') Q j' τ' → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsNear V c.C j j' → (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance V c.C j j' : ℝ) < 1 →
    (∀ i ∈ c.C.xs, IsUnitIn P.R (algebraMap K K' ((c.xA i : c.A) : K))) →
    (∀ i ∈ c.C.xs, IsUnitIn Q.R (algebraMap K K' ((c.xA i : c.A) : K))) →
    ∀ (r : ℕ) (a : Fin r → c.A) (e : Fin r → Fin c.n → ℤ) (lam : ℝ), (∀ m i, i ∉ c.C.xs → e m i = 0) → 0 < lam →
      (∀ m, P.seminorm (coordinateMonomial (K' := K') c (e m)) ≤ lam) → P.seminorm (∑ m, chartElement c (a m) * coordinateMonomial (K' := K') c (e m)) = lam →
      Q.seminorm (∑ m, chartElement c (a m) * coordinateMonomial (K' := K') c (e m)) = lam

def AdmissibleIdealMonomialGeneratorsAway [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K]
  [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ)
  [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), (∀ R ∈ F₀.X, IsStrictNormalCrossingsPrincipal F₀.π R) →
  ∀ (c : ZariskiChart p F₀.π F₀.X) (E : Finset K') (f : K'), (∀ χ ∈ E, IsLaurentMonomial c X'.v χ) →
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (toricChart c.A (E : Set K')) → f ∈ toricChart c.A (E : Set K') → IsHomogeneous X'.F.G f → f ≠ 0 →
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (away (toricChart c.A (E : Set K')) f) → X'.F.G.IsHomogeneous (away (toricChart c.A (E : Set K')) f) →
    spec (away (toricChart c.A (E : Set K')) f) ⊆ X'.F.X → ∀ J : IdealSheaf k K', X'.F.IsAdmissibleIdeal X'.F.X J →
    ∃ (r : ℕ) (a : Fin r → c.A) (χ : Fin r → K') (K₀ M : ℕ), 0 < r ∧ (∀ i, IsLaurentMonomial c X'.v (χ i)) ∧
      (∀ i, χ i * chartBoundaryGenerator (K' := K') c ^ K₀ ∈ away (toricChart c.A (E : Set K')) f) ∧
      (∀ i, chartElement c (a i) * χ i ∈ away (toricChart c.A (E : Set K')) f) ∧
      (∀ R' ∈ spec (away (toricChart c.A (E : Set K')) f),
        J R' = spanIn R' (Set.range fun i => chartElement c (a i) * χ i)) ∧
      ∀ R' ∈ spec (away (toricChart c.A (E : Set K')) f), chartBoundaryGenerator (K' := K') c ^ M ∈ J R'

def MemAwayOfValuationLeOne [IsLocalRing k] : Prop := ∀ (K K' : Type u) [Field K] [Algebra k K]
  [FaithfulSMul k K] [Field K'] [Algebra k K'] [FaithfulSMul k K'] [Algebra K K'] [IsScalarTower k K K'] (p : ℕ)
  [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] (red : k →+* κ) (e mt : ℕ) (s : Fin e → k) (t : Fin mt → k) (φ : k →+* k), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase k p κ red s t φ →
  ∀ (F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety k K 0 p t) (l : ℕ) (X' : FrameOverBase F₀.toEquivariantBoundaryVariety l K'), (∀ R ∈ F₀.X, IsStrictNormalCrossingsPrincipal F₀.π R) →
  ∀ (c : ZariskiChart p F₀.π F₀.X) (E : Finset K') (f : K'), (∀ χ ∈ E, IsLaurentMonomial c X'.v χ) →
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (toricChart c.A (E : Set K')) → f ∈ toricChart c.A (E : Set K') → f ≠ 0 →
    spec (away (toricChart c.A (E : Set K')) f) ⊆ X'.F.X →
    ∀ (g : K') (K₀ : ℕ), g * chartBoundaryGenerator (K' := K') c ^ K₀ ∈ away (toricChart c.A (E : Set K')) f →
      (∀ w ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.boundaryTube X'.F (spec (away (toricChart c.A (E : Set K')) f)), w.v g ≤ 1) →
      g ∈ away (toricChart c.A (E : Set K')) f

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.StableNormOnToricChart
