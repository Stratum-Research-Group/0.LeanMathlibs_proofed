import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ClosedSubvarietyEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryParametersVariety
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.NormalizedBlowupCharts.BlowupChartPropositions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {Λ : Type u} [CommRing Λ] {KY : Type u} [Field KY] [Algebra Λ KY]

def chartIdealGenerators (p : ℕ) {m : ℕ} (t : Fin m → Λ) (T : KY) : Set KY :=
  {(p : KY), T} ∪ Set.range fun i => algebraMap Λ KY (t i)

def parameterRatioIdeal (p : ℕ) {m : ℕ} (t : Fin m → Λ) {N : ℕ} (y : Fin (N + 1) → KY) (b : Fin (N + 1)) : IdealSheaf Λ KY :=
  fun R => spanIn R (({(p : KY)} ∪ Set.range fun i => algebraMap Λ KY (t i)) ∪
    {x | ∃ a, projectiveChart (k := Λ) y a ≤ R ∧ x = y b / y a})

def blowupChart (A : Subalgebra Λ KY) (G : Set KY) (x : KY) : Subalgebra Λ KY :=
  Algebra.adjoin Λ ((A : Set KY) ∪ (fun g => g / x) '' G)
end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsBoundaryContainsParametersVariety : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (KY : Type u) [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY] (FY : EquivariantBoundaryVariety Λ KY 0) (nn : IdealSheaf Λ KY), FY.p = p →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsHyperplaneCoordinateIdeal p t FY nn → ∃ FN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BoundaryContainsParametersVariety Λ KY 0 p t, FN.X = FY.X ∧ FN.π = nn

def BlowupChartIsRegularWithParameter : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (KY : Type u) [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY] (N : ℕ) (A : Subalgebra Λ KY)
    (E : MvPolynomial (Fin N) Λ ≃ₐ[Λ] A) (j : Fin N), IsFractionField A →
    ∀ x ∈ chartIdealGenerators p t (E (MvPolynomial.X j) : KY),
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (blowupChart A (chartIdealGenerators p t (E (MvPolynomial.X j) : KY)) x) ∧
      ∀ R ∈ spec (blowupChart A (chartIdealGenerators p t (E (MvPolynomial.X j) : KY)) x), Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.IsRegularWithParameter R x

def MemNormalizedBlowupIff : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (KY : Type u) [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY] (FY : EquivariantBoundaryVariety Λ KY 0) (nn : IdealSheaf Λ KY) (N : ℕ)
    (y : Fin (N + 1) → KY) (b : Fin (N + 1)), (∀ a, y a ≠ 0) → IsOpenSubspace FY.X (projectiveClosure (k := Λ) y) →
    IsCoherentIdeal FY.X nn →
    (∀ a, ∀ R ∈ FY.X, R ∈ spec (projectiveChart (k := Λ) y a) → nn R = spanIn R (chartIdealGenerators p t (y b / y a))) →
    (∀ a, b ≠ a → IsFractionField (projectiveChart (k := Λ) y a) → ∀ x ∈ chartIdealGenerators p t (y b / y a),
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (blowupChart (projectiveChart (k := Λ) y a) (chartIdealGenerators p t (y b / y a)) x)) →
    ∀ R ∈ normalizedBlowup FY.X nn, ((1 : KY) ∈ pullback FY.X nn R ∧ R ∈ FY.X) ∨
      ∃ a, b ≠ a ∧ IsFractionField (projectiveChart (k := Λ) y a) ∧ ∃ x ∈ chartIdealGenerators p t (y b / y a),
        R ∈ spec (blowupChart (projectiveChart (k := Λ) y a) (chartIdealGenerators p t (y b / y a)) x) ∧ pullback FY.X nn R = spanIn R {x}

def NormalizedBlowupIsStrictNormalCrossings : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (KY : Type u) [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY] (FY : EquivariantBoundaryVariety Λ KY 0) (nn : IdealSheaf Λ KY),
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsHyperplaneCoordinateIdeal p t FY nn → ∀ R ∈ normalizedBlowup FY.X nn, IsStrictNormalCrossingsPrincipal (pullback FY.X nn) R

def HyperplaneCoordinateIdealOfRatioInBoundary : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K KY : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]
    (F : EquivariantBoundaryVariety Λ K 0) (FY : EquivariantBoundaryVariety Λ KY 0) (e : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ClosedSubvarietyEmbedding F FY) (N : ℕ) (x : Fin (N + 1) → K)
    (y : Fin (N + 1) → KY), FY.p = p → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundaryContainsParameters F t →
    (∀ a, y a ≠ 0) → IsOpenSubspace FY.X (projectiveClosure (k := Λ) y) → AlgebraicIndependent Λ (fun i : Fin N => y i.succ / y 0) →
    (∀ i a, ∃ h : y i / y a ∈ e.η, e.ρ ⟨y i / y a, h⟩ = x i / x a) →
    (∀ a, ∀ R ∈ F.X, projectiveChart (k := Λ) x a ≤ R → x (Fin.last N) / x a ∈ F.π R) →
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.IsHyperplaneCoordinateIdeal p t FY (parameterRatioIdeal p t y (Fin.last N))

def SeminormBlowupIdealNeZero : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ →
  ∀ (K KY : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field KY] [Algebra Λ KY] [FaithfulSMul Λ KY]
    (F : EquivariantBoundaryVariety Λ K 0) (FY : EquivariantBoundaryVariety Λ KY 0) (e : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ClosedSubvarietyEmbedding F FY) (N : ℕ) (x : Fin (N + 1) → K)
    (y : Fin (N + 1) → KY), (∀ a, y a ≠ 0) → IsOpenSubspace FY.X (projectiveClosure (k := Λ) y) →
    (∀ i a, ∃ h : y i / y a ∈ e.η, e.ρ ⟨y i / y a, h⟩ = x i / x a) →
    ∀ w ∈ F.normSphere, (∀ a, projectiveChart (k := Λ) x a ≤ w.R → IsUnitIn w.R (x (Fin.last N) / x a)) →
    ∀ wY ∈ FY.normSphere, e.PointLiesOver wY w → idealNorm FY.X (parameterRatioIdeal p t y (Fin.last N)) wY ≠ 0
end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift
