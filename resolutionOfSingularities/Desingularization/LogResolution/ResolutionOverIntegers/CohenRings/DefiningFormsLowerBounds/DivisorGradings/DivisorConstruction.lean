import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.GaussExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith PointOverResidue formIdeal normalizedClosure pullbackAlong)
open Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent (IsRadiusTorsorFrame RadiusTorsorHypotheses weightIdealProduct torusQuotient)
universe u

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

def imageInResidueField {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L'] (η : Subalgebra Λ L)
    (ρ : η →ₐ[Λ] L') (R : Subalgebra Λ L) : Subalgebra Λ L' := (R.comap η.val).map ρ

variable (Λ p e t) in
structure DivisorConstructionData where
  S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData Λ p e t
  c : ℕ
  fd : DefiningForms S c
  XT : BlowupTorsorTower S
  j : ℕ
  hj : j < c
  H : BundledBoundaryVariety Λ p t j
  ym : EquivariantMapToProductAffineSpace S H
  xm : TowerGenericPoint XT H
  C : Set (LocalSeminorm Λ S.K)
  levelHypotheses : IsInductionLevel fd XT j H ym xm C
  C' : Set (LocalSeminorm Λ S.K)
  sub : C' ⊆ C
  nb : S.IsNhd C'
  Hp : BundledBoundaryVariety Λ p t (j + 1)
  [instAlgebra : Algebra H.K Hp.K]
  [tow : IsScalarTower Λ H.K Hp.K]
  Tp : Hp.K
  isRadiusTorsorFrame : IsRadiusTorsorFrame H.F H.F.X H.F.π unitIdeal S.radiusExponent Tp Hp.F
  thyp : RadiusTorsorHypotheses H.F H.F.X H.F.π unitIdeal
  JJ : IdealSheaf Λ Hp.K
  q : Hp.F.IsAdmissibleIdeal Hp.F.X JJ
  snc : ∀ x ∈ normalizedBlowup Hp.F.X JJ, IsStrictNormalCrossingsPrincipal (pullback Hp.F.X Hp.F.π) x
  ord : ∀ w₀ ∈ C', ∀ w' ∈ XT.lifts j w₀, ∀ wH : LocalSeminorm Λ H.K, wH.R ∈ H.F.X → PointOverResidue xm.η xm.ρ wH w' →
    ∀ wHp : LocalSeminorm Λ Hp.K, wHp.R ∈ Hp.F.X → wHp.RestrictsTo wH → wHp.v Tp ^ S.radiusExponent = idealNorm S.F.X S.F.π w₀ →
      IsMonomialTimesVanishingParameter Hp (normalizedBlowup Hp.F.X JJ) (pullToExtension H.F.X (pullbackAlong S.FY.X ym.η ym.ρ (fd.ideal ⟨j, hj⟩))) wHp

attribute [instance] DivisorConstructionData.instAlgebra DivisorConstructionData.tow

namespace DivisorConstructionData
variable (D : DivisorConstructionData Λ p e t)
def blowupSpace : PointSpace Λ D.Hp.K := normalizedBlowup D.Hp.F.X D.JJ
def formIdeal : IdealSheaf Λ D.Hp.K := pullToExtension D.H.F.X (pullbackAlong D.S.FY.X D.ym.η D.ym.ρ (D.fd.ideal ⟨D.j, D.hj⟩))
noncomputable def torusCoordinates : Fin (D.j + 1) → D.Hp.K :=
  Fin.snoc (α := fun _ => D.Hp.K) (fun i => algebraMap D.H.K D.Hp.K (D.ym.T i)) D.Tp
end DivisorConstructionData

structure DivisorPointData (D : DivisorConstructionData Λ p e t) where
  ξ : Subalgebra Λ D.Hp.K
  ξmem : ξ ∈ D.Hp.F.X
  ξoff : (1 : D.Hp.K) ∈ D.Hp.F.π ξ
  ξover : comapBase (K := D.H.K) ξ = D.xm.η
  ξT : IsUnitIn ξ D.Tp
  ξgen : nonUnitsIn ξ = spanIn ξ ((algebraMap D.H.K D.Hp.K) '' nonUnitsIn D.xm.η)
  f : D.Hp.K
  fgen : D.formIdeal ξ = spanIn ξ {f}
  fne : f ≠ 0
  fnu : f ∈ nonUnitsIn ξ
  η : Subalgebra Λ D.Hp.K
  ηmem : η ∈ D.blowupSpace
  ξη : ξ ≤ η
  ηmax : nonUnitsIn η = spanIn η {f}
  ηloc : ∀ z ∈ η, ∃ a ∈ ξ, ∃ b ∈ ξ, b ∉ spanIn ξ {f} ∧ z = a / b
  ηhom : ∃ A : Subalgebra Λ D.Hp.K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ D.Hp.F.G.IsHomogeneous A ∧ η ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ∧
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ D.blowupSpace ∧
    ∀ a ∈ A, a ∈ nonUnitsIn η → a ∈ AddSubmonoid.closure {x | x ∈ A ∧ x ∈ nonUnitsIn η ∧ ∃ l, x ∈ D.Hp.F.G.pc l}
  K' : Type u
  [instField : Field K']
  [instAlgebra : Algebra Λ K']
  [faith : FaithfulSMul Λ K']
  ρ : η →ₐ[Λ] K'
  surj : Function.Surjective ρ
  ker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : D.Hp.K)
  Tξ : ∀ i, D.torusCoordinates i ∈ ξ
  ηY : Subalgebra Λ D.S.KY
  ηYmem : ηY ∈ D.S.FY.X
  ηYle : ηY ≤ D.ym.η
  ρY : ηY →ₐ[Λ] K'
  ρYeq : ∀ x : ηY, ∃ h : algebraMap D.H.K D.Hp.K (D.ym.ρ ⟨x, ηYle x.2⟩) ∈ η, ρY x = ρ ⟨_, h⟩
  ρYker : ∀ x : ηY, ρY x = 0 ↔ ¬ IsUnitIn ηY (x : D.S.KY)
  ρX : imageInResidueField η ρ ξ →ₐ[Λ] D.XT.KT (D.j + 1)
  ρXsurj : Function.Surjective ρX
  ρXker : ∀ x : imageInResidueField η ρ ξ, ρX x = 0 ↔ ¬ IsUnitIn (imageInResidueField η ρ ξ) (x : K')
  agreeX : ∀ x : D.S.e.η, ∃ hx : (x : D.S.KY) ∈ ηY, ∃ hy : ρY ⟨x, hx⟩ ∈ imageInResidueField η ρ ξ,
    ρX ⟨_, hy⟩ = D.XT.toLevelField (D.j + 1) (D.S.e.ρ x)
  agreeT : ∀ i, ∃ h : ρ ⟨D.torusCoordinates i, ξη (Tξ i)⟩ ∈ imageInResidueField η ρ ξ, ρX ⟨_, h⟩ = D.XT.torusCoordinates (D.j + 1) i

attribute [instance] DivisorPointData.instField DivisorPointData.instAlgebra DivisorPointData.faith

namespace DivisorPointData
variable {D : DivisorConstructionData Λ p e t} (P : DivisorPointData D)
def fiberPointImage : Subalgebra Λ P.K' := imageInResidueField P.η P.ρ P.ξ
noncomputable def torusCoordinate (i : Fin (D.j + 1)) : P.K' := P.ρ ⟨D.torusCoordinates i, P.ξη (P.Tξ i)⟩
def boundaryIdeal : IdealSheaf Λ P.K' := pullbackAlong D.blowupSpace P.η P.ρ (pullback D.Hp.F.X D.Hp.F.π)
def divisorSpace : PointSpace Λ P.K' := {R' | ∃ R ∈ D.blowupSpace, R ≤ P.η ∧ R' = imageInResidueField P.η P.ρ R ∧ IsStrictNormalCrossingsPrincipal P.boundaryIdeal R'}
def gradingPiece (l : Fin (D.j + 1) → ℤ) : Submodule Λ P.K' :=
  ((D.Hp.F.G.pc l).comap P.η.val.toLinearMap).map P.ρ.toLinearMap
noncomputable def fiberResidueMap : P.ξ →ₐ[Λ] D.XT.KT (D.j + 1) :=
  P.ρX.comp ((P.ρ.comp (Subalgebra.inclusion P.ξη)).codRestrict (imageInResidueField P.η P.ρ P.ξ)
    (fun x => ⟨⟨(x : D.Hp.K), P.ξη x.2⟩, x.2, rfl⟩))
end DivisorPointData

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsDivisorPointData : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ D : DivisorConstructionData.{u} Λ p e t, Nonempty (DivisorPointData D)

def ExistsDivisorGrading : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D),
  ∃ G : TorusGrading Λ P.K' (D.j + 1), ∀ l, G.pc l = P.gradingPiece l

def DivisorIsNormalVariety : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D), IsNormalVariety P.divisorSpace

def DivisorIsHomogeneous : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D) (G : TorusGrading Λ P.K' (D.j + 1)),
  (∀ l, G.pc l = P.gradingPiece l) →
  G.IsCoveredByHomogeneousCharts P.divisorSpace ∧ G.IsHomogeneousIdeal P.divisorSpace P.boundaryIdeal ∧
  ∀ R ∈ P.divisorSpace, ∃ A : Subalgebra Λ P.K', Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ G.IsHomogeneous A ∧ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ P.divisorSpace ∧ ∃ S : Set P.K', S ⊆ A ∧
    (∀ f ∈ S, f ∈ G.pc 0) ∧ ∀ R' ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A, P.boundaryIdeal R' = spanIn R' S

def DivisorBoundaryIdealIsCoherent : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D),
  IsCoherentIdeal P.divisorSpace P.boundaryIdeal ∧ ∀ R ∈ P.divisorSpace, ((D.Hp.F.p : ℕ) : P.K') ∈ P.boundaryIdeal R

def DivisorIsStrictNormalCrossings : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D),
  IsNormalVariety P.divisorSpace → ∀ R ∈ P.divisorSpace, IsStrictNormalCrossingsPrincipal (pullback P.divisorSpace P.boundaryIdeal) R

def DivisorTrdegEq : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D), Algebra.trdeg Λ P.K' = D.S.N

def DivisorHasQuasiProjectiveSections : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D) (F' : EquivariantBoundaryVariety Λ P.K' (D.j + 1)),
  F'.X = P.divisorSpace → F'.π = P.boundaryIdeal → (∀ l, F'.G.pc l = P.gradingPiece l) → Nonempty (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.QuasiProjectiveSections F')

def DivisorCoordinatesAreHomogeneous : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D),
  (∀ i, P.torusCoordinate i ≠ 0) ∧ (∀ i, P.torusCoordinate i ∈ P.gradingPiece (Pi.single i 1)) ∧ ∀ x : P.ηY, P.ρY x ∈ P.gradingPiece 0

def DivisorIsBirationalOntoImage : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D),
  ∀ z : P.K', ∃ a ∈ Algebra.adjoin Λ (Set.range P.ρY ∪ Set.range P.torusCoordinate),
    ∃ b ∈ Algebra.adjoin Λ (Set.range P.ρY ∪ Set.range P.torusCoordinate), b ≠ 0 ∧ z = a / b

def DivisorMapToAmbientIsImmersionOffBoundary : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D),
  (∀ R ∈ P.divisorSpace, ∃ RY ∈ D.S.FY.X, ∃ _ : RY ≤ P.ηY, ∀ x : P.ηY, (x : D.S.KY) ∈ RY →
    P.ρY x ∈ R ∧ (¬ IsUnitIn RY (x : D.S.KY) → ¬ IsUnitIn R (P.ρY x))) ∧
  ∀ R ∈ P.divisorSpace, (1 : P.K') ∈ P.boundaryIdeal R → ∃ RY ∈ D.S.FY.X, ∃ _ : RY ≤ P.ηY,
    IsLocalizationOf (Algebra.adjoin Λ ({z | ∃ x : P.ηY, (x : D.S.KY) ∈ RY ∧ z = P.ρY x} ∪ Set.range P.torusCoordinate ∪
      Set.range (fun i => (P.torusCoordinate i)⁻¹))) R

def DivisorBoundaryIdealEqPullback : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D),
  ∀ R ∈ P.divisorSpace, P.boundaryIdeal R = pullbackAlong D.S.FY.X P.ηY P.ρY D.S.FY.π R

def DivisorImageInZeroLocusOfForms : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D),
  ∀ i : Fin D.c, i.val < D.j + 1 → ∀ x : P.ηY, (x : D.S.KY) ∈ D.fd.ideal i P.ηY → P.ρY x = 0

def DivisorTorusCoordinatePowEqBoundary : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D),
  ∀ R ∈ P.divisorSpace, ∀ i, P.torusCoordinate i ∈ R ∧ P.boundaryIdeal R = spanIn R {P.torusCoordinate i ^ D.S.radiusExponent}

def FiberPointImageMemDivisorSpace : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D),
  P.fiberPointImage ∈ P.divisorSpace ∧ (1 : P.K') ∈ P.boundaryIdeal P.fiberPointImage

def DivisorTowerLevelIsOpenInModel : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D),
  ∃ W, (D.XT.FX (D.j + 1)).IsBlowupModel W ∧ IsOpenSubspace (normalizedClosure P.divisorSpace P.fiberPointImage P.ρX) W

def ExistsTorsorPointOverLift : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D),
  ∀ w₀ ∈ D.C', ∀ w' ∈ D.XT.lifts (D.j + 1) w₀, ∃ wHp : LocalSeminorm Λ D.Hp.K, wHp.R ∈ D.Hp.F.X ∧ PointOverResidue P.ξ P.fiberResidueMap wHp w' ∧
    (∃ R ∈ D.Hp.F.X, wHp.IsCentredAt R) ∧ wHp.v D.Tp ^ D.S.radiusExponent = idealNorm D.S.F.X D.S.F.π w₀ ∧
    ∃ w'' ∈ D.XT.lifts D.j w₀, ∃ wH : LocalSeminorm Λ D.H.K, wH.R ∈ D.H.F.X ∧ PointOverResidue D.xm.η D.xm.ρ wH w'' ∧ wHp.RestrictsTo wH

def ExistsDivisorPointOverLift : Prop := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p κ red s t φ → ∀ (D : DivisorConstructionData.{u} Λ p e t) (P : DivisorPointData D),
  ∀ w₀ ∈ D.C', ∀ w' ∈ D.XT.lifts (D.j + 1) w₀, ∀ wHp : LocalSeminorm Λ D.Hp.K, wHp.R ∈ D.Hp.F.X → PointOverResidue P.ξ P.fiberResidueMap wHp w' →
    (∃ R ∈ D.Hp.F.X, wHp.IsCentredAt R) → IsMonomialTimesVanishingParameter D.Hp D.blowupSpace D.formIdeal wHp →
    ∃ wH' : LocalSeminorm Λ P.K', wH'.R ∈ P.divisorSpace ∧ PointOverResidue P.fiberPointImage P.ρX wH' w' ∧ ∃ R ∈ P.divisorSpace, wH'.IsCentredAt R

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
