import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

section
variable {Λ : Type u} [CommRing Λ]

def imagePoint {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L'] (η : Subalgebra Λ L)
    (ρ : η →ₐ[Λ] L') (R : Subalgebra Λ L) : Subalgebra Λ L' := (R.comap η.val).map ρ

variable (Λ) in
structure DivisorData where
  S : EmbeddedPointData Λ
  c : ℕ
  fd : DefiningForms S c
  XT : RadiusTorsorTower S
  j : ℕ
  hj : j < c
  H : BundledFrame Λ j
  ym : EquivariantAmbientMap S H
  xm : TowerLevelPoint XT H
  C : Set (LocalSeminorm Λ S.K)
  isInductionLevel : IsIntersectionFrameAt fd XT j H ym xm C
  C' : Set (LocalSeminorm Λ S.K)
  sub : C' ⊆ C
  nb : S.IsNhdInNormSphere C'
  Hp : BundledFrame Λ (j + 1)
  [instAlgebra : Algebra H.K Hp.K]
  [tow : IsScalarTower Λ H.K Hp.K]
  Tp : Hp.K
  isRadiusTorsorFrame : IsRadiusTorsorFrame H.F H.F.X H.F.π unitIdeal S.torsorRootExponent Tp Hp.F
  thyp : RadiusTorsorHypotheses H.F H.F.X H.F.π unitIdeal
  JJ : IdealSheaf Λ Hp.K
  q : Hp.F.IsAdmissibleIdeal Hp.F.X JJ
  snc : ∀ x ∈ normalizedBlowup Hp.F.X JJ, IsStrictNormalCrossingsPrincipal (pullback Hp.F.X Hp.F.π) x
  ord : ∀ w₀ ∈ C', ∀ w' ∈ XT.pointLifts j w₀, ∀ wH : LocalSeminorm Λ H.K, wH.R ∈ H.F.X → PointOverResidue xm.η xm.ρ wH w' →
    ∀ wHp : LocalSeminorm Λ Hp.K, wHp.R ∈ Hp.F.X → wHp.RestrictsTo wH → wHp.v Tp ^ S.torsorRootExponent = idealNorm S.F.X S.F.π w₀ →
      IsMonomialTimesParameterAt Hp (normalizedBlowup Hp.F.X JJ) (pullToExtension H.F.X (pullbackAlong S.FY.X ym.η ym.ρ (fd.ideal ⟨j, hj⟩))) wHp

attribute [instance] DivisorData.instAlgebra DivisorData.tow

namespace DivisorData
variable (D : DivisorData Λ)
def blowupSpace : PointSpace Λ D.Hp.K := normalizedBlowup D.Hp.F.X D.JJ
def formIdeal : IdealSheaf Λ D.Hp.K := pullToExtension D.H.F.X (pullbackAlong D.S.FY.X D.ym.η D.ym.ρ (D.fd.ideal ⟨D.j, D.hj⟩))
noncomputable def torusCoords : Fin (D.j + 1) → D.Hp.K :=
  Fin.snoc (α := fun _ => D.Hp.K) (fun i => algebraMap D.H.K D.Hp.K (D.ym.T i)) D.Tp
end DivisorData

structure DivisorPoint (D : DivisorData Λ) where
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
  Tξ : ∀ i, D.torusCoords i ∈ ξ
  ηY : Subalgebra Λ D.S.KY
  ηYmem : ηY ∈ D.S.FY.X
  ηYle : ηY ≤ D.ym.η
  ρY : ηY →ₐ[Λ] K'
  ρYeq : ∀ x : ηY, ∃ h : algebraMap D.H.K D.Hp.K (D.ym.ρ ⟨x, ηYle x.2⟩) ∈ η, ρY x = ρ ⟨_, h⟩
  ρYker : ∀ x : ηY, ρY x = 0 ↔ ¬ IsUnitIn ηY (x : D.S.KY)
  ρX : imagePoint η ρ ξ →ₐ[Λ] D.XT.KT (D.j + 1)
  ρXsurj : Function.Surjective ρX
  ρXker : ∀ x : imagePoint η ρ ξ, ρX x = 0 ↔ ¬ IsUnitIn (imagePoint η ρ ξ) (x : K')
  agreeX : ∀ x : D.S.e.η, ∃ hx : (x : D.S.KY) ∈ ηY, ∃ hy : ρY ⟨x, hx⟩ ∈ imagePoint η ρ ξ,
    ρX ⟨_, hy⟩ = D.XT.toLevelField (D.j + 1) (D.S.e.ρ x)
  agreeT : ∀ i, ∃ h : ρ ⟨D.torusCoords i, ξη (Tξ i)⟩ ∈ imagePoint η ρ ξ, ρX ⟨_, h⟩ = D.XT.torusCoords (D.j + 1) i

attribute [instance] DivisorPoint.instField DivisorPoint.instAlgebra DivisorPoint.faith

namespace DivisorPoint
variable {D : DivisorData Λ} (P : DivisorPoint D)
def towerPoint : Subalgebra Λ P.K' := imagePoint P.η P.ρ P.ξ
noncomputable def fiberResidueMap : P.ξ →ₐ[Λ] D.XT.KT (D.j + 1) :=
  P.ρX.comp ((P.ρ.comp (Subalgebra.inclusion P.ξη)).codRestrict (imagePoint P.η P.ρ P.ξ)
    (fun x => ⟨⟨(x : D.Hp.K), P.ξη x.2⟩, x.2, rfl⟩))
end DivisorPoint

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction
