import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.LogPrincipalizationAllBases
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.DefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ClosedSubvarietyEmbedding
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalizedFrames.RadiusFunction
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TorusFamilies.PowerSeriesCoeffSpan
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.SubalgebraSpecProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogCharts
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.ChartRegularityProperties
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.TransverseCuts.RestrictionToStratumClosure
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.LocalResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
export Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (IsOpenInProjectiveSpaceWith PointOverResidue formIdeal normalizedClosure pullbackAlong)
universe u

structure BundledBoundaryVariety (Λ : Type u) [CommRing Λ] (p : ℕ) {m : ℕ} (t : Fin m → Λ) (j : ℕ) where
  K : Type u
  [instField : Field K]
  [instAlgebra : Algebra Λ K]
  [faith : FaithfulSMul Λ K]
  F : EquivariantBoundaryVariety Λ K j
  pe : F.p = p
  boundaryContainsParameters : BoundaryContainsParameters F t

attribute [instance] BundledBoundaryVariety.instField BundledBoundaryVariety.instAlgebra BundledBoundaryVariety.faith

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

structure EmbeddedPointData (Λ : Type u) [CommRing Λ] (p e : ℕ) {m : ℕ} (t : Fin m → Λ) where
  K : Type u
  KY : Type u
  [instField : Field K]
  [instAlgebra : Algebra Λ K]
  [sK : FaithfulSMul Λ K]
  [instFieldAmbient : Field KY]
  [instAlgebraAmbient : Algebra Λ KY]
  [sY : FaithfulSMul Λ KY]
  F : EquivariantBoundaryVariety Λ K 0
  FY : EquivariantBoundaryVariety Λ KY 0
  pe : F.p = p
  boundaryContainsParameters : BoundaryContainsParameters F t
  peY : FY.p = p
  ambient_boundaryContainsParameters : BoundaryContainsParameters FY t
  qp : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsQuasiProjective F.X
  e : ClosedSubvarietyEmbedding F FY
  w : LocalSeminorm Λ K
  hw : w ∈ F.normSphere
  wY : LocalSeminorm Λ KY
  hover : e.PointLiesOver wY w
  N : ℕ
  s : Fin (N + 1) → KY
  isOpenInProjectiveSpace : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IsOpenInProjectiveSpaceWith FY N s
  σY : SncModelStructure FY
  near : σY.TubeIsNhd {wY}

attribute [instance] EmbeddedPointData.instField EmbeddedPointData.instAlgebra EmbeddedPointData.sK EmbeddedPointData.instFieldAmbient EmbeddedPointData.instAlgebraAmbient EmbeddedPointData.sY

def EmbeddedPointData.radiusExponent (S : EmbeddedPointData Λ p e t) : ℕ := 4 * (S.N + m + e + 2) + 1

def EmbeddedPointData.IsNhd (S : EmbeddedPointData Λ p e t) (C : Set (LocalSeminorm Λ S.K)) : Prop :=
  C ⊆ S.F.normSphere ∧ S.w ∈ C ∧ ∃ U : Set (LocalSeminorm Λ S.K), @IsOpen _ S.F.topology U ∧ S.w ∈ U ∧ U ∩ S.F.normSphere ⊆ C

structure BlowupTorsorTower (S : EmbeddedPointData Λ p e t) where
  KT : ℕ → Type u
  [instField : ∀ i, Field (KT i)]
  [instAlgebra : ∀ i, Algebra Λ (KT i)]
  [faith : ∀ i, FaithfulSMul Λ (KT i)]
  [instAlgebraSucc : ∀ i, Algebra (KT i) (KT (i + 1))]
  [tow : ∀ i, IsScalarTower Λ (KT i) (KT (i + 1))]
  base : S.K ≃ₐ[Λ] KT 0
  FX : ∀ i, EquivariantBoundaryVariety Λ (KT i) i
  pts0 : ∀ R : Subalgebra Λ (KT 0), R ∈ (FX 0).X ↔ R.comap base.toAlgHom ∈ normalizedBlowup S.F.X S.F.π
  π0 : ∀ R ∈ (FX 0).X, (FX 0).π R = (fun f => base f) '' pullback S.F.X S.F.π (R.comap base.toAlgHom)
  p0 : (FX 0).p = S.F.p
  T : ∀ i, KT (i + 1)
  isRadiusTorsorFrame : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsRadiusTorsorFrame (FX i) (FX i).X (FX i).π unitIdeal S.radiusExponent (T i) (FX (i + 1))
  hyp : ∀ i, Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses (FX i) (FX i).X (FX i).π unitIdeal
  boundaryContainsParameters : ∀ i, BoundaryContainsParameters (FX i) t

attribute [instance] BlowupTorsorTower.instField BlowupTorsorTower.instAlgebra BlowupTorsorTower.faith BlowupTorsorTower.instAlgebraSucc BlowupTorsorTower.tow

namespace BlowupTorsorTower
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.BlowupTorsorTower
variable {S : EmbeddedPointData Λ p e t} (XT : BlowupTorsorTower S)

noncomputable def toLevelField : (i : ℕ) → S.K →ₐ[Λ] XT.KT i
  | 0 => XT.base.toAlgHom
  | i + 1 => (IsScalarTower.toAlgHom Λ (XT.KT i) (XT.KT (i + 1))).comp (toLevelField i)

noncomputable def torusCoordinates : (i : ℕ) → Fin i → XT.KT i
  | 0 => Fin.elim0
  | i + 1 => fun a => if h : a.val < i then algebraMap (XT.KT i) (XT.KT (i + 1)) (torusCoordinates i ⟨a.val, h⟩) else XT.T i

def lifts : (i : ℕ) → LocalSeminorm Λ S.K → Set (LocalSeminorm Λ (XT.KT i))
  | 0, w₀ => {w | w.R ∈ (XT.FX 0).X ∧ w.R = w₀.R.map XT.base.toAlgHom ∧ ∀ f, w.v (XT.base f) = w₀.v f}
  | i + 1, w₀ => {w | w.R ∈ (XT.FX (i + 1)).X ∧ ∃ w' ∈ lifts i w₀, w.RestrictsTo w' ∧
      w.v (XT.T i) ^ S.radiusExponent = idealNorm S.F.X S.F.π w₀}

end BlowupTorsorTower

structure DefiningForms (S : EmbeddedPointData Λ p e t) (c : ℕ) where
  d : ℕ
  P : Fin c → MvPolynomial (Fin (S.N + 1)) Λ
  hom : ∀ i, (P i).IsHomogeneous d
  nz : ∀ i, MvPolynomial.aeval S.s (P i) ≠ 0
  onX : ∀ i, ∀ x : S.e.η, (x : S.KY) ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.formIdeal S.s d (P i) S.e.η → S.e.ρ x = 0
  gen : spanIn S.wY.R (⋃ i, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.formIdeal S.s d (P i) S.wY.R) = {x | x ∈ S.wY.R ∧ ¬ IsUnitIn S.e.η x}
  codim : Algebra.trdeg Λ S.K + c = S.N

end

section
variable {Λ : Type u} [CommRing Λ] {p e m : ℕ} {t : Fin m → Λ}

structure EquivariantMapToProductAffineSpace (S : EmbeddedPointData Λ p e t) {j : ℕ} (H : BundledBoundaryVariety Λ p t j) where
  η : Subalgebra Λ S.KY
  mem : η ∈ S.FY.X
  ρ : η →ₐ[Λ] H.K
  ker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : S.KY)
  T : Fin j → H.K
  Tne : ∀ i, T i ≠ 0
  Thom : ∀ i, T i ∈ H.F.G.pc (Pi.single i 1)
  deg0 : ∀ x : η, ρ x ∈ H.F.G.pc 0
  gen : ∀ z : H.K, ∃ a ∈ Algebra.adjoin Λ (Set.range ρ ∪ Set.range T),
    ∃ b ∈ Algebra.adjoin Λ (Set.range ρ ∪ Set.range T), b ≠ 0 ∧ z = a / b
  dom : ∀ R ∈ H.F.X, ∃ RY ∈ S.FY.X, ∃ _ : RY ≤ η,
    ∀ x : η, (x : S.KY) ∈ RY → ρ x ∈ R ∧ (¬ IsUnitIn RY (x : S.KY) → ¬ IsUnitIn R (ρ x))
  imm : ∀ R ∈ H.F.X, (1 : H.K) ∈ H.F.π R → ∃ RY ∈ S.FY.X, ∃ _ : RY ≤ η,
    IsLocalizationOf (Algebra.adjoin Λ ({z | ∃ x : η, (x : S.KY) ∈ RY ∧ z = ρ x} ∪ Set.range T ∪
      Set.range (fun i => (T i)⁻¹))) R
  πeq : ∀ R ∈ H.F.X, H.F.π R = Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.pullbackAlong S.FY.X η ρ S.FY.π R

structure TowerGenericPoint {S : EmbeddedPointData Λ p e t} (XT : BlowupTorsorTower S) {j : ℕ} (H : BundledBoundaryVariety Λ p t j) where
  η : Subalgebra Λ H.K
  mem : η ∈ H.F.X
  off : (1 : H.K) ∈ H.F.π η
  ρ : η →ₐ[Λ] XT.KT j
  surj : Function.Surjective ρ
  ker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : H.K)
  model : ∃ W, (XT.FX j).IsBlowupModel W ∧ IsOpenSubspace (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.normalizedClosure H.F.X η ρ) W

def HasSncStructureContainingLifts {S : EmbeddedPointData Λ p e t} (XT : BlowupTorsorTower S) (C : Set (LocalSeminorm Λ S.K)) (i : ℕ) : Prop :=
  ∃ σ : SncModelStructure (XT.FX i), ∀ w₀ ∈ C, XT.lifts i w₀ ⊆ (XT.FX i).tube σ.V

def IsMonomialTimesVanishingParameter {j : ℕ} (Hp : BundledBoundaryVariety Λ p t j) (VL : PointSpace Λ Hp.K) (fI : IdealSheaf Λ Hp.K) (wHp : LocalSeminorm Λ Hp.K) : Prop :=
  ∀ x ∈ VL, wHp.IsCentredAt x → ∃ m f', m ∈ boundaryMonoid (pullback Hp.F.X Hp.F.π) x ∧ f' ∈ x ∧
    pullback Hp.F.X fI x = spanIn x {m * f'} ∧
    (∃ L : LogCoordinates x (pullback Hp.F.X Hp.F.π x), IsPositiveOrthant L ∧ f' ∈ Set.range L.y) ∧ wHp.v f' = 0

def IsAdmissibleUntiltField (Λ : Type u) [CommRing Λ] {p : ℕ} [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] {O : Type u} [CommRing O]
    [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) : Prop :=
  MonicPolynomialsHaveRoots V ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V κ ∧ UntiltFieldIsValued V ∧ Desingularization.LogResolution.ExistenceOfResolution.WittVectorBase.ChartLifts.IsLargeResidueField Λ V

def BallGrowthGe {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O}
    {L : Type u} [Field L] [Algebra Λ L] (π : IdealSheaf Λ L) (U : PointSpace Λ L)
    (fI : IdealSheaf Λ L) (P : UntiltPoint V Λ L t) (c : ℝ) : Prop :=
  ∀ r : NNReal, 0 < r → r < 1 → ∀ ε : ℝ, 0 < ε → ∃ Q : UntiltPoint V Λ L t,
    InBall (p := p) (π := π) (U := U) (AlgHom.id Λ L) P Q r true ∧ c * (r : ℝ) - ε < untiltIdealNorm U fI Q

def OrderHypotheses (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p] {m : ℕ} (t : Fin m → Λ) {j : ℕ}
    (H : BundledBoundaryVariety Λ p t j) (fI : IdealSheaf Λ H.K) (M' : ℕ) (wH : LocalSeminorm Λ H.K) : Prop :=
  wH.R ∈ H.F.X ∧ (1 : H.K) ∈ H.F.π wH.R ∧ (∃ R ∈ H.F.X, wH.IsCentredAt R) ∧ (∀ g ∈ fI wH.R, wH.v g = 0) ∧
  ∀ (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) ,
    IsAdmissibleUntiltField Λ κ V → ∀ P : UntiltPoint V Λ H.K t, P.LiesOver wH → BallGrowthGe H.F.π H.F.X fI P (idealNorm H.F.X H.F.π wH ^ M')

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

def ExistsBlowupTorsorTower : Prop := FrobeniusLiftBase Λ p κ red s t φ → ∀ S : EmbeddedPointData.{u} Λ p e t, Nonempty (BlowupTorsorTower S)

def TowerSncStructureDescends : Prop := FrobeniusLiftBase Λ p κ red s t φ → ∀ (S : EmbeddedPointData.{u} Λ p e t) (XT : BlowupTorsorTower S) (C : Set (LocalSeminorm Λ S.K)) (i : ℕ),
  S.IsNhd C → HasSncStructureContainingLifts XT C (i + 1) → HasSncStructureContainingLifts XT C i

def ExistsSncStructureNearOfBlowupTube : Prop := FrobeniusLiftBase Λ p κ red s t φ → ∀ (S : EmbeddedPointData.{u} Λ p e t) (XT : BlowupTorsorTower S) (C : Set (LocalSeminorm Λ S.K)),
  S.IsNhd C → HasSncStructureContainingLifts XT C 0 → ∃ σ : SncModelStructure S.F, σ.TubeIsNhd {S.w}

def TorusQuotientNormalizedBlowupIsLogRegular : Prop := FrobeniusLiftBase Λ p κ red s t φ → ∀ (K K' : Type u) [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field K']
  [Algebra Λ K'] [FaithfulSMul Λ K'] [Algebra K K'] [IsScalarTower Λ K K'] (j : ℕ) (F : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K j p t)
  (W V' : PointSpace Λ K) (Nn Dd : IdealSheaf Λ K) (r : ℕ) (T : K') (F' : EquivariantBoundaryVariety Λ K' (j + 1)) (Wp Vp : PointSpace Λ K'),
  F.IsBlowupModel W → IsOpenSubspace V' W → V'.Nonempty → F.G.IsCoveredByHomogeneousCharts V' → 0 < r → Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.RadiusTorsorHypotheses F.toEquivariantBoundaryVariety V' Nn Dd →
  Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsRadiusTorsorFrame F.toEquivariantBoundaryVariety V' Nn Dd r T F' → F'.IsBlowupModel Wp → IsOpenSubspace Vp Wp → Vp.Nonempty → F'.G.IsCoveredByHomogeneousCharts Vp →
  (∀ R ∈ Vp, IsStrictNormalCrossingsPrincipal (pullback F'.X F'.π) R) →
  (∀ R ∈ normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct F'.G r), IsLogRegularPrincipal (pullback F'.X F'.π) R) ∧
  (∀ R ∈ Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K) (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct F'.G r)), IsLogRegularPrincipal (pullback F.X F.π) R) ∧
  F.G.IsCoveredByHomogeneousCharts (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K) (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct F'.G r))) ∧
  ∃ W', F.IsBlowupModel W' ∧ IsOpenSubspace (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.torusQuotient (K := K) (normalizedBlowup Vp (Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.weightIdealProduct F'.G r))) W'

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
