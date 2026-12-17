import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ClosedEmbeddingDescentDefs
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.QuasiProjectiveSections
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
universe u

structure BundledFrame (Λ : Type u) [CommRing Λ] (j : ℕ) where
  K : Type u
  [instFieldFunctionField : Field K]
  [instAlgebraFunctionField : Algebra Λ K]
  [faith : FaithfulSMul Λ K]
  F : EquivariantBoundaryVariety Λ K j

attribute [instance] BundledFrame.instFieldFunctionField BundledFrame.instAlgebraFunctionField BundledFrame.faith

section
variable {Λ : Type u} [CommRing Λ]

def IsOpenInProjectiveSpaceWith {KY : Type u} [Field KY] [Algebra Λ KY] (FY : EquivariantBoundaryVariety Λ KY 0) (N : ℕ) (s : Fin (N + 1) → KY) : Prop :=
  (∀ a, s a ≠ 0) ∧ IsOpenSubspace FY.X (projectiveClosure (k := Λ) s) ∧
    AlgebraicIndependent Λ (fun i : Fin N => s i.succ / s 0) ∧
    ∀ x : KY, ∃ a ∈ projectiveChart (k := Λ) s 0, ∃ b ∈ projectiveChart (k := Λ) s 0, b ≠ 0 ∧ x = a / b

variable (Λ) in
structure EmbeddedPointData where
  K : Type u
  KY : Type u
  [instFieldFunctionField : Field K]
  [instAlgebraFunctionField : Algebra Λ K]
  [sK : FaithfulSMul Λ K]
  [instFieldAmbientField : Field KY]
  [instAlgebraAmbientField : Algebra Λ KY]
  [sY : FaithfulSMul Λ KY]
  F : EquivariantBoundaryVariety Λ K 0
  FY : EquivariantBoundaryVariety Λ KY 0
  qp : IsQuasiProjective F.X
  e : ClosedEmbedding F FY
  w : LocalSeminorm Λ K
  hw : w ∈ F.normSphere
  wY : LocalSeminorm Λ KY
  hover : e.PointOver wY w
  N : ℕ
  s : Fin (N + 1) → KY
  isOpenInProjectiveSpace : IsOpenInProjectiveSpaceWith FY N s
  σY : SncModelStructure FY
  near : σY.TubeIsNhd {wY}

attribute [instance] EmbeddedPointData.instFieldFunctionField EmbeddedPointData.instAlgebraFunctionField EmbeddedPointData.sK EmbeddedPointData.instFieldAmbientField EmbeddedPointData.instAlgebraAmbientField EmbeddedPointData.sY

def EmbeddedPointData.torsorRootExponent (S : EmbeddedPointData Λ) : ℕ := 4 * (S.N + 2) + 1

def EmbeddedPointData.IsNhdInNormSphere (S : EmbeddedPointData Λ) (C : Set (LocalSeminorm Λ S.K)) : Prop :=
  C ⊆ S.F.normSphere ∧ S.w ∈ C ∧ ∃ U : Set (LocalSeminorm Λ S.K), @IsOpen _ S.F.topology U ∧ S.w ∈ U ∧ U ∩ S.F.normSphere ⊆ C

structure RadiusTorsorTower (S : EmbeddedPointData Λ) where
  KT : ℕ → Type u
  [instFieldLevelField : ∀ i, Field (KT i)]
  [instAlgebraLevelField : ∀ i, Algebra Λ (KT i)]
  [faith : ∀ i, FaithfulSMul Λ (KT i)]
  [instAlgebraLevelFieldSucc : ∀ i, Algebra (KT i) (KT (i + 1))]
  [tow : ∀ i, IsScalarTower Λ (KT i) (KT (i + 1))]
  base : S.K ≃ₐ[Λ] KT 0
  FX : ∀ i, EquivariantBoundaryVariety Λ (KT i) i
  pts0 : ∀ R : Subalgebra Λ (KT 0), R ∈ (FX 0).X ↔ R.comap base.toAlgHom ∈ normalizedBlowup S.F.X S.F.π
  π0 : ∀ R ∈ (FX 0).X, (FX 0).π R = (fun f => base f) '' pullback S.F.X S.F.π (R.comap base.toAlgHom)
  p0 : (FX 0).p = S.F.p
  T : ∀ i, KT (i + 1)
  isRadiusTorsorFrame_succ : ∀ i, IsRadiusTorsorFrame (FX i) (FX i).X (FX i).π unitIdeal S.torsorRootExponent (T i) (FX (i + 1))
  hyp : ∀ i, RadiusTorsorHypotheses (FX i) (FX i).X (FX i).π unitIdeal

attribute [instance] RadiusTorsorTower.instFieldLevelField RadiusTorsorTower.instAlgebraLevelField RadiusTorsorTower.faith RadiusTorsorTower.instAlgebraLevelFieldSucc RadiusTorsorTower.tow

namespace RadiusTorsorTower
variable {S : EmbeddedPointData Λ} (XT : RadiusTorsorTower S)

noncomputable def toLevelField : (i : ℕ) → S.K →ₐ[Λ] XT.KT i
  | 0 => XT.base.toAlgHom
  | i + 1 => (IsScalarTower.toAlgHom Λ (XT.KT i) (XT.KT (i + 1))).comp (toLevelField i)

noncomputable def torusCoords : (i : ℕ) → Fin i → XT.KT i
  | 0 => Fin.elim0
  | i + 1 => fun a => if h : a.val < i then algebraMap (XT.KT i) (XT.KT (i + 1)) (torusCoords i ⟨a.val, h⟩) else XT.T i

def pointLifts : (i : ℕ) → LocalSeminorm Λ S.K → Set (LocalSeminorm Λ (XT.KT i))
  | 0, w₀ => {w | w.R ∈ (XT.FX 0).X ∧ w.R = w₀.R.map XT.base.toAlgHom ∧ ∀ f, w.v (XT.base f) = w₀.v f}
  | i + 1, w₀ => {w | w.R ∈ (XT.FX (i + 1)).X ∧ ∃ w' ∈ pointLifts i w₀, w.RestrictsTo w' ∧
      w.v (XT.T i) ^ S.torsorRootExponent = idealNorm S.F.X S.F.π w₀}

end RadiusTorsorTower

def formIdeal {KY : Type u} [Field KY] [Algebra Λ KY] {N : ℕ} (s : Fin (N + 1) → KY) (d : ℕ)
    (P : MvPolynomial (Fin (N + 1)) Λ) : IdealSheaf Λ KY :=
  fun R => spanIn R {g | ∃ a, (∀ b, s b / s a ∈ R) ∧ g = MvPolynomial.aeval s P / s a ^ d}

structure DefiningForms (S : EmbeddedPointData Λ) (c : ℕ) where
  d : ℕ
  P : Fin c → MvPolynomial (Fin (S.N + 1)) Λ
  hom : ∀ i, (P i).IsHomogeneous d
  nz : ∀ i, MvPolynomial.aeval S.s (P i) ≠ 0
  onX : ∀ i, ∀ x : S.e.η, (x : S.KY) ∈ formIdeal S.s d (P i) S.e.η → S.e.ρ x = 0
  gen : spanIn S.wY.R (⋃ i, formIdeal S.s d (P i) S.wY.R) = {x | x ∈ S.wY.R ∧ ¬ IsUnitIn S.e.η x}
  codim : Algebra.trdeg Λ S.K + c = S.N

end

section
variable {Λ : Type u} [CommRing Λ]

def PointOverResidue {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L'] (η : Subalgebra Λ L) (ρ : η →ₐ[Λ] L')
    (wH : LocalSeminorm Λ L) (w' : LocalSeminorm Λ L') : Prop :=
  ∃ _ : wH.R ≤ η, w'.R = (wH.R.comap η.val).map ρ ∧ ∀ x : η, (x : L) ∈ wH.R → wH.v x = w'.v (ρ x)

def normalizedClosure {L L' : Type u} [Field L] [Algebra Λ L] [Field L'] [Algebra Λ L'] (H : PointSpace Λ L)
    (η : Subalgebra Λ L) (ρ : η →ₐ[Λ] L') : PointSpace Λ L' :=
  {S | ∃ A : Subalgebra Λ L, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ H ∧ A ≤ η ∧ S ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalization ((A.comap η.val).map ρ))}

def pullbackAlong {L KY : Type u} [Field L] [Algebra Λ L] [Field KY] [Algebra Λ KY] (XY : PointSpace Λ KY)
    (η : Subalgebra Λ KY) (ρ : η →ₐ[Λ] L) (I : IdealSheaf Λ KY) : IdealSheaf Λ L :=
  fun R => spanIn R {z | ∃ x : η, ∃ RY ∈ XY, RY ≤ η ∧ (x : KY) ∈ I RY ∧
    (∀ y : η, (y : KY) ∈ RY → ρ y ∈ R) ∧ z = ρ x}

structure EquivariantAmbientMap (S : EmbeddedPointData Λ) {j : ℕ} (H : BundledFrame Λ j) where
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
  πeq : ∀ R ∈ H.F.X, H.F.π R = pullbackAlong S.FY.X η ρ S.FY.π R

structure TowerLevelPoint {S : EmbeddedPointData Λ} (XT : RadiusTorsorTower S) {j : ℕ} (H : BundledFrame Λ j) where
  η : Subalgebra Λ H.K
  mem : η ∈ H.F.X
  off : (1 : H.K) ∈ H.F.π η
  ρ : η →ₐ[Λ] XT.KT j
  surj : Function.Surjective ρ
  ker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : H.K)
  model : ∃ W, (XT.FX j).IsBlowupModel W ∧ IsOpenSubspace (normalizedClosure H.F.X η ρ) W

def IsMonomialTimesParameterAt {j : ℕ} (Hp : BundledFrame Λ j) (VL : PointSpace Λ Hp.K) (fI : IdealSheaf Λ Hp.K) (wHp : LocalSeminorm Λ Hp.K) : Prop :=
  ∀ x ∈ VL, wHp.IsCentredAt x → ∃ m f', m ∈ boundaryMonoid (pullback Hp.F.X Hp.F.π) x ∧ f' ∈ x ∧
    pullback Hp.F.X fI x = spanIn x {m * f'} ∧
    (∃ L : LogCoordinates x (pullback Hp.F.X Hp.F.π x), IsPositiveOrthant L ∧ f' ∈ Set.range L.y) ∧ wHp.v f' = 0

end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
