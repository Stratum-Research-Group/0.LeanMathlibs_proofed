import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.LevelZeroFrame
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.CubeFrameSuccessor
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTowerExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.FrameOverBase
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.RationalFunctionTower
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorusQuotientDescent
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RadiusTorsorFrames
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.InvertibleBoundaryVariety
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.CubeTower Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K]

structure TowerLevel (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (i : ℕ) where
  T : Type u
  [instFieldCoeffField : Field T]
  [instAlgebraGroundField : Algebra k T]
  [instAlgebraFunctionField : Algebra K T]
  [tow : IsScalarTower k K T]
  X : FrameOverBase B.F i T

attribute [instance] TowerLevel.instFieldCoeffField TowerLevel.instAlgebraGroundField TowerLevel.instAlgebraFunctionField TowerLevel.tow

@[reducible] noncomputable def ratFuncAlgebraGroundField (T : Type u) [Field T] [Algebra k T] : Algebra k (RatFunc T) :=
  ((algebraMap T (RatFunc T)).comp (algebraMap k T)).toAlgebra

@[reducible] noncomputable def ratFuncAlgebraFunctionField (T : Type u) [Field T] [Algebra K T] : Algebra K (RatFunc T) :=
  ((algebraMap T (RatFunc T)).comp (algebraMap K T)).toAlgebra

theorem isScalarTower_groundField_functionField_ratFunc (T : Type u) [Field T] [Algebra k T] [Algebra K T] [IsScalarTower k K T] :
    @IsScalarTower k K (RatFunc T) _ (ratFuncAlgebraFunctionField T).toSMul (ratFuncAlgebraGroundField T).toSMul := by
  let _ := ratFuncAlgebraGroundField (k := k) T; let _ := ratFuncAlgebraFunctionField (K := K) T
  exact IsScalarTower.of_algebraMap_eq fun x => by
    simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
    rw [IsScalarTower.algebraMap_apply k K T]

theorem isScalarTower_groundField_ratFunc (T : Type u) [Field T] [Algebra k T] :
    @IsScalarTower k T (RatFunc T) _ _ (ratFuncAlgebraGroundField T).toSMul := by
  let _ := ratFuncAlgebraGroundField (k := k) T
  exact IsScalarTower.of_algebraMap_eq fun x => rfl

theorem isScalarTower_functionField_ratFunc (T : Type u) [Field T] [Algebra K T] :
    @IsScalarTower K T (RatFunc T) _ _ (ratFuncAlgebraFunctionField T).toSMul := by
  let _ := ratFuncAlgebraFunctionField (K := K) T
  exact IsScalarTower.of_algebraMap_eq fun x => rfl
end

theorem isCubeOf_of_eq_cube {k : Type u} [CommRing k] (hCO : ToricExtensionDominatesUnique k) (hVa : VarietyProperties k) (hBa : ChartAxioms k)
    {K K' K'' : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] [Field K'] [Algebra k K']
    [Algebra K K'] [IsScalarTower k K K'] [Field K''] [Algebra k K''] [Algebra K K''] [Algebra K' K'']
    [IsScalarTower k K K''] [IsScalarTower k K' K''] [IsScalarTower K K' K'']
    (F₀ : EquivariantBoundaryVariety k K 0) {l : ℕ} (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'') (c₀ : ℕ) (μ : K'') (hc : 0 < c₀)
    (ht : Transcendental K' μ) (ha : IntermediateField.adjoin K' {μ} = ⊤)
    (hX : X''.F.X = cube X'.F.X X'.F.π c₀ μ) (hv : X''.v = Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) μ) :
    IsCubeFrame X'.F c₀ μ X''.F := by
  have : FaithfulSMul k K' := (faithfulSMul_iff_algebraMap_injective k K').2 (by
    rw [IsScalarTower.algebraMap_eq k K K']
    exact (algebraMap K K').injective.comp (FaithfulSMul.algebraMap_injective k K))
  refine ⟨ht, ha, hX, fun R'' hR'' => ?_, X''.pEq.trans X'.pEq.symm, ?_, ?_⟩
  · obtain ⟨hloc, R', hR', hd, -⟩ := hCO K' l X'.F c₀ hc K'' μ ht ha R'' (hX ▸ hR'')
    rw [X''.piEq R'' hR'', pullToExtension_congr (fun R h => X'.piEq R h) R'']
    exact (FrameOverBase.pullToExtensionTrans_of_varietyProperties k hVa K K' K'' F₀.X X'.F.X F₀.π R'' F₀.var
      (fun R' h => (FrameOverBase.framePointsLieOverBase_of_chartAxioms k hBa K K' F₀ l X' R' h).2) hloc ⟨R', hR', hd⟩).symm
  · intro d f hf
    refine map_mem_piece_of_adjoin_eq_top (K := K) X'.F.G X''.F.G (snocZeroAddMonoidHom l) X'.v X'.gen X'.deg0 (fun c => X''.deg0 c) X'.degv
      (fun j => ?_) d f hf
    have h1 := X''.degv j.castSucc
    rw [hv, Fin.snoc_castSucc, piSingle_castSucc_eq_snoc] at h1
    exact h1
  · have h1 := X''.degv (Fin.last l)
    rw [hv, Fin.snoc_last, piSingle_last_eq_snoc] at h1
    exact h1

section
variable {k : Type u} [CommRing k] [IsDomain k] [IsLocalRing k] [IsNoetherianRing k] [CharZero k]
  {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {m : ℕ} {t : Fin m → k}

theorem exists_next (hOC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeIsFrameOverBase k t) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (hsc : BoundaryContainsParameters B.F t) {i : ℕ} (L : TowerLevel B i) :
    let _ := ratFuncAlgebraGroundField (k := k) L.T; let _ := ratFuncAlgebraFunctionField (K := K) L.T
    have := isScalarTower_groundField_functionField_ratFunc (k := k) (K := K) L.T; have := isScalarTower_groundField_ratFunc (k := k) L.T; have := isScalarTower_functionField_ratFunc (K := K) L.T
    ∃ X'' : FrameOverBase B.F (i + 1) (RatFunc L.T), X''.F.X = cube L.X.F.X L.X.F.π 1 (RatFunc.X : RatFunc L.T) ∧
      X''.v = Fin.snoc (fun l => algebraMap L.T (RatFunc L.T) (L.X.v l)) (RatFunc.X : RatFunc L.T) := by
  let _ := ratFuncAlgebraGroundField (k := k) L.T; let _ := ratFuncAlgebraFunctionField (K := K) L.T
  have := isScalarTower_groundField_functionField_ratFunc (k := k) (K := K) L.T; have := isScalarTower_groundField_ratFunc (k := k) L.T; have := isScalarTower_functionField_ratFunc (K := K) L.T
  exact hOC K L.T (RatFunc L.T) B.F hsc i L.X 1 RatFunc.X one_pos (fun R h => (B.snc R h).2)
    (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTowerFrames.isPrincipalAt_boundaryIdeal_of_over B L.X) RatFunc.transcendental_X RatFunc.adjoin_X

noncomputable def succLevel (hOC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeIsFrameOverBase k t) {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (hsc : BoundaryContainsParameters B.F t) {i : ℕ}
    (L : TowerLevel B i) : TowerLevel B (i + 1) :=
  letI := ratFuncAlgebraGroundField (k := k) L.T; letI := ratFuncAlgebraFunctionField (K := K) L.T
  haveI := isScalarTower_groundField_functionField_ratFunc (k := k) (K := K) L.T
  { T := RatFunc L.T, X := (exists_next hOC hsc L).choose }

noncomputable def tower (hFN : FiniteNormalization k) (hOC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeIsFrameOverBase k t) (B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K) (hsc : BoundaryContainsParameters B.F t) :
    (i : ℕ) → TowerLevel B i
  | 0 => { T := K, X := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTowerFrames.levelZeroFrameOverBase hFN B }
  | i + 1 => succLevel hOC hsc (tower hFN hOC B hsc i)

theorem isCubeOf_next (hCO : ToricExtensionDominatesUnique k) (hVa : VarietyProperties k) (hBa : ChartAxioms k) (hOC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeIsFrameOverBase k t)
    {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} (hsc : BoundaryContainsParameters B.F t) {i : ℕ} (L : TowerLevel B i) :
    letI := ratFuncAlgebraGroundField (k := k) L.T; letI := ratFuncAlgebraFunctionField (K := K) L.T
    haveI := isScalarTower_groundField_functionField_ratFunc (k := k) (K := K) L.T; haveI := isScalarTower_groundField_ratFunc (k := k) L.T; haveI := isScalarTower_functionField_ratFunc (K := K) L.T
    IsCubeFrame L.X.F 1 (RatFunc.X : RatFunc L.T) (exists_next hOC hsc L).choose.F := by
  letI := ratFuncAlgebraGroundField (k := k) L.T; letI := ratFuncAlgebraFunctionField (K := K) L.T
  haveI := isScalarTower_groundField_functionField_ratFunc (k := k) (K := K) L.T; haveI := isScalarTower_groundField_ratFunc (k := k) L.T; haveI := isScalarTower_functionField_ratFunc (K := K) L.T
  exact isCubeOf_of_eq_cube hCO hVa hBa B.F L.X _ 1 _ one_pos RatFunc.transcendental_X RatFunc.adjoin_X
    (exists_next hOC hsc L).choose_spec.1 (exists_next hOC hsc L).choose_spec.2
end

theorem existsCubeTower_of_overCube {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}
    (hB : FrobeniusLiftBase Λ p κ red s t φ) (hFN : FiniteNormalization Λ) (hOC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.CubeIsFrameOverBase Λ t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.ExistsCubeTower Λ p t := by
  haveI := hB.isNoetherianRing_of_frobeniusLiftBase; haveI := hB.isDomain; haveI := hB.charZero
  intro K _ _ _ B hok
  have hsc : BoundaryContainsParameters B.F t := hok.2.1
  have hCO := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.toricExtensionDominatesUnique Λ hB
  have hVa := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB
  have hBa := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB
  exact ⟨{
    Kf := fun i => (tower hFN hOC B hsc i).T
    instField := fun i => inferInstance
    instAlgebraBaseRing := fun i => inferInstance
    instAlgebraFunctionField := fun i => inferInstance
    tow := fun i => inferInstance
    instAlgebraSucc := fun i => (show Algebra (tower hFN hOC B hsc i).T (RatFunc (tower hFN hOC B hsc i).T) from inferInstance)
    towk := fun i => isScalarTower_groundField_ratFunc (k := Λ) (tower hFN hOC B hsc i).T
    towK := fun i => isScalarTower_functionField_ratFunc (K := K) (tower hFN hOC B hsc i).T
    X' := fun i => (tower hFN hOC B hsc i).X
    μ := fun i => (RatFunc.X : RatFunc (tower hFN hOC B hsc i).T)
    v_last := fun i =>
      (congrFun (exists_next hOC hsc (tower hFN hOC B hsc i)).choose_spec.2 (Fin.last i)).trans (Fin.snoc_last _ _)
    v_cast := fun i l =>
      (congrFun (exists_next hOC hsc (tower hFN hOC B hsc i)).choose_spec.2 l.castSucc).trans (Fin.snoc_castSucc _ _ _)
    isCube := fun i => (exists_next hOC hsc (tower hFN hOC B hsc i)).choose_spec.1
    isCubeOf := fun i => isCubeOf_next hCO hVa hBa hOC hsc (tower hFN hOC B hsc i)
    base_bij := ⟨(algebraMap K K).injective, fun x => ⟨x, rfl⟩⟩
    base_X := by
      show (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTowerFrames.levelZeroFrameOverBase hFN B).F.X = (fun A => mapToExtensionField (K' := K) A) '' B.F.X
      have : (fun A : Subalgebra Λ K => mapToExtensionField (K' := K) A) = id := funext mapToExtensionField_self
      rw [this, Set.image_id]; rfl }⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower
