import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TorusTowerHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.TowerTopIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SchwarzBoundForTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ClosedRadiusBall
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.ShadowPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.RadiusHypothesisPersistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.GaussPointHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.FiniteNormalizationOfAdicComplete
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.SelfLiftOfZariskiChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialChartFactorization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth


namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.TorusTowerGrowth
universe u

namespace BallSupremumBound
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {eqv : PointSpace Λ K → Prop}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSupremumBound.untiltIdealNorm_boundaryIdeal_eq_pow_at_center (hP : ValuativePointProperties Λ) (hM : ModelProperties Λ) {V : PointSpace Λ K} {T : IdealSheaf Λ K} {r₀ : ℕ} (hw : WindowHypotheses (p := p) F eqv V T r₀)
    (hVv : IsNormalVariety V) {X : UntiltPoint Vp Λ K t} {R : Subalgebra Λ K} (hR : R ∈ V) (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X R) {m : K}
    (hmR : m ∈ R) (em : T R = spanIn R {m}) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π X = X.seminorm m ^ r₀ ∧ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V T X = X.seminorm m := by
  have hO : X.LiesOver (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) X) := ⟨rfl, fun _ => rfl⟩
  have wc := (GaussPoint.isCenter_iff_isCenteredAt hO).1 hc
  have hπ := hw.2.2.2.2.2.2.1 R hR m em
  have e2 : ∀ f, (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) X).v f = X.seminorm f := fun _ => rfl
  constructor
  · rw [GaussPoint.untiltIdealNorm_eq_idealNorm hO, ← hP.norm_pull F.var hVv (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hw) F.idl ⟨R, hR, wc⟩]
    obtain ⟨⟨g, hg, e⟩, -⟩ := hP.norm hVv hR wc (Set.finite_singleton (m ^ r₀)) (Set.singleton_nonempty _)
      (Set.singleton_subset_iff.2 (pow_mem hmR r₀)) hπ
    rw [Set.mem_singleton_iff.1 hg] at e; rw [e, WindowHypotheses.toFun_pow _ (wc.1 hmR) r₀, e2]
  · rw [GaussPoint.untiltIdealNorm_eq_idealNorm hO]
    obtain ⟨⟨g, hg, e⟩, -⟩ := hP.norm hVv hR wc (Set.finite_singleton m) (Set.singleton_nonempty m)
      (Set.singleton_subset_iff.2 hmR) em
    rw [Set.mem_singleton_iff.1 hg] at e; rw [e, e2]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSupremumBound.untiltIdealNorm_pullback_idealAdd_idealPow (hP : ValuativePointProperties Λ) {M : ℕ} {V : PointSpace Λ K} (hVv : IsNormalVariety V) (hVX : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LiesOver V F.X) {If : IdealSheaf Λ K}
    (hIf : IsCoherentIdeal F.X If) (hpow : IsCoherentIdeal F.X (idealPow F.π M)) (hadd : IsCoherentIdeal F.X (idealAdd If (idealPow F.π M)))
    {X : UntiltPoint Vp Λ K t} (hc : ∃ R ∈ V, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter X R) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V (pullback F.X (idealAdd If (idealPow F.π M))) X = max (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X If X) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π X ^ M) := by
  rw [WindowHypotheses.untiltIdealNorm_pullback hP F.var hVv hVX hadd X hc]
  obtain ⟨R, hR, hcR⟩ := hc
  obtain ⟨R', hR', hd⟩ := hVX R hR
  have hO : X.LiesOver (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPointSubalgebra.toLocalSeminorm (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued Vp) X) := ⟨rfl, fun _ => rfl⟩
  have wc := (GaussPoint.isCenter_iff_isCenteredAt hO).1 (BoundaryPointsOfOpenSubspace.isCenter_of_dominates hcR hd)
  rw [GaussPoint.untiltIdealNorm_eq_idealNorm hO, GaussPoint.untiltIdealNorm_eq_idealNorm hO, GaussPoint.untiltIdealNorm_eq_idealNorm hO, (hP.norm_ops F.var hIf hpow ⟨R', hR', wc⟩).2.1,
    (hP.norm_ops F.var F.idl F.idl ⟨R', hR', wc⟩).2.2.1 M]

end
end BallSupremumBound

namespace BallSupremumBound
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution 
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryPointsOfOpenSubspace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltIdealNormBounds in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BallSupremumBound.untiltIdealNorm_le_ballSupNorm_of_inUnitBall {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
    {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t) (eqv : PointSpace Λ K → Prop)
    (hMemOwnClosedRadiusBall : MemOwnClosedRadiusBall (Vp := Vp) t F eqv) (hTR : ExistsTubePointSameAdmissibleNormsOnBlowup t F om eqv) (hPC : NormConstOnUnitBallOfPrincipal t F om eqv)
    (hAC : MonicPolynomialsHaveRoots Vp) (V V' : PointSpace Λ K) (T I₀ I J : IdealSheaf Λ K) (r₀ D : ℕ) (hW : WindowHypotheses (p := p) F eqv V T r₀)
    (hI₀ : F.IsAdmissibleIdeal V I₀) (hTS : IsTowerLevel F om V V' T I₀ I J D) (P : UntiltPoint Vp Λ K t) (hP : P ∈ boundaryPoints (Vp := Vp) (t := t) F V')
    (hPr : ∀ R ∈ V', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R → IsPrincipalAt (pullback V J) R) (Q : UntiltPoint Vp Λ K t) (hQ : InUnitBall (frameBoundaryIdeal F) V' P Q) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V I₀ Q ≤ ballSupNorm F V T I₀ P := by
  obtain ⟨hIst, hV'o, -, hsnc, hD, hJst, hJeq⟩ := hTS
  have hVopen : ∀ R ∈ V, ∃ Ch : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ch ∧ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec Ch ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec Ch ⊆ V := by
    obtain ⟨W, -, hVW⟩ := hW.1
    exact hVW.2
  have hsub : ∀ R ∈ V, I₀ R ⊆ R := apply_subset_of_isCoherentIdeal V I₀ hI₀.1 hVopen
  have hPV : P ∈ boundaryPoints (Vp := Vp) (t := t) F V := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryPointsOfOpenSubspace.mem_boundaryPoints_of_isOpenSubspace_normalizedBlowup F hV'o hP
  have hbdd : ∀ X : UntiltPoint Vp Λ K t → Prop, BddAbove {t | ∃ Q, X Q ∧ t = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V I₀ Q} := by
    intro X
    refine ⟨1, ?_⟩
    rintro t ⟨Q, -, rfl⟩
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryPointsOfOpenSubspace.untiltIdealNorm_le_one V I₀ hsub Q
  have hnn : ∀ Q : UntiltPoint Vp Λ K t, 0 ≤ ballSupNorm F V T I₀ Q := by
    intro Q
    unfold ballSupNorm
    apply Real.sSup_nonneg
    rintro t ⟨Q', -, rfl⟩
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryPointsOfOpenSubspace.untiltIdealNorm_nonneg _ _ _
  obtain ⟨Q', hQ'pts, hQ'D, hQ'eq⟩ := hTR hAC V V' T I r₀ hW hIst hV'o hsnc P hP Q hQ
  rw [← hQ'eq I₀ hI₀]
  have hQ'V : Q' ∈ boundaryPoints (Vp := Vp) (t := t) F V := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryPointsOfOpenSubspace.mem_boundaryPoints_of_isOpenSubspace_normalizedBlowup F hV'o hQ'pts
  have h1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V I₀ Q' ≤ ballSupNorm F V T I₀ Q' := by
    unfold ballSupNorm
    exact le_csSup (hbdd _) ⟨Q', hMemOwnClosedRadiusBall hAC V T r₀ hW Q' hQ'V, rfl⟩
  have hJQ : F.IsAdmissibleIdeal V J := ⟨hJst.1, hJst.2.1, hJst.2.2.1⟩
  have h2 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J Q' = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J P :=
    hPC hAC V V' T I J r₀ hW hIst hV'o hsnc hJQ P hP hPr Q' hQ'pts hQ'D
  have h3 : ballSupNorm F V T I₀ Q' ^ D = ballSupNorm F V T I₀ P ^ D := by
    rw [← hJeq Q' hQ'V, ← hJeq P hPV, h2]
  have h4 : ballSupNorm F V T I₀ Q' = ballSupNorm F V T I₀ P :=
    (pow_left_inj₀ (hnn Q') (hnn P) (by omega)).1 h3
  linarith
end BallSupremumBound

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.supNextLevelLeMax_of_monomialEqProdChartCoordMulUnit (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]
    [CharP κ p] (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)
    (hCM : MonomialEqProdChartCoordMulUnit Λ p κ red s t φ) (hZ : ExistsZariskiChartAt Λ) : SupNextLevelLeMax Λ p κ red s t φ := by
  intro K _ _ _ j F O _ _ _ Vp hOP hAC V I J D T If r₀ M L tw i hi P hP hpr
  have hBW : FrobeniusLiftBase Λ p κ red s t φ := hOP.1
  have hFN : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FiniteNormalization Λ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ConsOneMulXNormalization.finiteNormalization_of_frobeniusLiftBase p κ Λ red e m s t φ hBW
  have hB := BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hBW
  have hV := BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hBW
  have hI := BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hBW
  have hN := BlowupFoundationsOfFrobeniusLift.normalizedBlowupProperties Λ hBW hFN
  have hM := BlowupFoundationsOfFrobeniusLift.modelProperties Λ hBW hFN
  have hPt := BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hBW
  have hNV := BlowupFoundationsOfFrobeniusLift.normalizedBlowupIsVariety Λ hBW hFN
  have hSL : ExistsChartLiftAtCenter Λ p κ red s t φ Vp F := existsChartLiftAtCenter_of_existsZariskiChartAt hZ Vp F
  have hδ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.DimAddPDegreeDescendsOnModels p F := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.dimAddPDegreeDescendsAllFrames_of_finiteNormalization Λ p κ red s t φ hFN hBW K j F hOP.2.2.1
  obtain ⟨hw0, hIf, hInv, -, hT⟩ := tw
  have hst : ∀ k < i + 1, ∀ R ∈ V (k + 1), ∃ R₀ ∈ V k, Dominates R R₀ := by
    intro k hk R hR
    obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := (hT k (by omega)).2.1.1 hR
    exact ⟨R₀, hR₀, hd⟩
  have hPc : ∀ k ≤ i + 1, ∃ R ∈ V k, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R := WindowHypotheses.exists_isCenter_of_le_of_dominates hst P (i + 1) le_rfl hP.1.2.2.1
  have hPz : ∀ k ≤ i + 1, P ∈ boundaryPoints (Vp := Vp) (t := t) F (V k) := fun k hk =>
    ⟨⟨hP.1.1, hP.1.2.1, hPc k hk, hP.1.2.2.2⟩, hP.2⟩
  have hne : ∀ k ≤ i + 1, (V k).Nonempty := fun k hk => by
    obtain ⟨R, hR, -⟩ := hPc k hk; exact ⟨R, hR⟩
  have hov := WindowHypotheses.liesOver_zero hst
  have hV0 : IsNormalVariety (V 0) := WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hw0 (hne 0 (Nat.zero_le _))
  have hTidl : IsCoherentIdeal (V 0) T := hw0.2.2.2.2.2.1.1
  have h1 := radiusHypothesisPersists_of_chartAxioms F (fun _ _ : UntiltPoint Vp Λ K t => False) (fun _ : PointSpace Λ K => True) hB hV hI hN hM hδ
  have hEK : EquivarianceIsPreserved F (fun _ _ : UntiltPoint Vp Λ K t => False) (fun _ : PointSpace Λ K => True) :=
    fun _ _ _ _ _ _ _ _ _ => trivial
  have hW : ∀ k ≤ i + 1, WindowHypotheses (p := p) F (fun _ => True) (V k) (pullback (V 0) T) r₀ := by
    intro k
    induction k with
    | zero => intro _; exact WindowHypotheses.windowHypotheses_congr F (fun R hR => (hI.pull_self hV0 hTidl hR).symm) hw0
    | succ k ih =>
      intro hk
      have hwk := ih (by omega)
      have hVk : IsNormalVariety (V k) := WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM hwk (hne k (by omega))
      have hts := hT k (by omega)
      have h := h1 hAC hEK (V k) (V (k + 1)) (pullback (V 0) T) (I k) r₀ hwk (Or.inl ⟨hts.1, hts.2.1⟩)
        hts.2.2.1 hts.2.2.2.1
      exact WindowHypotheses.windowHypotheses_congr F (fun R hR => hI.pull_pull hV0 hVk (hov k (by omega))
        (WindowHypotheses.isLocalSubalgebra_of_isOpenSubspace hts.2.1 hR) (hst k (by omega) R hR)) h
  have hVar : ∀ k ≤ i + 1, IsNormalVariety (V k) := fun k hk => WindowHypotheses.isNormalVariety_of_windowHypotheses F hV hM (hW k hk) (hne k hk)
  have hopen : IsOpenSubspace F.X F.X := GaussPointExistence.isOpenSubspace_self F.var
  have hπq : F.IsAdmissibleIdeal F.X F.π := (hM.self F).2
  have hpowq : F.IsAdmissibleIdeal F.X (idealPow F.π M) := (hM.qops (hM.self F).1 hopen hπq hπq).2.2.1 M
  have hadd : IsCoherentIdeal F.X (idealAdd If (idealPow F.π M)) := (hI.ops hIf hpowq.1).2.1
  have hcos : IsCosupportedIn F.X (idealAdd If (idealPow F.π M)) F.π := by
    have h := (hI.ops_cos hopen hpowq.1 hIf hpowq.2.2).2.2.1
    intro R hR
    have h' := h R hR
    rwa [hI.pull_self F.var F.idl hR] at h'
  have hinvX : F.G.IsHomogeneousIdeal F.X (idealAdd If (idealPow F.π M)) := (hI.ops_inv hIf hInv hpowq.2.1).2.1
  have hVi := hW i (by omega)
  have hQ0 : F.IsAdmissibleIdeal (V i) (pullback F.X (idealAdd If (idealPow F.π M))) := by
    obtain ⟨Wm, -, hVW⟩ := hVi.1
    obtain ⟨a, b, c⟩ := hI.pull_idl F.var ⟨subset_rfl, hVW.2⟩ (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hVi) hadd
    exact ⟨a, c F.G F.inv hVi.2.2.1 hinvX, b F.π hcos⟩
  have hMemOwnClosedRadiusBall := memOwnClosedRadiusBall_of_existsChartLiftAtCenter (Vp := Vp) hBW F hOP.2.1 hOP.2.2.1 hSL (fun _ : PointSpace Λ K => True)
  have hTR := existsTubePointSameAdmissibleNormsOnBlowup_of_properties (Vp := Vp) t F (fun _ _ : UntiltPoint Vp Λ K t => False) (fun _ : PointSpace Λ K => True) hV hPt hM hN
  have hPC := normConstOnUnitBallOfPrincipal_of_normalizedBlowupIsVariety (Vp := Vp) F (fun _ _ : UntiltPoint Vp Λ K t => False) (fun _ : PointSpace Λ K => True) hNV
  have hUntiltNormPullback : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V i) (pullback (V 0) T) P = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P :=
    WindowHypotheses.untiltIdealNorm_pullback hPt hV0 (hVar i (by omega)) (hov i (by omega)) hTidl P (hPc i (by omega))
  have ht0 : 0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P := WindowHypotheses.untiltIdealNorm_nonneg _ _ _
  have hg : IsCoherentIdeal (V 0) (pullback F.X If) := by
    obtain ⟨Wm, -, hVW⟩ := hw0.1
    exact (hI.pull_idl F.var ⟨subset_rfl, hVW.2⟩ (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hw0) hIf).1
  have hgle : ∀ Q : UntiltPoint Vp Λ K t, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) (pullback F.X If) Q ≤ 1 := TowerLevelBound.untiltIdealNorm_le_one hPt hV0 hg
  have hgX : ∀ Q : UntiltPoint Vp Λ K t, (∃ R ∈ V 0, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R) →
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) (pullback F.X If) Q = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X If Q := fun Q hc =>
    WindowHypotheses.untiltIdealNorm_pullback hPt F.var hV0 (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hw0) hIf Q hc
  have hsupT : ballSupNorm F (V i) (pullback (V 0) T) (pullback F.X (idealAdd If (idealPow F.π M))) P ≤
      max (supIdealNormOnBall F (V i) (V 0) (pullback F.X If) P (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P) false) (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm (V 0) T P ^ (r₀ * M)) := by
    unfold ballSupNorm
    apply Real.sSup_le _ (le_max_of_le_right (pow_nonneg ht0 _))
    rintro s ⟨Q₂, hQ2, rfl⟩
    obtain ⟨R, hR, hS, -, hmono⟩ :=
      closedRadiusBallSubsetUnitBall_of_frobeniusLiftBase hBW hCM F (fun _ => True) hAC (V i) (pullback (V 0) T) r₀ hVi P (hPz i (by omega)) Q₂ hQ2
    obtain ⟨m, hmM, em⟩ := hVi.2.2.2.2.2.1.2.2 R hR
    obtain ⟨b, -, hbP, hbQ⟩ := hmono m hmM (hS.1.1 hmM.1) (hS.2.1.1 hmM.1)
    have eQ := UntiltFieldNorm.seminorm_eq_of_untiltFieldNorm_sub_lt (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) _ hbQ
    have eP := UntiltFieldNorm.seminorm_eq_of_untiltFieldNorm_sub_lt (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.GaussNormBallPoints.untiltFieldIsValued Vp) (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp) _ hbP
    obtain ⟨hπQ, -⟩ := BallSupremumBound.untiltIdealNorm_boundaryIdeal_eq_pow_at_center F hPt hM hVi (hVar i (by omega)) hR hS.2.1 hmM.1 em
    obtain ⟨-, hTP⟩ := BallSupremumBound.untiltIdealNorm_boundaryIdeal_eq_pow_at_center F hPt hM hVi (hVar i (by omega)) hR hS.1 hmM.1 em
    have hcQ : ∃ R ∈ V i, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q₂ R := ⟨R, hR, hS.2.1⟩
    rw [BallSupremumBound.untiltIdealNorm_pullback_idealAdd_idealPow F hPt (hVar i (by omega)) (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hVi) hIf hpowq.1 hadd hcQ, hπQ, eQ, ← eP,
      ← hTP, hUntiltNormPullback, ← pow_mul]
    apply max_le_max _ le_rfl
    have hc0 := WindowHypotheses.exists_isCenter_of_le_of_dominates hst Q₂ i (by omega) hcQ 0 (Nat.zero_le _)
    rw [← hgX Q₂ hc0]
    unfold supIdealNormOnBall
    apply le_csSup ⟨1, by rintro x ⟨Q, -, rfl⟩; exact hgle Q⟩
    rw [hUntiltNormPullback] at hQ2
    exact ⟨Q₂, hQ2, rfl⟩
  unfold supIdealNormOnBall
  apply Real.sSup_le _ (le_max_of_le_right (pow_nonneg ht0 _))
  rintro s ⟨Q, hQ, rfl⟩
  obtain ⟨c, jj, jj', τ, τ', hjP, hjQ, hsc, hd⟩ := hQ
  have hd' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartDistance Vp c.C jj jj' < 1 := by simpa using hd
  have hQD : InUnitBall (frameBoundaryIdeal F) (V (i + 1)) P Q := inUnitBall_of_chartDistance_lt_one hBW hCM hAC c hjP hjQ hsc hd'
  have hcQ : ∃ R ∈ V (i + 1), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter Q R := by
    obtain ⟨R, hR, hS, -⟩ := hQD; exact ⟨R, hR, hS.2.1⟩
  have hc := WindowHypotheses.exists_isCenter_of_le_of_dominates hst Q (i + 1) le_rfl hcQ
  have ha := BallSupremumBound.untiltIdealNorm_le_ballSupNorm_of_inUnitBall F _ _ hMemOwnClosedRadiusBall hTR hPC hAC (V i) (V (i + 1)) (pullback (V 0) T) _ (I i) (J i) r₀ (D i) hVi hQ0
    (hT i hi) P hP hpr Q hQD
  rw [BallSupremumBound.untiltIdealNorm_pullback_idealAdd_idealPow F hPt (hVar i (by omega)) (WindowHypotheses.liesOver_space_of_windowHypotheses F hM hVi) hIf hpowq.1 hadd (hc i (by omega))] at ha
  rw [hgX Q (hc 0 (Nat.zero_le _))]
  exact (le_max_left _ _).trans (ha.trans hsupT)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
