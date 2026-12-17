import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.NormConstancyOnUnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.SchwarzStepBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltIdealNormBounds end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltIdealNormBounds

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.StablePrincipalization
universe u

namespace BoundaryPointsOfOpenSubspace
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltIdealNormBounds
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ}

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryPointsOfOpenSubspace.seminorm_nonneg (P : UntiltPoint Vp Λ K t) (f : K) : 0 ≤ P.seminorm f := by
  unfold UntiltPoint.seminorm
  split_ifs <;> simp

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryPointsOfOpenSubspace.untiltIdealNorm_nonneg (W : PointSpace Λ K) (J : IdealSheaf Λ K) (P : UntiltPoint Vp Λ K t) :
    0 ≤ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm W J P := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  apply Real.sSup_nonneg
  rintro x ⟨R, -, -, f, -, rfl⟩
  exact seminorm_nonneg P f

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryPointsOfOpenSubspace.untiltIdealNorm_le_one (V : PointSpace Λ K) (J : IdealSheaf Λ K) (hsub : ∀ R ∈ V, J R ⊆ R) (P : UntiltPoint Vp Λ K t) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V J P ≤ 1 := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm
  apply Real.sSup_le _ zero_le_one
  rintro x ⟨R, hR, hc, f, hf, rfl⟩
  exact (hc.2 f (hsub R hR hf)).1

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryPointsOfOpenSubspace.isCenter_of_dominates {P : UntiltPoint Vp Λ K t} {R R₀ : Subalgebra Λ K} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R)
    (hd : Dominates R R₀) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R₀ := by
  refine ⟨le_trans hd.1 hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1, ?_⟩⟩
  have h := (hc.2 f (hd.1 hf)).2
  constructor
  · intro hlt hU
    exact h.1 hlt ⟨hd.1 hU.1, hU.2.1, hd.1 hU.2.2⟩
  · intro hn
    exact h.2 (hd.2 ⟨hf, hn⟩).2

lemma _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryPointsOfOpenSubspace.mem_boundaryPoints_of_isOpenSubspace_normalizedBlowup {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {V V' : PointSpace Λ K} {I : IdealSheaf Λ K}
    (hV' : IsOpenSubspace V' (normalizedBlowup V I))
    {P : UntiltPoint Vp Λ K t} (hP : P ∈ boundaryPoints (Vp := Vp) F V') : P ∈ boundaryPoints (Vp := Vp) F V := by
  obtain ⟨⟨h1, h2, ⟨R, hR, hc⟩, h4⟩, h5⟩ := hP
  obtain ⟨R₀, hR₀, -, -, -, -, -, -, hd⟩ := hV'.1 hR
  exact ⟨⟨h1, h2, ⟨R₀, hR₀, isCenter_of_dominates hc hd⟩, h4⟩, h5⟩

end BoundaryPointsOfOpenSubspace

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryPointsOfOpenSubspace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.UntiltIdealNormBounds in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.schwarzBoundForTowerLevel_of_normConstOnUnitBall {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
    {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (om : UntiltPointRel Vp Λ K t) (eqv : PointSpace Λ K → Prop)
    (hMemOwnClosedRadiusBall : MemOwnClosedRadiusBall (Vp := Vp) t F eqv) (hTR : ExistsTubePointSameAdmissibleNormsOnBlowup t F om eqv) (hPC : NormConstOnUnitBallOfPrincipal t F om eqv)
    (hSchwarzLemma : SchwarzLemmaOnRadiusBall (Vp := Vp) t F eqv) : SchwarzBoundForTowerLevel F om eqv := by
  intro hAC V V' T I₀ I J r₀ D hW hI₀ hTS P hP hPr
  obtain ⟨hIst, hV'o, -, hsnc, hD, hJst, hJeq⟩ := hTS
  have hVopen : ∀ R ∈ V, ∃ Ch : Subalgebra Λ K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart Ch ∧ R ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec Ch ∧
      Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec Ch ⊆ V := by
    obtain ⟨W, -, hVW⟩ := hW.1
    exact hVW.2
  have hsub : ∀ R ∈ V, I₀ R ⊆ R := apply_subset_of_isCoherentIdeal V I₀ hI₀.1 hVopen
  have hPV : P ∈ boundaryPoints (Vp := Vp) F V := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryPointsOfOpenSubspace.mem_boundaryPoints_of_isOpenSubspace_normalizedBlowup F hV'o hP
  have hbdd : ∀ X : UntiltPoint Vp Λ K t → Prop,
      BddAbove {x | ∃ Q, X Q ∧ x = Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm V I₀ Q} := by
    intro X
    refine ⟨1, ?_⟩
    rintro x ⟨Q, -, rfl⟩
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryPointsOfOpenSubspace.untiltIdealNorm_le_one V I₀ hsub Q
  have hnn : ∀ Q : UntiltPoint Vp Λ K t, 0 ≤ ballSupNorm F V T I₀ Q := by
    intro Q
    unfold ballSupNorm
    apply Real.sSup_nonneg
    rintro x ⟨Q', -, rfl⟩
    exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryPointsOfOpenSubspace.untiltIdealNorm_nonneg _ _ _
  refine ⟨?_, ?_⟩
  · intro Q hQ
    obtain ⟨Q', hQ'pts, hQ'D, hQ'eq⟩ := hTR hAC V V' T I r₀ hW hIst hV'o hsnc P hP Q hQ
    rw [← hQ'eq I₀ hI₀]
    have hQ'V : Q' ∈ boundaryPoints (Vp := Vp) F V := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryPointsOfOpenSubspace.mem_boundaryPoints_of_isOpenSubspace_normalizedBlowup F hV'o hQ'pts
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
  · unfold ballSupNorm
    apply Real.sSup_le
    · rintro x ⟨Q, hQ, rfl⟩
      exact hSchwarzLemma hAC V T I₀ r₀ hW hI₀ P hPV Q hQ
    · exact le_max_of_le_left (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls.BoundaryPointsOfOpenSubspace.untiltIdealNorm_nonneg _ _ _)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
