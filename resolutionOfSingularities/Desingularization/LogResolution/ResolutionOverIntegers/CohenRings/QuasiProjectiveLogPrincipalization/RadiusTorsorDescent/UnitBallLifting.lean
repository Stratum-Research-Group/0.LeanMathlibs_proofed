import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BaseChangedToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.LocallyToricLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.LocallyToricChartPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.TraceDomination
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.FrobeniusLiftBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.LogBlowupLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.TorusFrames.RadiusTorsorEquivariance
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.NormalizedBlowupToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.TranscendentalTowerStep
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.BoundaryVarietyAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.WittVectorDVR
import Desingularization.LogResolution.ResolutionOverIntegers.WittVectorBase.WittVectorDVR.ResidueFieldCardinality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.EquivariantMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.UnitBallOfLogBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.RadiusTorsorProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BaseGermConditions
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.CubeTower
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableModelOverTower
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PositivePart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialDegreeIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.NormSphereCompactness
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StableBlowupDefs
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.ToricExtensionAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.MonomialOnTorsorResolution
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.TeichmullerRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BoundaryVarietyDefiningForms
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.StableBlowupWindow
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.UnitBallUnderRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.UniformNearness
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.CongruenceOfNearPoints
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.FinitenessOfLocalToricForm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.BaseInvertibleBoundary
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.BlowupTowers.CommonNonzeroTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.ModelSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.UntiltSeminorms.ToricExtensionFoundations
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocalToricForm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LogBlowupToricForm
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']
variable {mm : ℕ} {tt : Fin mm → Λ}
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}

theorem exists_finset_v_lt_one_pull_subset_spanIn {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {P : UntiltPoint Vp Λ K tt} (h1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P < 1)
    {R' : Subalgebra Λ K} (hc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R') (hg : ∃ g, pullback F.X F.π R' = spanIn R' {g}) :
    ∃ T : Finset K, (∀ x ∈ T, x ∈ R' ∧ P.seminorm x < 1) ∧ pullback F.X F.π R' ⊆ spanIn R' ↑T := by
  obtain ⟨g, hg⟩ := hg
  have hsub : ∀ R ∈ F.X, F.π R ⊆ R := fun R hR x hx => by
    obtain ⟨s, -, -, hs, hX⟩ := F.var.1
    have hR' := hR
    rw [hX] at hR'
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
    obtain ⟨S, -, hSA, -, hS⟩ := F.idl A (hs A hA) (fun y hy => by rw [hX]; exact Set.mem_iUnion₂.2 ⟨A, hA, hy⟩)
    rw [hS R hRA] at hx
    obtain ⟨q, -, rfl⟩ := hRA
    have hle : Submodule.span (localizationAt A q) S ≤ Submodule.span (localizationAt A q) {(1 : K)} :=
      Submodule.span_le.2 fun y hy => Submodule.mem_span_singleton.2
        ⟨⟨y, Algebra.subset_adjoin (Or.inl (hSA hy))⟩, by simp [Subalgebra.smul_def]⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 (hle hx)
    simpa [Subalgebra.smul_def] using a.2
  have hS : {f | ∃ R ∈ F.X, Dominates R' R ∧ f ∈ F.π R} ⊆ (R' : Set K) := by
    rintro f ⟨R, hR, hd, hf⟩; exact hd.1 (hsub R hR hf)
  have hgm : g ∈ pullback F.X F.π R' := by rw [hg]; exact Submodule.subset_span rfl
  have hbd : BddAbove {r | ∃ R ∈ F.X, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R ∧ ∃ f ∈ F.π R, r = P.seminorm f} :=
    ⟨1, by rintro r ⟨R, hR, hc, f, hf, rfl⟩; exact (hc.2 f (hsub R hR hf)).1⟩
  have hv : P.seminorm g ≤ max 0 (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltIdealNorm F.X F.π P) :=
    OrderReductionOnBalls.BallSeminorm.seminorm_le_of_mem_spanIn hc hS (le_max_left _ _) (by
      rintro f ⟨R, hR, hd, hf⟩
      exact le_max_of_le_right (le_csSup hbd ⟨R, hR, OrderReductionOnBalls.BallSeminorm.isCenter_of_dominates hc hd, f, hf, rfl⟩)) hgm
  have hgR : g ∈ R' := by
    have hle : Submodule.span R' {f | ∃ R ∈ F.X, Dominates R' R ∧ f ∈ F.π R} ≤ Submodule.span R' {(1 : K)} :=
      Submodule.span_le.2 fun y hy => Submodule.mem_span_singleton.2 ⟨⟨y, hS hy⟩, by simp [Subalgebra.smul_def]⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (hle hgm)
    rw [← ha]; simpa [Subalgebra.smul_def] using a.2
  refine ⟨{g}, fun x hx => ?_, by rw [hg, Finset.coe_singleton]⟩
  rw [Finset.mem_singleton.1 hx]
  exact ⟨hgR, lt_of_le_of_lt hv (max_lt one_pos h1)⟩

theorem sim_of_mem_mono_of_ball {π : IdealSheaf Λ K} {R : Subalgebra Λ K} {P Q : UntiltPoint Vp Λ K tt} (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.InIntrinsicUnitBall π R P Q) :
    ∀ m ∈ boundaryMonoid π R, OrderReductionOnBalls.BallSeminorm.HaveCommonNonzeroTilt P Q m := fun m hm => by
  obtain ⟨c, hc, s1, s2⟩ := h.2.2 m hm (h.1.1.1 hm.1) (h.1.2.1.1 hm.1)
  exact ⟨c, hc, ⟨_, by exact_mod_cast s1⟩, ⟨_, by exact_mod_cast s2⟩⟩

theorem inUnitBall_of_untiltRestrictsTo_of_nearAt (hAC : MonicPolynomialsHaveRoots Vp) (ι : K →ₐ[Λ] K') {P Q : UntiltPoint Vp Λ K' tt} {P₁ Q₁ : UntiltPoint Vp Λ K tt}
    (hr1 : OrderReductionOnBalls.UntiltRestrictsTo ι P P₁) (hr2 : OrderReductionOnBalls.UntiltRestrictsTo ι Q Q₁) {z : Subalgebra Λ K} {π₁ : IdealSheaf Λ K}
    (hs : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.HasSameGeometricCenter P₁ Q₁ z) (hn : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.NearAt π₁ z P₁ Q₁)
    (hmono : ∀ m ∈ boundaryMonoid π₁ z, OrderReductionOnBalls.BallSeminorm.HaveCommonNonzeroTilt P₁ Q₁ m) {g₀ : K'} (hg₀ : OrderReductionOnBalls.BallSeminorm.HaveCommonNonzeroTilt P Q g₀)
    {W : PointSpace Λ K'} {R' : Subalgebra Λ K'} (hR' : R' ∈ W) (hc' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P R') {π' : IdealSheaf Λ K'}
    (hpt : ∃ A, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R' ∈ spec A)
    (hT : ∃ T : Finset K', (∀ x ∈ T, x ∈ R' ∧ P.seminorm x < 1) ∧ π' R' ⊆ spanIn R' ↑T)
    (hLoc : ∀ W' : Subalgebra Λ K', (∀ x, x ∈ W' ∨ x⁻¹ ∈ W') → Dominates W' R' → Dominates (W'.comap ι) z →
      Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.IsLocalToricForm (z.map ι) (ι '' boundaryMonoid π₁ z ∪ {g₀}) π' R') : InUnitBall π' W P Q := by
  obtain ⟨W', hW', hd, hdz⟩ := JacobianCriterion.SncLeaves.LocalToricForm.exists_valuation_dominates_isCenter_of_untiltRestrictsTo ι hr1
  have hL := hLoc W' hW' (hd R' hc') (hdz z hs.1)
  obtain ⟨A, hA, hRA⟩ := hpt
  refine JacobianCriterion.SncLeaves.LocalToricForm.inUnitBall_of_untiltRestrictsTo hAC ι hr1 hr2 hs hmono hg₀ hR' hc' hLoc
    (JacobianCriterion.SncLeaves.LocalToricForm.uniformNearness Vp tt K' hAC P Q _ R' _ π' ?_ ?_ hc' hL (JacobianCriterion.SncLeaves.LocalToricForm.exists_congAt_map_of_nearAt_sameGeomCenter ι hr1 hr2 hs hn)
      (JacobianCriterion.SncLeaves.LocalToricForm.FiniteLocalization.finiteToricLocalForm_of_mem_spec_isChart hL hA hRA).2 hT)
  · intro f hf
    obtain ⟨g, hg, rfl⟩ := Subalgebra.mem_map.1 hf
    exact JacobianCriterion.SncLeaves.LocalToricForm.isResidueCompatibleAt_map ι hr1 hr2 (JacobianCriterion.SncLeaves.LocalToricForm.isResidueCompatibleAt_of_sameGeometricCenter hs hg)
  · rintro g (⟨g', hg', rfl⟩ | hg)
    · obtain ⟨b, hb, s1, s2⟩ := hmono g' hg'
      exact ⟨b, hb, JacobianCriterion.SncLeaves.LocalToricForm.isCloseToTeichmuller_map ι hr1 s1, JacobianCriterion.SncLeaves.LocalToricForm.isCloseToTeichmuller_map ι hr2 s2⟩
    · rw [Set.mem_singleton_iff] at hg; rw [hg]; exact hg₀

theorem inUnitD_logBlowup_of_isSnc [FaithfulSMul Λ K] (hT : LocalToricFormOfNormalizedBlowupChart Λ tt) (hAC : MonicPolynomialsHaveRoots Vp) {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) (hsc : BoundaryContainsParameters F tt)
    (A A' : PointSpace Λ K) (m : IdealSheaf Λ K) (hW : ∃ W, F.IsBlowupModel W ∧ IsOpenSubspace A W)
    (hsnc : ∀ R ∈ A, IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) R) (hmono : ∀ R ∈ A, IsMonomialIdealAt (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) m R)
    (hA' : IsOpenSubspace A' (normalizedBlowup A m)) (hsnc' : ∀ R ∈ A', IsStrictNormalCrossingsPrincipal (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) R) (P Q : UntiltPoint Vp Λ K tt)
    (hP : P ∈ boundaryPoints (Vp := Vp) (t := tt) F A') (hD : InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) A P Q) :
    InUnitBall (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) A' P Q := by
  obtain ⟨R₀, hR₀, hU⟩ := hD
  have hmo := sim_of_mem_mono_of_ball hU
  obtain ⟨hs, hn, -⟩ := hU
  obtain ⟨⟨-, -, ⟨R', hR', hc'⟩, -⟩, h1⟩ := hP
  obtain ⟨W', hval, hd⟩ := JacobianCriterion.SncLeaves.LocalToricForm.exists_valuation_dominates_isCenter P
  have hd0 := hd R₀ hs.1
  have hd' := hd R' hc'
  obtain ⟨W, hW, hAW⟩ := hW
  have hL : Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.RadiusTorsorConstruction.LocalToricForm.IsLocalToricForm R₀ (boundaryMonoid (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) R₀) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) R' := by
    obtain ⟨R, hRA, jj, hjj, hj0, N, hN, hspec, hdom⟩ := hA'.1 hR'
    have hRR : R = R₀ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer.modelsSeparated Λ K j F W hW R (hAW.1 hRA) R₀ (hAW.1 hR₀) W' hval (dominates_trans hd' hdom) hd0
    subst hRR
    obtain ⟨J, -, hWJ⟩ := hW
    have hRW : R ∈ normalizedBlowup F.X J := hWJ ▸ hAW.1 hRA
    obtain ⟨R'', hR''X, -, -, -, -, -, -, hR''⟩ := hRW
    obtain ⟨A₁, hA₁, hRA₁, -⟩ := hAW.2 R hRA
    obtain ⟨C, -⟩ := (hsnc R hRA).1
    exact hT K F.p (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) (Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal F) R R _ (m R) jj R' F.p_prime F.p_nonunit
      (Submodule.subset_span ⟨R'', hR''X, hR'', F.pπ R'' hR''X⟩)
      (fun l => Submodule.subset_span ⟨R'', hR''X, hR'', hsc R'' hR''X l⟩) (hsnc R hRA).2 ⟨A₁, hA₁, hRA₁⟩ ⟨C⟩
      (isLocalToricForm_self _ _) (hmono R hRA) hjj hj0 (hN ▸ hspec) hdom (pullback_eq_spanIn_of_dominates F.var F.π hval hd' hdom hR''X hR'')
  obtain ⟨A₁, hA₁, hRA₁, -⟩ := hA'.2 R' hR'
  have hB : ∀ f ∈ R₀, JacobianCriterion.SncLeaves.LocalToricForm.IsResidueCompatibleAt P Q f := fun f hf => JacobianCriterion.SncLeaves.LocalToricForm.isResidueCompatibleAt_of_sameGeometricCenter hs hf
  exact JacobianCriterion.SncLeaves.LocalToricForm.UnitBallCongruence.inUnitBall_of_isCongruentModAt hAC hR' hB hmo hc' hL
    (JacobianCriterion.SncLeaves.LocalToricForm.uniformNearness Vp tt K hAC P Q R₀ R' _ _ hB hmo hc' hL
      (JacobianCriterion.SncLeaves.LocalToricForm.TeichmullerCongruence.exists_congAt_of_nearAt hs.1.1 hs.2.1.1 hn)
      (JacobianCriterion.SncLeaves.LocalToricForm.FiniteLocalization.finiteToricLocalForm_of_mem_spec_isChart hL hA₁ hRA₁).2 (exists_finset_v_lt_one_pull_subset_spanIn F h1 hc' (hsnc' R' hR').2))

end

section
variable {k K : Type u} [CommRing k] [IsLocalRing k] [Field K] [Algebra k K]
variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : k →+* κ} {e mm : ℕ} {s : Fin e → k}
  {tt : Fin mm → k} {φ : k →+* k}
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} {B : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SncBase k K} {T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.CubeTower B.F} {i : ℕ}

theorem cubeLocalForm_of_cubeChartLocalForm [FaithfulSMul k K] (hB : FrobeniusLiftBase k p κ red s tt φ) (hsc : BoundaryContainsParameters B.F tt) (hT : LocalToricFormOfNormalizedBlowupChart k tt)
    (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocallyToricChartPoints.CubeChartPointIsLocallyToric V tt T i) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocallyToricLogBlowups.LogBlowupOfCubeIsLocallyToric V tt T i := by
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.isDomain_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.isNoetherianRing_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.charZero_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.fact_normalizationFinite_of_frobeniusLiftBase hB
  intro U Uc hU _ hIsLogBlowup z hz R' hR' W' hval hd' hdz
  have : FaithfulSMul k (T.Kf (i+2)) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  obtain ⟨m, _, hmM, hUc⟩ := hIsLogBlowup
  rw [hUc] at hR'
  obtain ⟨R₁, hR₁, jj, hjj, hj0, N, hN, hspec, hdom⟩ := hR'
  obtain ⟨hpt, hgood, ⟨R₀, hR₀X, hR₁R₀⟩, hML⟩ := hC U hU z hz R₁ hR₁ W' hval (dominates_trans hd' hdom) hdz
  have hpR : ((T.X' (i+2)).F.p : T.Kf (i+2)) ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F R₁ :=
    Submodule.subset_span ⟨R₀, hR₀X, hR₁R₀, (T.X' (i+2)).F.pπ R₀ hR₀X⟩
  obtain ⟨g, hg⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.PullUpTrace.principal_of_mem_over_sncBase (T.X' (i+2)) R₀ hR₀X
  have hd1 : Dominates W' R₁ := dominates_trans hd' hdom
  have hprin : ∃ g, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal (T.X' (i+2)).F R₁ = spanIn R₁ {g} := by
    refine ⟨g, ?_⟩
    have hset : {f | ∃ R'' ∈ (T.X' (i+2)).F.X, Dominates R₁ R'' ∧ f ∈ (T.X' (i+2)).F.π R''} =
        (T.X' (i+2)).F.π R₀ := by
      ext f; constructor
      · rintro ⟨R'', hR'', hd, hf⟩
        rwa [(T.X' (i+2)).F.var.2 R'' hR'' R₀ hR₀X W' hval (dominates_trans hd1 hd) (dominates_trans hd1 hR₁R₀)] at hf
      · intro hf; exact ⟨R₀, hR₀X, hR₁R₀, hf⟩
    show pullback (T.X' (i+2)).F.X (T.X' (i+2)).F.π R₁ = _
    unfold pullback; rw [hset, hg, spanIn_spanIn_of_le hR₁R₀.1]
  exact hT _ _ _ _ _ R₁ _ (m R₁) jj R' (T.X' (i+2)).F.p_prime (T.X' (i+2)).F.p_nonunit hpR
    (fun l => Submodule.subset_span ⟨R₀, hR₀X, hR₁R₀,
      OrderReductionOnBalls.BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hB) hsc (T.X' (i+2)) R₀ hR₀X l⟩) hprin hpt
    hgood hML (hmM R₁ hR₁) hjj hj0 (hN ▸ hspec) hdom (pullback_eq_spanIn_of_dominates (T.X' (i+2)).F.var _ hval hd' hdom hR₀X hR₁R₀)

theorem torsorLocalForm_of_torsorChartLocalForm [FaithfulSMul k K] (hB : FrobeniusLiftBase k p κ red s tt φ) (hsc : BoundaryContainsParameters B.F tt) (hT : LocalToricFormOfNormalizedBlowupChart k tt)
    (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocallyToricChartPoints.TorsorChartPointIsLocallyToric V tt T i) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocallyToricLogBlowups.LogBlowupOfTorsorIsLocallyToric V tt T i := by
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.isDomain_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.isNoetherianRing_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.charZero_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.fact_normalizationFinite_of_frobeniusLiftBase hB
  intro r₀ D Uc m W hUc hTLB hW _ z hz R' hR' W' hval hd' hdz
  have : FaithfulSMul k D.K₂ := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  obtain ⟨R₁, hR₁, jj, hjj, hj0, N, hN, hspec, hdom⟩ := hW.1 hR'
  obtain ⟨hpt, hgood, ⟨R₀, hR₀X, hR₁R₀⟩, hML⟩ :=
    hC r₀ D Uc hUc z hz R₁ hR₁ W' hval (dominates_trans hd' hdom) hdz
  have hpR : (D.X2.F.p : D.K₂) ∈ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F R₁ :=
    Submodule.subset_span ⟨R₀, hR₀X, hR₁R₀, D.X2.F.pπ R₀ hR₀X⟩
  obtain ⟨g, hg⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.SncLeaves.PullUpTrace.principal_of_mem_over_sncBase D.X2 R₀ hR₀X
  have hd1 : Dominates W' R₁ := dominates_trans hd' hdom
  have hprin : ∃ g, Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.StablePrincipalization.frameBoundaryIdeal D.X2.F R₁ = spanIn R₁ {g} := by
    refine ⟨g, ?_⟩
    have hset : {f | ∃ R'' ∈ D.X2.F.X, Dominates R₁ R'' ∧ f ∈ D.X2.F.π R''} = D.X2.F.π R₀ := by
      ext f; constructor
      · rintro ⟨R'', hR'', hd, hf⟩
        rwa [D.X2.F.var.2 R'' hR'' R₀ hR₀X W' hval (dominates_trans hd1 hd) (dominates_trans hd1 hR₁R₀)] at hf
      · intro hf; exact ⟨R₀, hR₀X, hR₁R₀, hf⟩
    show pullback D.X2.F.X D.X2.F.π R₁ = _
    unfold pullback; rw [hset, hg, spanIn_spanIn_of_le hR₁R₀.1]
  exact hT _ _ _ _ _ R₁ _ (m R₁) jj R' D.X2.F.p_prime D.X2.F.p_nonunit hpR
    (fun l => Submodule.subset_span ⟨R₀, hR₀X, hR₁R₀,
      OrderReductionOnBalls.BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hB) hsc D.X2 R₀ hR₀X l⟩) hprin hpt hgood hML
    (hTLB.2.2.1 R₁ hR₁) hjj hj0 (hN ▸ hspec) hdom (pullback_eq_spanIn_of_dominates D.X2.F.var _ hval hd' hdom hR₀X hR₁R₀)

theorem unitBallCube_of_cubeLocalForm (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocallyToricLogBlowups.LogBlowupOfCubeIsLocallyToric V tt T i) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.UnitBallLifting.InUnitBallOfCubeLogBlowup V tt T i := by
  intro hAC _ U Uc hU hUc hIsLogBlowup P Q P₁ Q₁ hr1 hr2 hP hD hμ
  obtain ⟨z, hz, hU'⟩ := hD
  have hmono := sim_of_mem_mono_of_ball hU'
  obtain ⟨hs, hn, -⟩ := hU'
  obtain ⟨⟨-, -, ⟨R', hR', hc'⟩, -⟩, h1⟩ := hP
  obtain ⟨A₁, hA₁, hRA₁, -⟩ := hUc.1.choose_spec.2.2 R' hR'
  exact inUnitBall_of_untiltRestrictsTo_of_nearAt hAC _ hr1 hr2 hs hn hmono hμ hR' hc' ⟨A₁, hA₁, hRA₁⟩ (exists_finset_v_lt_one_pull_subset_spanIn _ h1 hc' (hUc.2.2.1 R' hR').2)
    (fun W' hW' d1 d2 => hC U Uc hU hUc hIsLogBlowup z hz R' hR' W' hW' d1 d2)

theorem unitBallTorsor_of_torsorLocalForm (hTL : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocallyToricLogBlowups.LogBlowupOfTorsorIsLocallyToric V tt T i) : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.UnitBallLifting.InUnitBallOfTorsorLogBlowup V tt T i := by
  intro hAC _ r₀ D Uc m W hUc hTLB hOpen hW P Q P' Q' hr1 hr2 hP hD hT
  obtain ⟨z, hz, hU'⟩ := hD
  have hmono := sim_of_mem_mono_of_ball hU'
  obtain ⟨hs, hn, -⟩ := hU'
  obtain ⟨⟨-, -, ⟨R', hR', hc'⟩, -⟩, h1⟩ := hP
  obtain ⟨A₁, hA₁, hRA₁, -⟩ := hOpen.2 R' hR'
  exact inUnitBall_of_untiltRestrictsTo_of_nearAt hAC _ hr1 hr2 hs hn hmono hT hR' hc' ⟨A₁, hA₁, hRA₁⟩ (exists_finset_v_lt_one_pull_subset_spanIn _ h1 hc' (hW.2.2.1 R' hR').2)
    (fun W' hW' d1 d2 => hTL r₀ D Uc m W hUc hTLB hOpen hW z hz R' hR' W' hW' d1 d2)

theorem unitBallLiftsToRadiusTorsor_of_frobeniusLiftBase [FaithfulSMul k K] (hB : FrobeniusLiftBase k p κ red s tt φ) (hsc : BoundaryContainsParameters B.F tt) (hN : LocalToricFormOfNormalizedBlowupChart k tt)
    (hDown : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.UnitBallLifting.RestrictionCentredInCubeDomain V tt T i)
    (hC : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocallyToricChartPoints.CubeChartPointIsLocallyToric V tt T i) (hTo : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocallyToricChartPoints.TorsorChartPointIsLocallyToric V tt T i) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.UnitBallLiftsToRadiusTorsor κ V tt T i := by
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.isDomain_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.isNoetherianRing_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.charZero_of_frobeniusLiftBase hB
  haveI := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.BoundaryLocalToricForm.fact_normalizationFinite_of_frobeniusLiftBase hB
  haveI : Fact (BoundaryContainsParameters B.F tt) := ⟨hsc⟩
  have hCube := unitBallCube_of_cubeLocalForm (cubeLocalForm_of_cubeChartLocalForm hB hsc hN hC)
  have hTors := unitBallTorsor_of_torsorLocalForm (torsorLocalForm_of_torsorChartLocalForm hB hsc hN hTo)
  have : FaithfulSMul k (T.Kf (i+1)) := Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.TorsorLogResolution.RadiusTorsorEquivariance.faithfulSMul_of_isScalarTower (K := K)
  intro hG _ r₀ D U₀ U Uc m W hU₀ hU hm₀ hUc hlb htl hWo hWd P Q P₁ Q₁ hP _ hrP hrQ hP₁ hD hlam hT
  have hac : MonicPolynomialsHaveRoots V := hG.1
  have hcy : UntiltFieldIsValued V := hG.2.2.1
  obtain ⟨m₀, -, hm0M, hUo⟩ := hm₀
  have h1 : InUnitBall (StablePrincipalization.pulledBoundaryIdeal (T.X' (i+1))) U P₁ Q₁ :=
    inUnitD_logBlowup_of_isSnc hN hac (T.X' (i+1)).F (OrderReductionOnBalls.BaseBoundaryVariety.boundaryContainsParameters_frameOverBase (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase k hB) hsc (T.X' (i+1))) U₀ U m₀ hU₀.1 hU₀.2.2.1 hm0M hUo
      hU.2.2.1 P₁ Q₁ hP₁ hD
  let κ' := IsScalarTower.toAlgHom k (T.Kf (i+2)) D.K₂
  let ι := IsScalarTower.toAlgHom k (T.Kf (i+1)) (T.Kf (i+2))
  have hrP' : OrderReductionOnBalls.UntiltRestrictsTo ι (JacobianCriterion.SncLeaves.BallRestriction.restrictAlong κ' P) P₁ := JacobianCriterion.SncLeaves.BallRestriction.isRestriction_restrict_of_comp ι κ' hrP
  have hrQ' : OrderReductionOnBalls.UntiltRestrictsTo ι (JacobianCriterion.SncLeaves.BallRestriction.restrictAlong κ' Q) Q₁ := JacobianCriterion.SncLeaves.BallRestriction.isRestriction_restrict_of_comp ι κ' hrQ
  have hP' := hDown hac hcy r₀ D Uc m W hUc htl hWo P (JacobianCriterion.SncLeaves.BallRestriction.restrictAlong κ' P) (JacobianCriterion.SncLeaves.BallRestriction.isRestriction_restrict κ' P) hP
  obtain ⟨b, hb, hbP, hbQ⟩ := hlam
  have h2 := hCube hac hcy U Uc hU hUc hlb _ _ P₁ Q₁ hrP' hrQ' hP' h1
    ⟨b, hb, JacobianCriterion.SncLeaves.BallRestriction.isCloseToTeichmuller_restrictAlong κ' hbP, JacobianCriterion.SncLeaves.BallRestriction.isCloseToTeichmuller_restrictAlong κ' hbQ⟩
  exact hTors hac hcy r₀ D Uc m W hUc htl hWo hWd P Q _ _ (JacobianCriterion.SncLeaves.BallRestriction.isRestriction_restrict κ' P) (JacobianCriterion.SncLeaves.BallRestriction.isRestriction_restrict κ' Q)
    hP h2 hT

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.CubeTowers.StableIdealPrincipalization.CubeTorsorLogResolution.LocalToricForm
