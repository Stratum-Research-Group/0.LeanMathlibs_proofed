import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.TiltOfValue
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.BallPointOfLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.BallPointOfOpenMove
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.LiftAndTwistedEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.OpenUnitBallPointOfMove
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.TeichmullerValuationBounds
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.UntiltFieldNorm
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.MoveAndBallConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxiomsOfNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IntegralClosureProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ValuativePointCenter
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.VarietyProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.UnitBall
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.ChartLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.DistinguishedPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.HomogeneousTermsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentPresentationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.PowerSeriesExpansionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTubeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.BallOfMovesWithoutBound
open scoped BigOperators
open NNReal
section
universe u

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.constantCoeffAlgHom (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] [PerfectRing O p] (n : ℕ) :
    MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O :=
  { toRingHom := MvPowerSeries.constantCoeff (σ := Fin n) (R := WittVector p O)
    commutes' := fun r => MvPowerSeries.constantCoeff_C r }

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.movesFormBallWithoutBound {k : Type u} [CommRing k] : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.MovesFormBallWithoutBound k := by
  intro hloc K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V _ hac hCy F₀ l X' hp hb P R₁ hPt hR₁ hcen
  have hloc' := hloc
  obtain ⟨M, hML⟩ := hloc
  haveI : IsNoetherianRing k := IsLocalization.isNoetherianRing M k inferInstance
  have hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.chartAxioms_of_isNoetherianRing k
  have hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.GradingProperties k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.gradingProperties_of_chartAxioms (k := k) hB
  have hV : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.varietyProperties_of_gradingProperties (k := k) hB hG
  have hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealSheafProperties_of_varietyProperties (k := k) hB hG hV
  have hPtF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.valuativePointProperties (k := k) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.integralClosureProperties_of_chartAxioms k hB)
  haveI := (hCy P.ξ P.dist).2.1
  obtain ⟨a₀, w, ha₀, hw, hξ⟩ := P.dist
  have hξ' : P.ξ = WittVector.teichmuller p a₀ + (p : WittVector p O) * (hw.unit : (WittVector p O)ˣ) := hξ
  obtain ⟨wP, hwP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.existsSeminormPointUnder k K' p O V hCy P
  have hzP := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.mem_boundaryTube_of_mem_untiltTube hwP hPt
  obtain ⟨-, w0, -, hw0, hcond⟩ := (X'.tube wP).1 hzP.1
  obtain ⟨R0, hR0, hc0⟩ := hw0.2.2
  obtain ⟨g, hg⟩ := hb R0 hR0
  have hgπ : g ∈ F₀.π R0 := by rw [hg]; exact Submodule.subset_span rfl
  have hgR : g ∈ R0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.LiftedSeminorms.subset_of_isCoherentIdeal F₀.var F₀.idl hR0 hgπ
  have hinpos : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm F₀.X F₀.π w0 :=
    lt_of_lt_of_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.ChartLiftExistence.pos_of_boundaryIdeal_eq_span hI F₀ hw0 hR0 hc0 hgR hg) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.toFun_le_idealNorm F₀ hR0 hc0 hgπ)
  have hvU : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn P.R (X'.v i) := fun i => by
    have hmem : X'.v i ∈ wP.R := by rw [hwP.1]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.coordinate_mem_support_seminorm_le_one hB X' hPt i).1
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties.isUnitIn_of_toFun_ne_zero hmem (ne_of_gt (X'.vpos _ _ hinpos hcond i))
    rwa [hwP.1] at this
  have hv : ∀ i, X'.v i ≠ 0 := fun i => (hvU i).2.1
  obtain ⟨A, -, hAinv, hR₁A, hAX, S, hSA, hS0, hπS⟩ := X'.F.πdeg0 R₁ hR₁
  obtain ⟨𝔭, h𝔭, rfl⟩ := hR₁A
  have hAR₁ : A ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A 𝔭 := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt A 𝔭
  have hAR : A ≤ P.R := hAR₁.trans hcen.1
  have hinj := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentEval_injective X'.F.G (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) P.R) hv X'.degv X'.deg0
  have hdec := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.exists_laurentEval_eq_with_single_mem_of_isHomogeneous X'.F.G hv X'.degv X'.deg0 X'.gen (fun i => (hvU i).1) (fun i => (hvU i).2.2) hAR hAinv
  obtain ⟨pre, hpre⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.exists_ringHom_comp_eq_of_injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentEval (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) P.R) X'.v hv) hinj (A.val : A →ₐ[k] K').toRingHom
    (fun a => by obtain ⟨f, hf, -⟩ := hdec a a.2; exact ⟨f, hf⟩)
  have hterm : ∀ (a : A) d, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentEval (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) P.R) X'.v hv (AddMonoidAlgebra.single d ((pre a).coeff d)) ∈ A := by
    intro a d
    obtain ⟨f, hf, hfA⟩ := hdec a a.2
    have : pre a = f := hinj (by rw [hpre, hf]; rfl)
    rw [this]; exact hfA d
  let D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation K P l := ⟨A, X'.v, hv, hAR, fun i => (hvU i).1, fun i => (hvU i).2.2, pre, hpre, hterm⟩
  have h1 : ∀ x ∈ D.A, P.seminorm x ≤ 1 := fun x hx => (hcen.2 x (hAR₁ hx)).1
  have hu : ∀ b : D.A, b ∉ 𝔭 → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (P.η ⟨b, D.subalgebra_le_support b.2⟩) = 1 := by
    intro b hb
    have hc := hcen.2 b (hAR₁ b.2)
    have hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A 𝔭) b := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.isUnitIn_localizationAt hb
    have h2 : P.seminorm b = 1 := le_antisymm hc.1 (not_lt.1 fun h => hc.2.1 h hU)
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.seminorm_eq_untiltFieldNorm P (D.subalgebra_le_support b.2)] at h2
    exact_mod_cast h2
  obtain ⟨θ, hθ⟩ := D.exists_lift_powerSeriesExpansion hCy h1
  obtain ⟨θL, hθL⟩ := D.exists_lift_localizationAt hCy θ hθ h𝔭 hu
  haveI : IsLocalRing P.R := by
    have := hPtF.loc wP
    rw [hwP.1] at this
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isLocalSubalgebra_iff.1 this
  have hPR := D.support_eq_localizationAt_ker_twistedEval_one hCy X'.F.var hPt.1 hAX
  by_cases hvle : ∀ i, P.seminorm (X'.v i) ≤ 1
  · refine ⟨l, a₀, algebraMap _ _ (-(↑(hw.unit : (WittVector p O)ˣ)⁻¹ : WittVector p O)),
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.quotientPowerSeriesEquiv hξ').symm.toRingHom.comp θL, ha₀, ?_, ?_, ?_⟩
    · have hψ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V 0 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.constantCoeffAlgHom p O l) := ⟨fun i => by simp, fun i => by
        show MvPowerSeries.constantCoeff (MvPowerSeries.X i) = _
        rw [MvPowerSeries.constantCoeff_X]; simp [WittVector.teichmuller_zero]⟩
      have hγ : ∀ i, algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (Ideal.Quotient.mk _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.constantCoeffAlgHom p O l (MvPowerSeries.X i))) =
          ((1 : Fin l → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ) i : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) - 1 := fun i => by
        show algebraMap _ _ (Ideal.Quotient.mk _ (MvPowerSeries.constantCoeff (MvPowerSeries.X i))) = _
        rw [MvPowerSeries.constantCoeff_X]; simp
      have hev : ∀ b : D.A, b ∉ 𝔭 → D.twistedEval 1 b ≠ 0 := fun b hb h0 => by
        have := hu b hb
        rw [← D.twistedEval_one, h0, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_zero hCy P.dist] at this
        exact zero_ne_one this
      exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.constantCoeffAlgHom p O l, hψ₀, D.correspondsToBallPoint_localizationAt hCy h1 θ hθ h𝔭 θL hθL hξ' _ 1 hγ hev P rfl (RingHom.id _)
        (fun _ => rfl) hcen.1 (fun a h => (D.twistedEval_one a).symm)⟩
    · intro Q hQ
      exact D.exists_isOpenUnitBallPoint_correspondsToBallPoint_of_isMove hac hCy h1 θ hθ h𝔭 θL hθL hξ' hu X' rfl Q hQ
    · intro ε ψ hψ
      exact D.exists_mem_pointAndOpenMoves_correspondsToBallPoint hloc' hac hCy hPtF h1 θ hθ h𝔭 θL hθL hξ' hu X' rfl hPt hcen hR₁ hAX S hSA
        (fun s hs => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.exists_algebraMap_eq_of_mem_piece_zero X'.F.G X'.v hv X'.degv X'.deg0 X'.gen (hS0 s hs)) hπS X'.degv X'.deg0 hinj hPR
        hvle ε ψ hψ
  · push_neg at hvle
    obtain ⟨i, hi⟩ := hvle
    obtain ⟨ι, hι⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.exists_correspondsToBallPoint_fin_zero hCy (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A 𝔭) hcen.1 (fun f hf => (hcen.2 f hf).1) hξ'
    refine ⟨0, a₀, _, ι, ha₀, ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.constantCoeffAlgHom p O 0, ⟨fun j => j.elim0, fun j => j.elim0⟩, hι _⟩, ?_,
      fun ε ψ _ => ⟨P, Or.inl rfl, hι ψ⟩⟩
    intro Q hQ
    exfalso
    obtain ⟨vb, -, ⟨h', e'⟩, -⟩ := hQ.2.2.2 i
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.seminorm_eq_untiltFieldNorm P h', e', _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.untiltFieldNorm_teichmuller hCy P.dist] at hi
    exact absurd (V.le_one vb) (not_le.2 (by exact_mod_cast hi))

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.BallOfMovesWithoutBound
