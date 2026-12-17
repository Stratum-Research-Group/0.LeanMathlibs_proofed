import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BallPointCorrespondenceConditions
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.TiltOfValue
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.OpenMoveDefinitions
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.BallPointOfLocalization
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentEvaluationSubalgebra
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.OpenUnitBallPointOfMove
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.SameValueTransfer
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.TeichmullerValuationBounds
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.UntiltFieldNorm
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BaseModel
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.PrincipalSubmodules
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.DistinguishedPowerSeries
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentMonomial
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentMonomialSpan
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentMonomialSpanSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentPresentation
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LaurentPresentationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.LocalizationAt
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.LaurentPolydiscs.PowerSeriesExpansionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltPointLift
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.UntiltTubeSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.BallPointTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.BallPointOfOpenMove
open scoped BigOperators
open NNReal
section
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

section
variable {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K'} {l : ℕ} (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation K P l)

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.exists_mem_pointAndOpenMoves_correspondsToBallPoint (hloc : ∃ M : Submonoid ℤ, IsLocalization M k) (hac : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued V)
    (hPtF : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ValuativePointProperties k) (h1 : ∀ x ∈ D.A, P.seminorm x ≤ 1)
    (θ : D.A →+* MvPowerSeries (Fin l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ))
    (hθ : ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.mapPowerSeries P l (θ a) = D.powerSeriesExpansion (D.pre a)) {𝔭 : Ideal D.A} (h𝔭 : 𝔭.IsPrime)
    (θL : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭 →+* MvPowerSeries (Fin l) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ))
    (hθL : ∀ (r : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭) (a b : D.A), b ∉ 𝔭 → (r : K') = a / b → θL r * θ b = θ a)
    {a₀ : O} {u : (WittVector p O)ˣ} (hξ : P.ξ = WittVector.teichmuller p a₀ + (p : WittVector p O) * u)
    (hu : ∀ b : D.A, b ∉ 𝔭 → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (P.η ⟨b, D.subalgebra_le_support b.2⟩) = 1)
    {F₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety k K 0} (X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀ l K') (hvX : D.v = X'.v)
    (hP : P ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltTube X'.F X'.F.X) (hcen : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭)) (hR₁X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭 ∈ X'.F.X)
    (hAX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.A ⊆ X'.F.X) (S : Set K') (hSA : S ⊆ D.A) (hS0 : ∀ s ∈ S, ∃ β : K, algebraMap K K' β = s)
    (hπS : ∀ R' ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.A, X'.F.π R' = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R' S)
    (hdeg : ∀ i, D.v i ∈ X'.F.G.pc (Pi.single i 1)) (hK : ∀ f : K, algebraMap K K' f ∈ X'.F.G.pc 0)
    (hinj : Function.Injective (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentEval (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) P.R) D.v D.hv))
    (hPR : P.R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A (RingHom.ker (D.twistedEval 1))) (hvle : ∀ i, P.seminorm (X'.v i) ≤ 1)
    (ε : Fin l → O) (ψ : MvPowerSeries (Fin l) (WittVector p O) →ₐ[WittVector p O] WittVector p O)
    (hψ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsOpenUnitBallPoint V ε ψ) :
    ∃ Q ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.pointAndOpenMoves none X' P, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.CorrespondsToBallPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭) ((_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.quotientPowerSeriesEquiv hξ).symm.toRingHom.comp θL) Q ψ := by
  haveI := (hC P.ξ P.dist).2.1
  have hSO := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.sharpSurjectiveOfAlgClosed V hac
  set δ := Finset.univ.sup fun i => V.v (ε i)
  have hδ : δ < 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.sup_v_lt_one ε hψ.1
  have hzδ : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ ((1 + algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)
      (Ideal.Quotient.mk _ (WittVector.teichmuller p (ε i)))) - 1) ≤ δ := by
    intro i
    rw [add_sub_cancel_left, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.untiltFieldNorm_teichmuller hC P.dist]
    exact Finset.le_sup (f := fun i => V.v (ε i)) (Finset.mem_univ i)
  have hz0 : ∀ i, (1 + algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)
      (Ideal.Quotient.mk _ (WittVector.teichmuller p (ε i)))) ≠ 0 := by
    intro i h
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.untiltFieldNorm_eq_one_of_sub_one_le hC P.dist hδ (hzδ i)
    rw [h, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_zero hC P.dist] at this
    exact zero_ne_one this
  set γ : Fin l → (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)ˣ := fun i => Units.mk0 _ (hz0 i) with hγdef
  have hγδ : ∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ ((γ i : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) - 1) ≤ δ := hzδ
  have hγ : ∀ i, algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (Ideal.Quotient.mk _ (ψ (MvPowerSeries.X i))) =
      (γ i : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) - 1 := by
    intro i
    rw [hψ.2 i]
    show _ = (1 + _) - 1
    ring
  have hev : ∀ b : D.A, b ∉ 𝔭 → D.twistedEval γ b ≠ 0 := by
    intro b hb h0
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.untiltFieldNorm_le_one_and_lt_one_iff_of_sub_le hC P.dist hδ (D.untiltFieldNorm_twistedEval_sub_eval_le hC γ hδ hγδ h1 b) (hu b hb).le
    rw [h0, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_zero hC P.dist, hu b hb] at this
    exact lt_irrefl _ (this.2.1 zero_lt_one)
  have hevn : ∀ b : D.A, b ∉ 𝔭 → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (D.twistedEval γ b) = 1 := by
    intro b hb
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.untiltFieldNorm_le_one_and_lt_one_iff_of_sub_le hC P.dist hδ (D.untiltFieldNorm_twistedEval_sub_eval_le hC γ hδ hγδ h1 b) (hu b hb).le
    rw [hu b hb] at this
    exact le_antisymm this.1 (not_lt.1 fun h => lt_irrefl _ (this.2.1 h))
  set f := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.toAlgHomOfIsLocalizationInt hloc (D.twistedEval γ) with hfdef
  obtain ⟨η, hηval, hηker⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.exists_algHom_localizationAt_ker f
  set Q : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V k K' := ⟨P.ξ, P.dist, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A (RingHom.ker f), η, hηker⟩ with hQdef
  have hkf : ∀ a, a ∈ RingHom.ker f ↔ D.twistedEval γ a = 0 := fun a => by rw [RingHom.mem_ker]; rfl
  have hηA : ∀ (a : D.A) (h : (a : K') ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A (RingHom.ker f)), η ⟨a, h⟩ = D.twistedEval γ a := by
    intro a h
    have := hηval ⟨a, h⟩ a 1 (by rw [map_one]; exact one_ne_zero) (by simp)
    rw [this, map_one, div_one]; rfl
  have hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭 ≤ Q.R :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.AlgHomPoints.localizationAt_le_localizationAt_of_le (fun a ha => by by_contra h; exact hev a h ((hkf a).1 ha))
  have hcorr := D.correspondsToBallPoint_localizationAt hC h1 θ hθ h𝔭 θL hθL hξ ψ γ hγ hev Q rfl (RingHom.id _) (fun _ => rfl) hR hηA
  have hQprime := RingHom.ker_isPrime f
  have hQX : Q.R ∈ X'.F.X := hAX ⟨_, hQprime, rfl⟩
  have hPspec : P.R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.A := ⟨_, RingHom.ker_isPrime (D.twistedEval 1), hPR⟩
  have hcenQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf Q (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭) := by
    refine ⟨hR, fun g hg => ?_⟩
    obtain ⟨a, b, hb, hgab⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.mem_localizationAt h𝔭).1 hg
    have hbP : P.η ⟨b, D.subalgebra_le_support b.2⟩ ≠ 0 := by
      intro h; have := hu b hb; rw [h, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_zero hC P.dist] at this; exact zero_ne_one this
    have hb0 : (b : K') ≠ 0 := fun h0 => hbP (by
      have : (⟨b, D.subalgebra_le_support b.2⟩ : P.R) = 0 := Subtype.ext h0
      rw [this, map_zero])
    have hQrel : η ⟨g, hR hg⟩ * η ⟨b, hR (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _ b.2)⟩ = η ⟨a, hR (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _ a.2)⟩ := by
      rw [← map_mul]; congr 1; exact Subtype.ext (by show g * b = a; rw [hgab, div_mul_cancel₀ _ hb0])
    have hPrel : P.η ⟨g, hcen.1 hg⟩ * P.η ⟨b, D.subalgebra_le_support b.2⟩ = P.η ⟨a, D.subalgebra_le_support a.2⟩ := by
      rw [← map_mul]; congr 1; exact Subtype.ext (by show g * b = a; rw [hgab, div_mul_cancel₀ _ hb0])
    rw [hηA, hηA] at hQrel
    have hQn : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (η ⟨g, hR hg⟩) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (D.twistedEval γ a) := by
      have := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ) hQrel
      rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_mul hC P.dist, hevn b hb, mul_one] at this
    have hPn : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (P.η ⟨g, hcen.1 hg⟩) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (P.η ⟨a, D.subalgebra_le_support a.2⟩) := by
      have := congrArg (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ) hPrel
      rwa [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentSectionEvaluation.untiltFieldNorm_mul hC P.dist, hu b hb, mul_one] at this
    have hPa : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (P.η ⟨a, D.subalgebra_le_support a.2⟩) ≤ 1 := by
      have := h1 _ a.2
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.seminorm_eq_untiltFieldNorm P (D.subalgebra_le_support a.2)] at this
      exact_mod_cast this
    have hna := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.untiltFieldNorm_le_one_and_lt_one_iff_of_sub_le hC P.dist hδ (D.untiltFieldNorm_twistedEval_sub_eval_le hC γ hδ hγδ h1 a) hPa
    have hc := hcen.2 g hg
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.seminorm_eq_untiltFieldNorm P (hcen.1 hg), hPn] at hc
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.seminorm_eq_untiltFieldNorm Q (hR hg)]
    show ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (η ⟨g, hR hg⟩) : ℝ) ≤ 1) ∧ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (η ⟨g, hR hg⟩) : ℝ) < 1 ↔ _)
    rw [hQn, ← hc.2]
    refine ⟨by exact_mod_cast hna.1, ?_⟩
    exact_mod_cast hna.2
  have hπQ : (1 : K') ∈ X'.F.π Q.R := by
    have h1P : (1 : K') ∈ X'.F.π P.R := hP.2.1
    rw [hπS _ hPspec] at h1P
    have hex : ∃ s ∈ S, ∃ h : s ∈ P.R, P.η ⟨s, h⟩ ≠ 0 := by
      by_contra hall
      push_neg at hall
      obtain ⟨h1m, h10⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.eval_eq_zero_of_mem_spanIn (le_refl P.R) (fun s hs => D.subalgebra_le_support (hSA hs)) (fun s h hs => hall s hs h) h1P
      rw [show (⟨1, h1m⟩ : P.R) = 1 from rfl, map_one] at h10
      exact one_ne_zero h10
    obtain ⟨s, hs, hsP, hs0⟩ := hex
    obtain ⟨β, hβ⟩ := hS0 s hs
    have hsA : s ∈ D.A := hSA hs
    have hsQ : s ∈ Q.R := hR (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _ hsA)
    have hηs : η ⟨s, hsQ⟩ ≠ 0 := by
      rw [hηA ⟨s, hsA⟩ hsQ, D.twistedEval_algebraMap_eq_eval hinj γ ⟨s, hsA⟩ β hβ]; exact hs0
    have hU := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.isUnitIn_of_eval_ne_zero (Q := Q) hsQ hηs
    rw [hπS _ ⟨_, hQprime, rfl⟩]
    have e1 : (1 : K') = (⟨s⁻¹, hU.2.2⟩ : Q.R) • s := by
      show 1 = s⁻¹ * s; rw [inv_mul_cancel₀ hU.2.1]
    rw [e1]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hs)
  have hSval : ∀ s ∈ S, ∀ hQ' : s ∈ Q.R, Q.seminorm s = P.seminorm s := by
    intro s hs hQ'
    obtain ⟨β, hβ⟩ := hS0 s hs
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.seminorm_eq_untiltFieldNorm Q hQ', _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.seminorm_eq_untiltFieldNorm P (D.subalgebra_le_support (hSA hs))]
    show ((_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm V P.ξ (η ⟨s, hQ'⟩)) : ℝ) = _
    rw [hηA ⟨s, hSA hs⟩ hQ', D.twistedEval_algebraMap_eq_eval hinj γ ⟨s, hSA hs⟩ β hβ]
  have huin : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X X'.F.π Q < 1 := by
    obtain ⟨wQ, hwQ⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.existsSeminormPointUnder k K' p O V hC Q
    obtain ⟨wP, hwP⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.existsSeminormPointUnder k K' p O V hC P
    have hcQ : wQ.IsCentredAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.isCenterOf_iff_isCenteredAt hwQ).1 hcenQ
    have hcP : wP.IsCentredAt (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭) := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.isCenterOf_iff_isCenteredAt hwP).1 hcen
    have hnn : 0 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X X'.F.π P := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.untiltIdealNorm_eq_idealNorm hwP]
      exact Real.sSup_nonneg (fun t ⟨_, _, _, g, _, ht⟩ => ht ▸ wP.nonneg g)
    have hPle : ∀ s ∈ S, wQ.v s ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X X'.F.π P := by
      intro s hs
      have hsQ : s ∈ Q.R := hR (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _ (hSA hs))
      rw [hwQ.2, hSval s hs hsQ, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.untiltIdealNorm_eq_idealNorm hwP, ← hwP.2]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.UntiltPointLift.toFun_le_idealNorm X'.F hR₁X hcP (by rw [hπS _ ⟨𝔭, h𝔭, rfl⟩]; exact Submodule.subset_span hs)
    have hle : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X X'.F.π Q ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X'.F.X X'.F.π P := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPointExistence.untiltIdealNorm_eq_idealNorm hwQ]
      refine Real.sSup_le ?_ hnn
      rintro t ⟨R, hRX, hcR, g, hg, rfl⟩
      have hRe : R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt D.A 𝔭 := hPtF.cen_uniq X'.F.var hRX hR₁X hcR hcQ
      subst hRe
      rw [hπS _ ⟨𝔭, h𝔭, rfl⟩] at hg
      exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.mem_and_le_of_mem_spanIn hcQ (fun s hs => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.le_localizationAt _ _ (hSA hs)) hnn hPle hg).2
    exact lt_of_le_of_lt hle hP.2.2.2
  have hKpart : ∀ f' : K, (algebraMap K K' f' ∈ P.R ↔ algebraMap K K' f' ∈ Q.R) ∧
      ∀ hP' hQ', _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.SameValueAt P Q (algebraMap K K' f') hP' hQ' := by
    intro f'
    have ht := D.mem_support_iff_mem_localizationAt_and_eval_eq hC X'.F.G hdeg hK hinj hPR γ (RingHom.ker f) hkf η hηA f' 0 (algebraMap K K' f')
      (by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentMonomial_zero, mul_one])
    refine ⟨ht.1, fun hP' hQ' => _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.sameValueAt_of_eval_eq hC P Q rfl _ hP' hQ' ?_⟩
    show η ⟨_, hQ'⟩ = P.η ⟨_, hP'⟩
    refine (ht.2 hP' hQ').trans ?_
    simp
  have htilt : ∀ i, ∃ vb c : O, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsTiltOfValue P (X'.v i) vb ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsTiltOfValue Q (X'.v i) (vb * c) ∧
      (if true then V.v (c - 1) < 1 else V.v c = 1) := by
    intro i
    have hvP : X'.v i ∈ P.R := by rw [← hvX]; exact D.hvR i
    obtain ⟨vb, hvb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryIdealNorm.exists_isTiltOfValue hC hSO hvP (hvle i)
    obtain ⟨c, hc⟩ := hSO P.ξ P.dist (1 + WittVector.teichmuller p (ε i))
    have hcv : V.v (c - 1) < 1 := by
      have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.v_constantCoeff_lt_one_of_mem_span P.dist hc
      have e' : WittVector.constantCoeff (p := p) (R := O)
          ((1 + WittVector.teichmuller p (ε i)) - WittVector.teichmuller p c) = 1 + ε i - c := by
        rw [RingHom.map_sub, RingHom.map_add, RingHom.map_one, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.constantCoeff_teichmuller, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.constantCoeff_teichmuller]
      rw [e'] at h
      have e2 : c - 1 = ε i - (1 + ε i - c) := by ring
      rw [e2]
      exact lt_of_le_of_lt (V.v.map_sub _ _) (max_lt (hψ.1 i) h)
    have hγc : (γ i : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) =
        algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ) (Ideal.Quotient.mk _ (WittVector.teichmuller p c)) := by
      show 1 + _ = _
      rw [← map_one (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing V P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField V P.ξ)), ← map_add, ← map_one (Ideal.Quotient.mk (Ideal.span {P.ξ})),
        ← map_add]
      congr 1
      exact Ideal.Quotient.eq.2 hc
    have ht := D.mem_support_iff_mem_localizationAt_and_eval_eq hC X'.F.G hdeg hK hinj hPR γ (RingHom.ker f) hkf η hηA 1 (Finsupp.single i 1) (X'.v i)
      (by rw [map_one, one_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.laurentMonomial_single, hvX])
    have hvQ : X'.v i ∈ Q.R := ht.1.1 hvP
    refine ⟨vb, c, hvb, ⟨hvQ, ?_⟩, by simpa using hcv⟩
    show η ⟨_, hvQ⟩ = _
    obtain ⟨h', e'⟩ := hvb
    refine (ht.2 hvP hvQ).trans ?_
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.prod_zpow_single, hγc, show P.η ⟨X'.v i, hvP⟩ = P.η ⟨X'.v i, h'⟩ from rfl, e']
    simp only [map_mul]
    rfl
  exact ⟨Q, Or.inr ⟨hP, ⟨hQX, hπQ, ⟨_, hR₁X, hcenQ⟩, huin⟩, ⟨rfl, hKpart⟩, htilt⟩, hcorr⟩
end
end

end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.Polydisc.LaurentPresentation.LaurentPresentation.BallPointOfOpenMove
