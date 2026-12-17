import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.MoveInvariantIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.OpenMoveBoundaryElement
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.UntiltPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ClosureExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IdealOfSpan
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.MoveSeminorm
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {mt : ℕ} {tB : Fin mt → k}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.eval_eq_of_correspondsToBallPoint {n : ℕ} {π₀ : O} {h : MvPowerSeries (Fin n) (WittVector p O)} {R : Subalgebra k K'}
    {ι : R →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h})} {X : UntiltPoint V k K' tB}
    {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O} (hX : CorrespondsToBallPoint R ι X ψ)
    {f : K'} (hf : f ∈ R) {g : MvPowerSeries (Fin n) (WittVector p O)} (hg : Ideal.Quotient.mk _ g = ι ⟨f, hf⟩)
    (hXf : f ∈ X.R) : X.η ⟨f, hXf⟩ = algebraMap (UntiltRing V X.ξ) (UntiltField V X.ξ) (Ideal.Quotient.mk _ (ψ g)) :=
  hX.2.2 ⟨f, hf⟩ g hg hXf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.untiltFieldNorm_sub_eq_untiltNorm (hCy : UntiltFieldIsValued V) {n : ℕ} {π₀ : O} {h : MvPowerSeries (Fin n) (WittVector p O)}
    {R : Subalgebra k K'} {ι : R →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h})}
    {X : UntiltPoint V k K' tB} {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hX : CorrespondsToBallPoint R ι X ψ) {f : K'} (hf : f ∈ R) {g : MvPowerSeries (Fin n) (WittVector p O)}
    (hg : Ideal.Quotient.mk _ g = ι ⟨f, hf⟩) (hXf : f ∈ X.R) (b : WittVector p O) :
    untiltFieldNorm V X.ξ (X.η ⟨f, hXf⟩ - algebraMap (UntiltRing V X.ξ) (UntiltField V X.ξ) (Ideal.Quotient.mk _ b)) =
      untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ g - b) := by
  obtain ⟨hN1, -, -, -, -, hN6, -⟩ := hCy X.ξ X.dist
  rw [eval_eq_of_correspondsToBallPoint hX hf hg hXf, ← map_sub, ← map_sub, hN6, hN1, UntiltChartLift.untiltNorm_congr_of_span_eq V hX.1.symm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.seminorm_eq_untiltNorm (hCy : UntiltFieldIsValued V) {n : ℕ} {π₀ : O} {h : MvPowerSeries (Fin n) (WittVector p O)}
    {R : Subalgebra k K'} {ι : R →+* (MvPowerSeries (Fin n) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h})}
    {X : UntiltPoint V k K' tB} {ψ : MvPowerSeries (Fin n) (WittVector p O) →ₐ[WittVector p O] WittVector p O}
    (hX : CorrespondsToBallPoint R ι X ψ) {f : K'} (hf : f ∈ R) {g : MvPowerSeries (Fin n) (WittVector p O)}
    (hg : Ideal.Quotient.mk _ g = ι ⟨f, hf⟩) :
    X.seminorm f = (untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ g) : ℝ) := by
  obtain ⟨hN1, -, -, -, -, hN6, -⟩ := hCy X.ξ X.dist
  have hXf : f ∈ X.R := hX.2.1 hf
  unfold UntiltPoint.seminorm
  rw [dif_pos hXf, eval_eq_of_correspondsToBallPoint hX hf hg hXf, hN6, hN1, UntiltChartLift.untiltNorm_congr_of_span_eq V hX.1.symm]
end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing.schwarzLemmaOnOpenMoves (k : Type u) [CommRing k] [IsLocalRing k] (hMB : OpenMovesEqUnitBallPointsOfBlowup k) : SchwarzLemmaOnOpenMoves k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB tB φB hWB hAC hCy F₀ N? l X' hbase J P R hJ hP hR hc hst f hf hpos
    hconst Q hQ hPf hQf
  obtain ⟨n, π₀, h, ι, hπ, ⟨ψ₀, hψ₀, hcP⟩, hmv, hball⟩ :=
    hMB K K' p O V κ red eB mt sB tB φB hWB hAC hCy F₀ N? l X' hbase J P R hJ hP hR hc hst
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (ι ⟨f, hf⟩)
  have hP0 := seminorm_eq_untiltNorm hCy hcP hf hg
  have hle : P.seminorm f ≤ 1 := (hc.2 f hf).1
  obtain ⟨c₀, hc₀⟩ := V.exists_val (untiltNorm V (ψ₀ (distinguishedPowerSeries π₀ h)) (ψ₀ g))
    (by rw [← NNReal.coe_pos, ← hP0]; exact hpos) (by rw [← NNReal.coe_le_one, ← hP0]; exact hle)
  have hc0 : c₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hc₀
    have h1 : ((untiltNorm V (ψ₀ (distinguishedPowerSeries π₀ h)) (ψ₀ g) : NNReal) : ℝ) = 0 := by exact_mod_cast hc₀.symm
    rw [← hP0] at h1; linarith
  have hall : ∀ ε ψ, IsOpenUnitBallPoint V ε ψ → Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε < 1 → untiltNorm V (ψ (distinguishedPowerSeries π₀ h)) (ψ g) = V.v c₀ := by
    intro ε ψ hψ _
    obtain ⟨Q', hQ', hcQ'⟩ := hball ε ψ hψ
    have e1 := seminorm_eq_untiltNorm hCy hcQ' hf hg
    have e2 : Q'.seminorm f = P.seminorm f := by
      rcases hQ' with rfl | hQ'
      · rfl
      · exact hconst Q' hQ'
    rw [hc₀]
    exact_mod_cast (e1.symm.trans e2).trans hP0
  obtain ⟨ε, ψ, hψ, hcQ⟩ := hmv Q hQ
  have hrad : Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius V ε < 1 := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ballRadius
    exact (Finset.sup_lt_iff (by exact zero_lt_one)).2 (fun i _ => hψ.1 i)
  obtain ⟨b, hb, hbQ, hbP⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.schwarzLemmaConstNorm V n π₀ h g 1 c₀ hπ one_pos le_rfl hc0
    (fun ε' ψ' hψ' hr => hall ε' ψ' hψ' (lt_of_lt_of_le hr le_rfl)) ε ψ ψ₀ hψ hψ₀ hrad
  refine ⟨b, fun h0 => hc0 ?_, ?_, ?_⟩
  · rw [h0, map_zero] at hb; exact V.eq_zero _ hb.symm
  · rw [untiltFieldNorm_sub_eq_untiltNorm hCy hcP hf hg hPf, hb]; exact hbP
  · rw [untiltFieldNorm_sub_eq_untiltNorm hCy hcQ hf hg hQf, hb]; exact hbQ

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ClosedUnitBallRing
