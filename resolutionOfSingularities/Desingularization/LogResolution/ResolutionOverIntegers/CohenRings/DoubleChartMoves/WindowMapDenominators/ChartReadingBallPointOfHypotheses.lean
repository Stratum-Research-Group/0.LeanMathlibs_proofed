import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.QuotientMapOfAlgHom
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.WindowMapDenominators.BallPointChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators
namespace Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators end Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators

namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables
open Desingularization.LogResolution.ExistenceOfResolution.Denominators Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators 

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading NNReal

universe u

set_option maxHeartbeats 1600000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables.chartReadingBallPointOfHypotheses (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
    (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ) : ChartReadingBallPointOfHypotheses Λ p κ red s t φ := by
  intro hI hG hN hR hB K K' _ _ _ _ _ _ _ _ F₀ N l X' V O _ _ _ Vp hStd R D hIsMonomialBaseLift P₁ j₁ τ₁ τB ρ ιB h hP hL hBaseLift hvv hρ
    hFF hcc ht ε ψ hψ
  set π₀ := ∏ i, τB i ^ D.cB.C.α i with hπ₀
  have hπ : Vp.v π₀ < 1 := hBaseLift.2.2
  have hCy : UntiltFieldIsValued Vp := hStd.2.2.2.2.2
  obtain ⟨ι0, hι0s, hι0v⟩ := hI K K' F₀ X' D.cB
    (MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O) ⧸ Ideal.span {distinguishedPowerSeries π₀ h})
    ((Ideal.Quotient.mk _).comp ιB)
    (fun a => Ideal.Quotient.mk _ (MvPowerSeries.C (j₁ (D.B.v a)) * (1 + MvPowerSeries.X (Fin.natAdd D.cB.n a))))
    (by rw [RingHom.comp_apply, hFF, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span rfl)
  have hs0 : ∀ (a : D.cB.A) (y : D.cB.S), Ideal.Quotient.mk _ y = D.cB.fch.ι a →
      ∃ hs : algebraMap K K' (a : K) ∈ baseChartAdjoinVariables X' D.cB, ι0 ⟨_, hs⟩ = Ideal.Quotient.mk _ (ιB y) := hι0s
  obtain ⟨r, f, w, ee, b, u, A, hw, he, hf, hf0, hPf0, hle, hBP, hB1, hu, hPu, hA0A, hAB, hAc, hAX⟩ :=
    hG hB K K' F₀ N X' V O Vp hStd R D hIsMonomialBaseLift P₁ j₁ τ₁ hP hL
  have hfA : ∀ i, f i ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB := by
    intro i
    rw [hf i]
    refine Subalgebra.mul_mem _ (hw i).1 (Subalgebra.mul_mem _ (algebraMap_mem_baseChartAdjoinVariables X' D.cB _) ?_)
    exact Subalgebra.prod_mem _ fun a _ => Subalgebra.pow_mem _ (var_mem_baseChartAdjoinVariables X' D.cB a) _
  let f' : Fin (r + 1) → Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB := fun i => ⟨f i, hfA i⟩
  have hA0Bn : ∀ y ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB, y ∈ Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB) f := fun y ht =>
    IntegralClosureLocalization.le_normalization _ (Algebra.subset_adjoin (Or.inl ht))
  have hnn : 0 ≤ P₁.seminorm (f 0) := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_nonneg hCy P₁ _
  have hle1 : P₁.seminorm (f 0) ≤ 1 := hB1 _ (hA0Bn _ (hfA 0))
  obtain ⟨a0, ha0v⟩ := Vp.exists_val ⟨P₁.seminorm (f 0), hnn⟩ (lt_of_le_of_ne zero_le (Ne.symm fun h0 => hPf0 (congrArg Subtype.val h0)))
    (by exact_mod_cast hle1)
  have ha0 : a0 ≠ 0 := by
    rintro rfl
    rw [map_zero] at ha0v
    exact hPf0 (congrArg NNReal.toReal ha0v).symm
  have hb : ∀ ε' ψ' (g : Fin (r + 1) → MvPowerSeries (Fin (D.cB.n + l)) (WittVector p O)), IsOpenUnitBallPoint Vp ε' ψ' →
      (∀ i, Ideal.Quotient.mk _ (g i) = ι0 (f' i)) →
      untiltNorm Vp (ψ' (distinguishedPowerSeries π₀ h)) (ψ' (g 0)) = Vp.v a0 ∧
        ∀ i, untiltNorm Vp (ψ' (distinguishedPowerSeries π₀ h)) (ψ' (g i)) ≤ Vp.v a0 := by
    intro ε' ψ' g hψ' hg
    have key : ∀ i, (untiltNorm Vp (ψ' (distinguishedPowerSeries π₀ h)) (ψ' (g i)) : ℝ) = P₁.seminorm (f i) := by
      intro i
      have ha : w i * (algebraMap K K' ((∏ j, D.cB.xA j ^ ee i j : D.cB.A) : K) *
          ∏ a, X'.v a ^ b i a) ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB := hf i ▸ hfA i
      have hgi : Ideal.Quotient.mk _ (g i) = ι0 ⟨_, ha⟩ := by
        rw [hg i]; congr 1; exact Subtype.ext (hf i)
      rw [hN hB K K' F₀ N X' V O Vp hStd R D hIsMonomialBaseLift P₁ j₁ τ₁ τB ρ ιB h hP hL hBaseLift hvv hρ hFF hcc ht ε' ψ' hψ'
        ι0 hs0 hι0v (w i) (ee i) (b i) (hw i).1 (hw i).2.1 (hw i).2.2 (he i) ha (g i) hgi, ← hf i]
    refine ⟨?_, fun i => ?_⟩
    · apply NNReal.coe_injective
      rw [key 0, ha0v]; rfl
    · rw [← NNReal.coe_le_coe, key i, ha0v]
      exact hle i
  obtain ⟨κb, hκb⟩ := exists_ringHom_normalization_blowupChart_extend Vp π₀ h (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB) (isIntegrallyClosedIn_baseChartAdjoinVariables X' D.cB) (exists_fraction_baseChartAdjoinVariables X' D.cB) ι0 f' a0 hπ ha0 hf0 hb
  let θB := (quotientMapOfAlgHom (distinguishedPowerSeries π₀ h) ψ).comp κb
  have hκb' : ∀ (y : K') (ht : y ∈ baseChartAdjoinVariables X' D.cB) (ht' : y ∈ Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart (baseChartAdjoinVariables X' D.cB) f), κb ⟨y, ht'⟩ = ι0 ⟨y, ht⟩ :=
    fun y ht ht' => hκb ⟨y, ht⟩ ht'
  have hξ : IsDistinguished Vp (ψ (distinguishedPowerSeries π₀ h)) := isDistinguished_apply_distinguishedPowerSeries Vp π₀ h ψ hπ
  have hunit : IsUnit (θB ⟨u, hu⟩) := by
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (κb ⟨u, hu⟩)
    have h1 := hR hB K K' F₀ N X' V O Vp hStd R D hIsMonomialBaseLift P₁ j₁ τ₁ τB ρ ιB h hP hL hBaseLift hvv hρ hFF hcc ht ε ψ hψ
      ι0 hs0 hι0v f hfA hf0 (fun _ => hPf0) hBP hB1 κb hκb' u hu hPu g hg
    have h2 : θB ⟨u, hu⟩ = Ideal.Quotient.mk _ (ψ g) := by
      show quotientMapOfAlgHom (distinguishedPowerSeries π₀ h) ψ (κb ⟨u, hu⟩) = _
      rw [← hg]; rfl
    rw [h2]
    apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.UntiltRingAlgClosed.isUnit_of_untiltRingNorm_eq_one Vp (ChartDistanceProperties.untiltNormIsValuation Vp) hξ
    rw [(hCy _ hξ).1, h1]
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.LiftSpecialization.seminorm_zero hCy P₁] at hPu
    exact zero_ne_one hPu
  obtain ⟨θ', hθ'⟩ := exists_ringHom_adjoinInv_extend (Desingularization.LogResolution.ExistenceOfResolution.Denominators.NormalizedBlowupDenominators.normalizedBlowupChart (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.baseChartAdjoinVariables X' D.cB) f) θB hu hu0 hunit
  let θ : A →+* (WittVector p O ⧸ Ideal.span {ψ (distinguishedPowerSeries π₀ h)}) := θ'.comp (Subalgebra.inclusion hAB).toRingHom
  have hθv : ∀ (y : K') (ht : y ∈ baseChartAdjoinVariables X' D.cB) (htA : y ∈ A), θ ⟨y, htA⟩ = quotientMapOfAlgHom (distinguishedPowerSeries π₀ h) ψ (ι0 ⟨y, ht⟩) := by
    intro y ht htA
    show θ' (Subalgebra.inclusion hAB ⟨y, htA⟩) = _
    have := hθ' y (hA0Bn y ht) (hAB htA)
    refine Eq.trans this ?_
    show quotientMapOfAlgHom (distinguishedPowerSeries π₀ h) ψ (κb ⟨y, _⟩) = _
    rw [hκb' y ht]
  refine ⟨A, θ, hAc, hAX, fun a y hy => ⟨hA0A (algebraMap_mem_baseChartAdjoinVariables X' D.cB a), ?_⟩, fun a => ⟨hA0A (var_mem_baseChartAdjoinVariables X' D.cB a), ?_⟩⟩
  · obtain ⟨hs, hval⟩ := hs0 a y hy
    rw [hθv _ hs, hval, quotientMapOfAlgHom_mk]
  · obtain ⟨ha, hval⟩ := hι0v a
    rw [hθv _ ha, hval, quotientMapOfAlgHom_mk]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.BallPointReading.AdjoinVariables
