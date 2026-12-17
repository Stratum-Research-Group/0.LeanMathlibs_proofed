import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.KrullAndRankOneHypotheses
import Desingularization.SemistableReduction.ResidueCharP.DiscreteSubfields.NoetherianDiscreteBase.RankOneValuationDomination

noncomputable section
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals

namespace RankOneValuations
open Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuativeTest Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions IsLocalRing Submodule

structure RankOneDominationHypotheses {k : Type u} [Field k] (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] : Prop where
  coh : LocalSubalgebras.IsCoherentAtChartsAndPoints vk
  domRk1 : DominatedByRankOneValuation vk

variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem exists_isRankOneValuation_dominates (hB : SpecLocalizationProperties vk) (hO : RankOneDominationHypotheses vk) {R : Subalgebra vk.integer K} (hR : IsPoint R) (hne : R ≠ ⊤) :
    ∃ O, IsValuationSubalgebra O ∧ IsRankOneValuation O ∧ Dominates O R := by
  obtain ⟨O, hV, hdom⟩ := hB.val_ex (LocalSubalgebras.local_normal_coherent_essFiniteType_of_isPoint hO.coh hR).1
  obtain ⟨O', a, b, c, -⟩ := hO.domRk1 (S := ∅) hR hne hV hdom Set.finite_empty (Set.empty_subset _)
  exact ⟨O', a, b, c⟩

theorem exists_seminormPoint_support_eq_top_hasCenter (hB : SpecLocalizationProperties vk) (hO : RankOneDominationHypotheses vk) {R : Subalgebra vk.integer K} (hR : IsPoint R) :
    ∃ w : SeminormPoint vk K, w.R = ⊤ ∧ w.HasCenter R := by
  by_cases hne : R = ⊤
  · subst hne; exact ⟨trivialPoint, trivialPoint_support_hasCenter_top⟩
  · obtain ⟨O, hV, hD, hdom⟩ := exists_isRankOneValuation_dominates hB hO hR hne
    obtain ⟨w, hw, hc, -⟩ := exists_point_hasCenter_unitBall_of_isValuationSubalgebra hV hD
    exact ⟨w, hw, hasCenter_of_dominates hc hdom⟩

theorem toFun_pos_of_support_eq_top {w : SeminormPoint vk K} (hw : w.R = ⊤) {x : K} (hx : x ≠ 0) : 0 < w.v x := by
  refine lt_of_le_of_ne (w.nonneg x) fun e => ?_
  have := (w.supp x (mem_support_of_support_eq_top hw x)).1 e.symm
  exact this ⟨mem_support_of_support_eq_top hw x, hx, mem_support_of_support_eq_top hw _⟩

theorem mem_integralClosureIdeal_iff_forall_seminormPoint (hB : SpecLocalizationProperties vk) (hI : IntegralClosureOfIdealProperties vk) (hO : RankOneDominationHypotheses vk) {R : Subalgebra vk.integer K} {T : Set K} {f : K}
    (hR : IsPoint R) (hT : T.Finite) (hT0 : ∃ g ∈ T, g ≠ 0) :
    (f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R T ↔ ∀ w : SeminormPoint vk K, w.R = ⊤ → w.HasCenter R → ∃ g ∈ T, w.v f ≤ w.v g) := by
  classical
  obtain ⟨g1, hg1, hg10⟩ := hT0
  constructor
  · intro hf w hw hc
    obtain ⟨g₀, hg₀, hmax⟩ := hT.toFinset.exists_max_image w.v ⟨g1, hT.mem_toFinset.2 hg1⟩
    rw [Set.Finite.mem_toFinset] at hg₀
    exact ⟨g₀, hg₀, hI.norm hc (fun x _ => mem_support_of_support_eq_top hw x) (mem_support_of_support_eq_top hw f) hf (w.nonneg g₀)
      fun g hg => hmax g (hT.mem_toFinset.2 hg)⟩
  · intro h
    by_contra hf
    have hL := (LocalSubalgebras.local_normal_coherent_essFiniteType_of_isPoint hO.coh hR).1
    rw [hI.val_dom hL] at hf
    push_neg at hf
    obtain ⟨O, hV, hdom, hfO⟩ := hf
    obtain ⟨g0, hg0, hsp⟩ := (hB.val hV).2.2 T hT ⟨g1, hg1⟩
    have memsp : ∀ t ∈ T, ∃ o ∈ O, t = o * g0 := fun t ht => by
      have : t ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O {g0} := by rw [← hsp]; exact subset_span ht
      obtain ⟨o, ho⟩ := mem_span_singleton.1 this
      exact ⟨o, o.2, ho.symm⟩
    have hg00 : g0 ≠ 0 := by
      rintro rfl
      obtain ⟨o, -, e⟩ := memsp g1 hg1
      exact hg10 (by rw [e, mul_zero])
    have hf0 : f ≠ 0 := by
      rintro rfl; exact hfO (zero_mem (Submodule.span O T))
    have hfg : f / g0 ∉ O := fun h => hfO (by
      rw [show (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O T) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span O {g0} from hsp]
      exact mem_span_singleton.2 ⟨⟨f / g0, h⟩, show f / g0 * g0 = f from div_mul_cancel₀ f hg00⟩)
    have hne : R ≠ ⊤ := by
      rintro rfl; exact hfg (hdom.1 Algebra.mem_top)
    have hS : ∀ t ∈ T, t / f ∈ nonunitsIn O := by
      intro t ht
      obtain ⟨o, ho, rfl⟩ := memsp t ht
      have hgf : g0 / f ∈ O := by
        rcases hV (f / g0) with h' | h'
        · exact absurd h' hfg
        · rwa [inv_div] at h'
      have hmem : o * g0 / f ∈ O := by rw [mul_div_assoc]; exact mul_mem ho hgf
      refine ⟨hmem, fun hu => hfg ?_⟩
      have e : f / g0 = (o * g0 / f)⁻¹ * o := by
        have ho0 : o ≠ 0 := by rintro rfl; exact hu.2.1 (by simp)
        field_simp
      rw [e]; exact mul_mem hu.2.2 ho
    obtain ⟨O', hV', hD', hdom', hS'⟩ := hO.domRk1 (S := (fun t => t / f) '' T) hR hne hV hdom (hT.image _)
      (by rintro _ ⟨t, ht, rfl⟩; exact hS t ht)
    obtain ⟨w, hw, hc, -⟩ := exists_point_hasCenter_unitBall_of_isValuationSubalgebra hV' hD'
    obtain ⟨g, hg, hle⟩ := h w hw (hasCenter_of_dominates hc hdom')
    have hlt : w.v (g / f) < 1 := by
      have hN := hS' ⟨g, hg, rfl⟩
      exact ((hc.2 _ hN.1).2).2 hN.2
    have e : w.v g = w.v (g / f) * w.v f := by
      rw [← w.mul _ (mem_support_of_support_eq_top hw _) _ (mem_support_of_support_eq_top hw _), div_mul_cancel₀ g hf0]
    have := toFun_pos_of_support_eq_top hw hf0
    nlinarith [w.nonneg (g / f)]

theorem mem_iff_forall_seminormPoint_le_one (hB : SpecLocalizationProperties vk) (hI : IntegralClosureOfIdealProperties vk) (hO : RankOneDominationHypotheses vk) {R : Subalgebra vk.integer K} {f : K} (hR : IsPoint R) :
    f ∈ R ↔ ∀ w : SeminormPoint vk K, w.R = ⊤ → w.HasCenter R → w.v f ≤ 1 := by
  refine ⟨fun hf w _ hc => (hc.2 f hf).1, fun h => ?_⟩
  have hicl : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.integralClosureIdeal R {1} := (mem_integralClosureIdeal_iff_forall_seminormPoint hB hI hO hR (Set.finite_singleton 1) ⟨1, rfl, one_ne_zero⟩).2
    fun w hw hc => ⟨1, rfl, by rw [w.one]; exact h w hw hc⟩
  rw [hI.princ (LocalSubalgebras.local_normal_coherent_essFiniteType_of_isPoint hO.coh hR).2.1, span_one] at hicl
  exact hicl

theorem valuativeTest_of_rankOneDominationHypotheses (hB : SpecLocalizationProperties vk) (hI : IntegralClosureOfIdealProperties vk) (hO : RankOneDominationHypotheses vk) : ValuativeTest vk where
  dvr := fun hR hne => exists_isRankOneValuation_dominates hB hO hR hne
  ofDvr := fun hO' hD => ValuativeTest.exists_point_hasCenter_unitBall_of_isValuationSubalgebra hO' hD
  ex := fun hR => exists_seminormPoint_support_eq_top_hasCenter hB hO hR
  test := fun hR hT hT0 => mem_integralClosureIdeal_iff_forall_seminormPoint hB hI hO hR hT hT0
  mem := fun hR => mem_iff_forall_seminormPoint_le_one hB hI hO hR

end RankOneValuations

section
variable {k : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

theorem dominatedByRankOneValuation_of_isDiscreteBase (hD : IsDiscreteBase vk) (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationFinite vk) : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.DominatedByRankOneValuation vk :=
  dominatedByRankOneValuation_of_normalizationFinite (fun _ _ _ A hA => hD.isNoetherianRing_of_fg A hA) hN (DiscreteBaseLocalization.localizationHeightLeOneIsRankOne_of_isDiscreteBase hD) (DiscreteBaseLocalization.principalIdealTheoremAtPoint_of_isDiscreteBase hD)

variable (hD : IsDiscreteBase vk) (hN : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationFinite vk)
  (hΛ : ∀ n : ℕ, ∃ l : Fin n → k, (∀ i, vk (l i) = 1) ∧ ∀ i j, i ≠ j → vk (l i - l j) = 1)
include hD hN hΛ

theorem integralClosureOfIdealProperties : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IntegralClosureOfIdealProperties vk := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.integralClosureOfIdealProperties_of_normalizationIsFG (specLocalization_of_isDiscreteBase hD) (Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.normalizationIsFG_of_normalizationFinite hN) hΛ
theorem valuativeTest : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.ValuativeTest vk :=
  RankOneValuations.valuativeTest_of_rankOneDominationHypotheses (specLocalization_of_isDiscreteBase hD) (integralClosureOfIdealProperties hD hN hΛ) ⟨isCoherentAtChartsAndPoints_of_isDiscreteBase hD, dominatedByRankOneValuation_of_isDiscreteBase hD hN⟩

variable [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

theorem coeffPreservationProperties : Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CoeffPreservationProperties vk :=
  Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffPreservationProperties vk (specLocalization_of_isDiscreteBase hD) (krullDomainProperty_of_isDiscreteBase hD) (integralClosureOfIdealProperties hD hN hΛ) hN (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpanProperties vk) (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.powerSeriesExtensionProperties_of_coeffSpanProperties vk (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.coeffSpanProperties vk))
    (coeffSpanFGOfFiniteLevel_of_isDiscreteBase hD) (Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.moveOfLevelMapsToFiniteLevel_of_discretelyValuedBase vk) (valuativeTest hD hN hΛ)
theorem normalizationGradingInvariant : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationGradingInvariant vk := Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizationGradingInvariant.of_normalizationFinite hN (coeffPreservationProperties hD hN hΛ)
theorem normalizedBlowupProperties : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.NormalizedBlowupProperties vk :=
  Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.normalizedBlowupProperties vk (specLocalization_of_isDiscreteBase hD) (grading_of_isDiscreteBase hD) (idealSheafProperties_of_isDiscreteBase hD) hN (normalizationGradingInvariant hD hN hΛ)

end

end Desingularization.SemistableReduction.LevelIdeals
