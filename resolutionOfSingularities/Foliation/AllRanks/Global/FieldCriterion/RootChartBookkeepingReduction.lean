import Foliation.AllRanks.Global.FieldCriterion.RootsOfUnitsByInduction

universe u

namespace Foliation.AllRanks.Global.FieldCriterion

open Desingularization.LogRegularModels Compat.Torification Statement.RationalCharts Curves.GlobalStep LocalGoodness Classical

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem dominates_toE' (K : IntermediateField k E) {R R' : Subalgebra k K} (h : Dominates R' R) :
    Dominates (Statement.mapToExtension K R') (Statement.mapToExtension K R) := by
  refine ⟨Subalgebra.map_mono h.1, ?_⟩
  rintro x ⟨hx, hxU⟩
  obtain ⟨y, hy, rfl⟩ := hx
  have hyN : y ∈ nonUnits R := by
    refine ⟨hy, fun hU => hxU ⟨⟨y, hy, rfl⟩, (map_ne_zero K.val).2 hU.2.1, ⟨y⁻¹, hU.2.2, map_inv₀ K.val y⟩⟩⟩
  have hyN' := (h.2 hyN).2
  refine ⟨⟨y, h.1 hy, rfl⟩, ?_⟩
  rintro ⟨-, hne, z, hz, hzeq⟩
  have hz' : z = y⁻¹ := by
    apply (K.val : K →+* E).injective
    exact hzeq.trans (map_inv₀ K.val y).symm
  refine hyN' ⟨h.1 hy, fun h0 => hne (by rw [h0, map_zero]), ?_⟩
  rw [← hz']
  exact hz

variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

def RootChartOverPreviousStage' : Prop :=
  FoliationSetting K F X π → ∀ (ff : FrameData K F X π) (V Yq : Model k K) (Laq : DivisorList k K)
    (CS : Stages.ChartSystem k E K), IsFrameList ff Yq Laq → Stages.IsCoveredPair K goodAdmissibleCoverFn F X π V Yq CS →
    IsKummerChartsOf K F X π ff Yq Laq CS →
    ∀ S : Stages.ResolutionSequence k E K, IsResolutionOutput K F X π Yq CS S → ∀ i < S.length,
    ∀ y' : Subalgebra k K, IsClosedPointIn (S.coarseSpace (i + 1)) y' →
    ∀ B : Subalgebra k E, Stages.IsEtaleChart K (S.charts (i + 1)) B → ∀ Q : Ideal B, Q.IsPrime →
      Stages.LiesOverPoint K B Q y' →
    ∃ (B₁ : Subalgebra k E) (Q₁ : Ideal B₁), Q₁.IsPrime ∧ B ≤ B₁ ∧ Stages.IsNormalDomE B₁ ∧
      Stages.idealSet Q₁ ∩ (B : Set E) = Stages.idealSet Q ∧ Stages.IsEtaleOverAt B B₁ (Stages.idealSet Q₁) ∧
    ∃ (Bi : Subalgebra k E) (P : Ideal Bi) (y : Subalgebra k K) (ph s : E),
      Stages.IsEtaleChart K (S.charts i) Bi ∧ Stages.IsSystemChart K (S.charts i) Bi ∧ P.IsPrime ∧ Bi ≤ B₁ ∧ Stages.idealSet Q₁ ∩ (Bi : Set E) = Stages.idealSet P ∧
      IsClosedPointIn (S.coarseSpace i) y ∧ Stages.LiesOverPoint K Bi P y ∧
      (∃ M : Ideal (Stages.integralClosureIn K y (IntermediateField.adjoin k (Bi : Set E))), M.IsMaximal ∧
        Stages.locE Bi P = Stages.locE (Stages.integralClosureIn K y (IntermediateField.adjoin k (Bi : Set E))) M) ∧
      (∃ M : Ideal (Stages.integralClosureIn K y' (IntermediateField.adjoin k (B₁ : Set E))), M.IsMaximal ∧
        Stages.locE B₁ Q₁ = Stages.locE (Stages.integralClosureIn K y' (IntermediateField.adjoin k (B₁ : Set E))) M) ∧
      ph ∈ S.center i Bi ∧ ph ≠ 0 ∧ s ^ S.rootOrder i = ph ∧ s ∈ B₁ ∧ (∀ f ∈ S.center i Bi, f / ph ∈ B₁) ∧
    ∃ (A₀ : Subalgebra k K) (C : Subalgebra k E), IsAffineChart A₀ ∧ spec A₀ ⊆ S.coarseSpace (i + 1) ∧ y' ∈ spec A₀ ∧
      Statement.mapToExtension K A₀ ≤ C ∧ (∀ c ∈ C, IsIntegral (Statement.mapToExtension K A₀) c) ∧ C ≤ B₁ ∧ Stages.IsEtaleOverAt C B₁ (Stages.idealSet Q₁) ∧
      InvariantIdeals.fractionFieldIn C ≤ IntermediateField.adjoin k ((Bi : Set E) ∪ {s})

theorem rootChartOverPreviousStage_of_core (h : RootChartOverPreviousStage' K F X π) : RootChartOverPreviousStage K F X π := by
  intro hS ff V Yq Laq CS hL hCP hKC S hR i hi y' hy' B hB Q hQ hlo
  have h0 : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨B₁, Q₁, hQ₁, hBB₁, hB₁n, htr, hEt, Bi, P, y, ph, s, hBi, hSy, hP, hBiB₁, htrP, hy, hloP, hzBi, hzB₁, hph,
    hph0, hs, hsB₁, hdiv, A₀, C, hA₀, hA₀Y, hy'A₀, hAC, hCint, hCB₁, hEtC, hfrC⟩ :=
    h hS ff V Yq Laq CS hL hCP hKC S hR i hi y' hy' B hB Q hQ hlo
  have hRp := hR.2.2.2.2.1
  have hlo₁ : Stages.LiesOverPoint K B₁ Q₁ y' := liesOver_of_le_of_inter_eq K hBB₁ hQ₁ htr hlo

  have hnbl : S.coarseSpace (i + 1) = normalizedBlowup (S.coarseSpace i) (S.coarseIdeal i) := (hRp.2 i hi).2.2.1
  have hy'n : y' ∈ normalizedBlowup (S.coarseSpace i) (S.coarseIdeal i) := hnbl ▸ hy'.1
  obtain ⟨y₀, hy₀, hd₀⟩ := exists_dominated_of_mem_nbl' hy'n
  have hlo₀ : Stages.LiesOverPoint K B₁ Q₁ y₀ :=
    ⟨le_trans (dominates_toE' K hd₀).1 hlo₁.1, (dominates_toE' K hd₀).2.trans hlo₁.2⟩
  have hloy : Stages.LiesOverPoint K B₁ Q₁ y := liesOver_of_le_of_inter_eq K hBiB₁ hQ₁ htrP hloP
  obtain ⟨W, hWm, hWo⟩ := (hRp.1 i (by omega)).1
  have hWv : IsNormalVariety W := isNormalVariety_of_isNormalizedBlowupModel' hCP.2.1 hWm
  have hyy₀ : y = y₀ := pointsUnderPrimeEqual K W hWv y (hWo.1 hy.1) y₀ (hWo.1 hy₀) B₁ Q₁ hQ₁ hloy hlo₀
  have hdom : Dominates y' y := hyy₀ ▸ hd₀

  have htrA : ∀ b : K, b ∈ A₀ → ((b : E) ∈ Stages.idealSet Q₁ ↔ b ∈ nonUnits y') := by
    intro b hb
    obtain ⟨p₀, hp₀, hy'eq⟩ := hy'A₀
    refine mem_idealSet_iff_mem_nonUnits_of_liesOver K hQ₁ hlo₁ ?_ ((hAC.trans hCB₁) ⟨b, hb, rfl⟩)
    rw [hy'eq]; exact InvariantIdeals.self_le_localizationAt A₀ p₀ hb
  exact ⟨B₁, Q₁, hQ₁, hBB₁, hB₁n, htr, hEt, Bi, P, y, ph, s, hBi, hSy, hP, hBiB₁, htrP, hy, hloP, hdom, hzBi, hzB₁,
    hph, hph0, hs, hsB₁, hdiv, A₀, C, hA₀, hA₀Y, hy'A₀, hAC, hCint, hCB₁, hEtC, htrA, hfrC⟩

theorem chartFieldKummerForm_of_rootOfUnit_bookkeepingCore (hLF : LocalFieldComparisonAtClosedPoint K X π) (hAdj : UnitRootInCompatibleNbhd K X π) (h1 : RootChartOverPreviousStage' K F X π)
    (h3 : CompatibleNbhdTransport K X π) (h4 : NewRootInCompatibleField K F X π) : ChartFieldKummerForm K F X π :=
  chartFieldKummerForm_of_rootOfUnit_stepInputs K F X π hLF hAdj (rootChartOverPreviousStage_of_core K F X π h1) h3 h4

end Foliation.AllRanks.Global.FieldCriterion
