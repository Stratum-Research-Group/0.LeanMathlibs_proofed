import Foliation.AllRanks.Global.ListedStructures.TrivialOverLargePsi
import Foliation.Curves.GlobalStep.ColonIdeals
import Foliation.Curves.GlobalStep.ImprovingStructures

universe u

namespace Foliation.AllRanks.Global.ListedStructures

open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Curves.GlobalStep FoliationFreePatching JoinOfModels LocalGoodness Statement.RationalCharts Classical

section alg
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem spanIn_spanIn (R : Subalgebra k K) (S : Set K) : spanIn R (spanIn R S) = spanIn R S := by
  unfold spanIn; rw [Submodule.span_eq]

theorem submodule_pow_mono_left {R : Subalgebra k K} {P Q : Submodule R K} (h : P ≤ Q) : ∀ n : ℕ, P ^ n ≤ Q ^ n
  | 0 => le_rfl
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact Submodule.mul_le.2 fun m hm n' hn => Submodule.mul_mem_mul (submodule_pow_mono_left h n hm) (h hn)

theorem spanIn_pull (W : Model k K) (J : IdealSheaf k K) (S : Subalgebra k K) : spanIn S (pullback W J S) = pullback W J S := by
  unfold pullback; exact spanIn_spanIn S _

theorem cartierQuotient_eq_spanIn_div {V : Model k K} {I d : IdealSheaf k K} {R : Subalgebra k K} {f g : K} (hf : f ≠ 0) (hg : g ≠ 0)
    (hI : pullback V I R = spanIn R {f}) (hd : pullback V d R = spanIn R {g}) :
    cartierQuotient V I d R = spanIn R {f / g} := by
  show spanIn R _ = _
  apply le_antisymm
  · unfold spanIn
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    refine Submodule.span_le.2 ?_ hx
    rintro _ ⟨f', g', hf', hg', hIf, hdg, rfl⟩
    have uf := GluingBlowupData.isUnitIn_div_of_spanIn_eq hf (hIf.symm.trans hI)
    have ug := GluingBlowupData.isUnitIn_div_of_spanIn_eq hg (hdg.symm.trans hd)
    have e : f' / g' = ((f' / f) * (g' / g)⁻¹) * (f / g) := by field_simp; try ring
    have : f' / g' ∈ spanIn R {f / g} :=
      GluingBlowupData.mem_spanIn_singleton.2 ⟨_, R.mul_mem uf.1 (GluingBlowupData.isUnitIn_inv ug).1, e⟩
    exact this
  · unfold spanIn
    exact SetLike.coe_subset_coe.2 (Submodule.span_mono (Set.singleton_subset_iff.2 ⟨f, g, hf, hg, hI, hd, rfl⟩))

end alg

section res
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem pull_principal_of_pull_idealListProd_principal {W : Model k K} (hW : IsNormalVariety W) {S : Subalgebra k K} (hS : IsLocalSubalgebra S)
    (hd : ∃ R ∈ W, Dominates S R) :
    ∀ (l : List (IdealSheaf k K)), (∃ g, g ≠ 0 ∧ pullback W (idealListProd l) S = spanIn S {g}) →
      ∀ I ∈ l, ∃ a, a ≠ 0 ∧ pullback W I S = spanIn S {a}
  | [], _ => fun I hI => by simp at hI
  | I :: l, ⟨g, hg, h⟩ => by
    rw [show idealListProd (I :: l) = mulIdeal I (idealListProd l) from rfl, ((ChartProperties.idealSheafAxioms k).pull_ops hW hS hd).1] at h
    intro J hJ
    rcases List.mem_cons.1 hJ with rfl | hJl
    · exact principal_left_of_mulIdeal_principal hS (spanIn_pull W J S) hg h
    · obtain ⟨a, ha, hae⟩ := principal_right_of_mulIdeal_principal hS (spanIn_pull W (idealListProd l) S) hg h
      exact pull_principal_of_pull_idealListProd_principal hW hS hd l ⟨a, ha, hae⟩ J hJl

end res

variable {k E : Type u} [Field k] [Field E] [Algebra k E]
variable (K : IntermediateField k E) (F : Submodule K (Derivation k K K)) (X : Model k K) (π : IdealSheaf k K)

theorem blowupChoice_cutDivisor_isCartierOn_effective (RC : IdealResolutionRel K F X π) (hβ : FrameReducedIdealIsIdeal.{u}) (h9 : OffBBookkeeping K F X π)
    (hS : FoliationSetting K F X π) {ff : FrameData K F X π} (S : BlowupChoice RC ff) :
    ∀ l, IsCartierOn S.tauBlowup (tauDivisor S.second S.blowupIdeal S.exponent S.cutConstantNine l) ∧ ∀ R ∈ S.tauBlowup, tauDivisor S.second S.blowupIdeal S.exponent S.cutConstantNine l R ⊆ (R : Set K) := by
  have : CharZero k := hS.2.1
  have : Desingularization.PerfectBaseField k := perfectBaseField_of_charZero k
  obtain ⟨-, hW₁, -, -, -⟩ := firstGluingStage_isOpenIn_V₁_isFrameBlowupModel K F X π hS S.second.first
  have oY := firstGluingStage_isOpenIn_upperRegion_nbl K F X π h9 hS S.second.first
  obtain ⟨hbI, -, -, hτI, -⟩ := blowupChoice_cutIdeals_isCoherentIdeal_isCosupportedIn K F X π RC hβ h9 hS S
  intro l

  have hcbI : IsCoherentIdeal S.second.first.upperRegion (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) := ((ChartProperties.idealSheafAxioms k).ops S.blowupIdeal_spec.1 hbI).2.1
  have hbd : IsCoherentIdeal S.second.first.upperRegion (powIdeal (cutIdealAtNine S.second S.cutConstantNine) S.exponent) := ((ChartProperties.idealSheafAxioms k).ops hbI hbI).2.2.1 S.exponent
  have hIl : IsCoherentIdeal S.second.first.upperRegion (addIdeal (pushforwardIdeal S.second S.blowupIdeal S.exponent l) (powIdeal (cutIdealAtNine S.second S.cutConstantNine) S.exponent)) :=
    ((ChartProperties.idealSheafAxioms k).ops (S.pushforwardIdealsGood_exponent l).1 hbd).2.1
  have hJI : IsCoherentIdeal S.second.first.upperRegion (powIdeal (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) S.exponent) := ((ChartProperties.idealSheafAxioms k).ops hcbI hcbI).2.2.1 S.exponent

  have gens : ∀ R' ∈ S.tauBlowup, IsNormalVariety S.second.first.upperRegion ∧ IsNormalVariety S.tauBlowup ∧ LiesOver S.tauBlowup S.second.first.upperRegion ∧ ∃ a g : K, a ≠ 0 ∧ g ≠ 0 ∧
      pullback S.second.first.upperRegion (addIdeal (pushforwardIdeal S.second S.blowupIdeal S.exponent l) (powIdeal (cutIdealAtNine S.second S.cutConstantNine) S.exponent)) R' = spanIn R' {a} ∧
      pullback S.second.first.upperRegion (powIdeal (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) S.exponent) R' = spanIn R' {g} ∧ a ∈ spanIn R' {g} := by
    intro R' hR'
    obtain ⟨R₀, hR₀, -⟩ := id hR'
    have hY₁v : IsNormalVariety S.second.first.upperRegion := isVarietyOfIsOpen k _ _ _ hW₁ oY ⟨R₀, hR₀⟩
    have hvar := (ChartProperties.normalizedBlowupChartDescription k).var hY₁v hτI
    have hτv : IsNormalVariety S.tauBlowup := hvar.1
    have hOτ : LiesOver S.tauBlowup S.second.first.upperRegion := hvar.2.1.1
    refine ⟨hY₁v, hτv, hOτ, ?_⟩
    have hR'l : IsLocalSubalgebra R' := Seeing.isLocalSubalgebra_of_mem_isVariety hτv hR'
    obtain ⟨R₁, hR₁, hd⟩ := hOτ R' hR'
    obtain ⟨g₀, hg₀⟩ := hvar.2.2.1 R' hR'
    have hg₀0 : g₀ ≠ 0 := Seeing.pull_generator_ne_zero hY₁v hτI hR₁ hd hg₀
    have hops := fun (I J : IdealSheaf k K) => (ChartProperties.idealSheafAxioms k).pull_ops (I := I) (J := J) hY₁v hR'l ⟨R₁, hR₁, hd⟩
    rw [show S.tauIdeal = mulIdeal (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine))
      (idealListProd (List.ofFn fun l => addIdeal (pushforwardIdeal S.second S.blowupIdeal S.exponent l) (powIdeal (cutIdealAtNine S.second S.cutConstantNine) S.exponent))) from rfl,
      (hops (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) (idealListProd (List.ofFn fun l => addIdeal (pushforwardIdeal S.second S.blowupIdeal S.exponent l) (powIdeal (cutIdealAtNine S.second S.cutConstantNine) S.exponent)))).1] at hg₀
    obtain ⟨a₀, ha₀, he₀⟩ := principal_left_of_mulIdeal_principal hR'l (spanIn_pull S.second.first.upperRegion (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) R') hg₀0 hg₀
    obtain ⟨aP, haP, heP⟩ := principal_right_of_mulIdeal_principal hR'l (spanIn_pull S.second.first.upperRegion
      (idealListProd (List.ofFn fun l => addIdeal (pushforwardIdeal S.second S.blowupIdeal S.exponent l) (powIdeal (cutIdealAtNine S.second S.cutConstantNine) S.exponent))) R') hg₀0 hg₀
    obtain ⟨a, ha, hea⟩ := pull_principal_of_pull_idealListProd_principal hY₁v hR'l ⟨R₁, hR₁, hd⟩ _ ⟨aP, haP, heP⟩ _ (by rw [List.mem_ofFn]; exact ⟨l, rfl⟩)
    have heJ : pullback S.second.first.upperRegion (powIdeal (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) S.exponent) R' = spanIn R' {a₀ ^ S.exponent} := by
      rw [(hops (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) oneIdeal).2.2 S.exponent]
      show (((Submodule.span R' (pullback S.second.first.upperRegion (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) R')) ^ S.exponent : Submodule R' K) : Set K) = _
      rw [he₀]
      unfold spanIn
      rw [Submodule.span_eq, Submodule.span_pow, Set.singleton_pow]
    refine ⟨a, a₀ ^ S.exponent, ha, pow_ne_zero _ ha₀, hea, heJ, ?_⟩

    have hIC := ChartProperties.integralClosureAxioms k
    have hsubJ : ∀ T : Set K, T ⊆ powIdeal (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) S.exponent R₁ →
        T ⊆ Desingularization.LogRegularModels.integralClosureIdeal R₁ (powIdeal (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) S.exponent R₁) := fun T hT x hx =>
      hIC.span.2.2.1 (Submodule.subset_span (hT hx))
    have hcle : powIdeal S.blowupIdeal S.exponent R₁ ⊆ powIdeal (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) S.exponent R₁ := by
      unfold powIdeal
      exact SetLike.coe_subset_coe.2 <| submodule_pow_mono_left (Submodule.span_mono (fun x hx => Submodule.subset_span (Set.mem_union_left _ hx))) S.exponent
    have hble : powIdeal (cutIdealAtNine S.second S.cutConstantNine) S.exponent R₁ ⊆ powIdeal (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) S.exponent R₁ := by
      unfold powIdeal
      exact SetLike.coe_subset_coe.2 <| submodule_pow_mono_left (Submodule.span_mono (fun x hx => Submodule.subset_span (Set.mem_union_right _ hx))) S.exponent
    have hI1 : addIdeal (pushforwardIdeal S.second S.blowupIdeal S.exponent l) (powIdeal (cutIdealAtNine S.second S.cutConstantNine) S.exponent) R₁ ⊆ Desingularization.LogRegularModels.integralClosureIdeal R₁ (powIdeal (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) S.exponent R₁) := by
      show spanIn R₁ _ ⊆ _
      rw [← hIC.span.1]
      unfold spanIn
      refine SetLike.coe_subset_coe.2 (Submodule.span_mono ?_)
      rintro x (hx | hx)
      · exact hIC.mono le_rfl (hsubJ _ hcle) ((S.pushforwardIdealsGood_exponent l).2.2.2 R₁ hR₁ hx)
      · exact hsubJ _ hble hx
    have hI' : pullback S.second.first.upperRegion (addIdeal (pushforwardIdeal S.second S.blowupIdeal S.exponent l) (powIdeal (cutIdealAtNine S.second S.cutConstantNine) S.exponent)) R' ⊆
        Desingularization.LogRegularModels.integralClosureIdeal R' (powIdeal (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) S.exponent R₁) := by
      rw [Seeing.pull_eq_spanIn hY₁v (addIdeal (pushforwardIdeal S.second S.blowupIdeal S.exponent l) (powIdeal (cutIdealAtNine S.second S.cutConstantNine) S.exponent)) hR₁ hR'l hd, ← hIC.span.1]
      unfold spanIn
      refine SetLike.coe_subset_coe.2 (Submodule.span_mono ?_)
      intro x hx
      exact hIC.mono hd.1 (fun y hy => hIC.span.2.2.1 (Submodule.subset_span hy)) (hI1 hx)
    have hN : IsNormal R' := ((ChartProperties.subalgebraSpectrumProperties k).pt (Seeing.isPoint_of_mem_isVariety hτv hR')).2.1
    have hJe : Desingularization.LogRegularModels.integralClosureIdeal R' (powIdeal (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) S.exponent R₁) = spanIn R' {a₀ ^ S.exponent} := by
      rw [← hIC.span.2.1, ← Seeing.pull_eq_spanIn hY₁v (powIdeal (addIdeal S.blowupIdeal (cutIdealAtNine S.second S.cutConstantNine)) S.exponent) hR₁ hR'l hd, heJ, hIC.span.2.1, hIC.princ hN]
    rw [← hJe]
    exact hI' (by rw [hea]; exact Seeing.mem_spanIn_singleton_self R' a)
  refine ⟨fun R' hR' => ?_, fun R' hR' => ?_⟩
  · obtain ⟨hY₁v, hτv, hOτ, a, g, ha, hg, hea, heg, -⟩ := gens R' hR'
    have hP₁ := ((ChartProperties.idealSheafAxioms k).pull_idl hY₁v (isOpenIn_self hτv) hOτ hIl).1
    have hP₂ := ((ChartProperties.idealSheafAxioms k).pull_idl hY₁v (isOpenIn_self hτv) hOτ hJI).1
    obtain ⟨A, hA, hR'A, hAτ⟩ := (ChartProperties.normalVarietyProperties k).pt hτv hR'
    obtain ⟨S₁, hS₁f, -, -, hS₁⟩ := hP₁ A hA hAτ
    have haR : a ∈ R' := Seeing.isCoherentIdeal_subset hτv hP₁ hR' (by rw [hea]; exact Seeing.mem_spanIn_singleton_self R' a)
    obtain ⟨f₁, -, -, hA₁, hR'A₁, hA₁A, -, hgen₁⟩ := GluingBlowupData.exists_away_generator hA hS₁f hS₁ hR'A haR hea
    obtain ⟨S₂, hS₂f, -, -, hS₂⟩ := hP₂ _ hA₁ (hA₁A.trans hAτ)
    have hgR : g ∈ R' := Seeing.isCoherentIdeal_subset hτv hP₂ hR' (by rw [heg]; exact Seeing.mem_spanIn_singleton_self R' g)
    obtain ⟨f₂, -, -, hA₂, hR'A₂, hA₂A, -, hgen₂⟩ := GluingBlowupData.exists_away_generator hA₁ hS₂f hS₂ hR'A₁ hgR heg
    refine ⟨_, hA₂, hR'A₂, hA₂A.trans (hA₁A.trans hAτ), a / g, div_ne_zero ha hg, fun R'' hR'' => ?_⟩
    exact cartierQuotient_eq_spanIn_div ha hg (hgen₁ R'' (hA₂A hR'')) (hgen₂ R'' hR'')
  · obtain ⟨-, -, -, a, g, ha, hg, hea, heg, hag⟩ := gens R' hR'
    show cartierQuotient _ _ _ R' ⊆ _
    rw [cartierQuotient_eq_spanIn_div ha hg hea heg]
    apply Seeing.spanIn_subset_of_subset
    rw [Set.singleton_subset_iff]
    obtain ⟨r, hr, hre⟩ := GluingBlowupData.mem_spanIn_singleton.1 hag
    rw [hre, mul_div_assoc, div_self hg, mul_one]
    exact hr

end Foliation.AllRanks.Global.ListedStructures
