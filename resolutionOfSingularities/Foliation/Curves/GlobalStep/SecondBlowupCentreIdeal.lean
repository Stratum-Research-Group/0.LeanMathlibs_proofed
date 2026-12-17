import Foliation.Curves.GlobalStep.SecondBlowupInvertibleIdeals

namespace Foliation.Curves.GlobalStep.GluingDivisorData
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem le_away (A : Subalgebra k K) (f : K) : A ≤ away A f := fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem exists_chart_generator_of_eq_spanIn {V : Model k K} (hV : IsNormalVariety V) {J : IdealSheaf k K} (hJ : IsCoherentIdeal V J) {R : Subalgebra k K}
    (hR : R ∈ V) {e : K} (he0 : e ≠ 0) (he : J R = spanIn R {e}) :
    ∃ A, IsAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ V ∧ ∃ t ∈ A, t ≠ 0 ∧ ∀ R' ∈ spec A, J R' = spanIn R' {t} := by
  obtain ⟨A, hA, hRA, hAV⟩ := (ChartProperties.normalVarietyProperties k).pt hV hR
  obtain ⟨S, hSf, hSA, -, hS⟩ := hJ A hA hAV
  have hloc := isLocalSubalgebra_of_mem_spec hRA
  have hSe : spanIn R S = spanIn R {e} := (hS R hRA).symm.trans he
  obtain ⟨t, htS, ht0, hSt⟩ := (ChartProperties.subalgebraSpectrumProperties k).gen_of_princ hloc he0 hSe
  have hTR : (fun s => s / t) '' S ⊆ (R : Set K) := by
    rintro _ ⟨s, hs, rfl⟩
    have : s ∈ spanIn R {t} := hSt ▸ (Submodule.subset_span hs : s ∈ spanIn R S)
    unfold spanIn at this
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at this
    obtain ⟨r, hr⟩ := this
    rw [Subalgebra.smul_def, smul_eq_mul] at hr
    show s / t ∈ R
    rw [← hr]; field_simp; exact r.2
  obtain ⟨f, hfA, hfu, hT⟩ := (ChartProperties.subalgebraSpectrumProperties k).spread hRA (hSf.image _) hTR
  obtain ⟨hch, hspec⟩ := (ChartProperties.subalgebraSpectrumProperties k).away_chart hA hfA hfu.2.1
  refine ⟨away A f, hch, by rw [hspec]; exact ⟨hRA, hfu⟩, by rw [hspec]; exact fun R' h => hAV h.1, t,
    le_away A f (hSA htS), ht0, fun R' hR' => ?_⟩
  have hle : away A f ≤ R' := GluingDivisorData.le_of_mem_spec hR'
  rw [hspec] at hR'
  rw [hS R' hR'.1]
  apply le_antisymm
  · unfold spanIn
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    refine Submodule.span_le.2 ?_ hx
    intro s hs
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨⟨s / t, hle (hT ⟨s, hs, rfl⟩)⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    show s / t * t = s
    field_simp
  · exact Submodule.span_mono (Set.singleton_subset_iff.2 htS)

theorem exists_common_chart {A B R : Subalgebra k K} (hA : IsAffineChart A) (hB : IsAffineChart B) (hRA : R ∈ spec A)
    (hRB : R ∈ spec B) : ∃ C, IsAffineChart C ∧ R ∈ spec C ∧ spec C ⊆ spec A ∧ spec C ⊆ spec B ∧ A ≤ C ∧ B ≤ C := by
  obtain ⟨f, hfA, g, hgB, hfu, hgu, heq⟩ := (ChartProperties.subalgebraSpectrumProperties k).refine hA hB hRA hRB
  obtain ⟨hch, hspec⟩ := (ChartProperties.subalgebraSpectrumProperties k).away_chart hA hfA hfu.2.1
  obtain ⟨-, hspec'⟩ := (ChartProperties.subalgebraSpectrumProperties k).away_chart hB hgB hgu.2.1
  refine ⟨away A f, hch, by rw [hspec]; exact ⟨hRA, hfu⟩, by rw [hspec]; exact fun R' h => h.1, ?_,
    le_away A f, by rw [heq]; exact le_away B g⟩
  rw [heq, hspec']; exact fun R' h => h.1

theorem spanIn_union_spanIn (R : Subalgebra k K) (S T : Set K) :
    spanIn R (spanIn R S ∪ spanIn R T) = spanIn R (S ∪ T) := by
  unfold spanIn
  rw [Submodule.span_union, Submodule.span_union, Submodule.span_eq, Submodule.span_eq]

end

section stage
variable {k K : Type u} [Field k] [CharZero k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}
variable (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingDivisorData D X W β)
include hX hF

theorem isVariety_structureSpace₀ (hne : G.blowupData.pairData.chiOrPsiLeOnePart.Nonempty) : IsNormalVariety G.blowupData.pairData.structureSpace₀ := by
  obtain ⟨R, hR⟩ := hne
  exact (ChartProperties.normalVarietyProperties k).openVar K _ _ (isVariety_normalizedBlowup₀ hX hF G.blowupData.pairData) (isOpenIn_structureSpace₀ G.blowupData.pairData) ⟨R, v₀'_subset_structureSpace₀ G.blowupData.pairData hR⟩

theorem sig'_over_structureSpace₀ : LiesOver G.centreBlowup G.blowupData.pairData.structureSpace₀ := fun R hR => by
  obtain ⟨R₀, hR₀, hd⟩ := over_nbl_self _ _ R hR
  exact ⟨R₀, v₀'_subset_structureSpace₀ G.blowupData.pairData hR₀, hd⟩

theorem isCoherentIdeal_tauPowIdeal (m' : ℕ) (hne : G.blowupData.pairData.chiOrPsiLeOnePart.Nonempty) : IsCoherentIdeal G.centreBlowup (G.tauPowIdeal m') :=
  ((ChartProperties.idealSheafAxioms k).pull_idl (isVariety_structureSpace₀ hX hF G hne) (isOpenIn_self (isVariety_Sig' hX hF G hne)) (sig'_over_structureSpace₀ hX hF G)
    (((ChartProperties.idealSheafAxioms k).ops (isCoherentIdeal_Iτ G) (isCoherentIdeal_Iτ G)).2.2.1 _)).1

theorem isCoherentIdeal_pull_extendByUnitIdeal_firstCentreIdeal (hne : G.blowupData.pairData.chiOrPsiLeOnePart.Nonempty) : IsCoherentIdeal G.centreBlowup (pullback G.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal)) :=
  ((ChartProperties.idealSheafAxioms k).pull_idl (isVariety_V₀' hX hF G hne) (isOpenIn_self (isVariety_Sig' hX hF G hne)) (over_nbl_self _ _)
    (isCoherentIdeal_extendByUnitIdeal_firstCentreIdeal hX hF G)).1

theorem isCoherentIdeal_pull_extendByUnitIdeal_secondCentreIdeal (hne : G.blowupData.pairData.chiOrPsiLeOnePart.Nonempty) : IsCoherentIdeal G.centreBlowup (pullback G.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal)) :=
  ((ChartProperties.idealSheafAxioms k).pull_idl (isVariety_V₀' hX hF G hne) (isOpenIn_self (isVariety_Sig' hX hF G hne)) (over_nbl_self _ _)
    (isCoherentIdeal_extendByUnitIdeal_secondCentreIdeal hX hF G)).1

theorem exists_generator_tauPowIdeal {R : Subalgebra k K} (hR : R ∈ G.centreBlowup) (m' : ℕ) : ∃ g : K, g ≠ 0 ∧ G.tauPowIdeal m' R = spanIn R {g} := by
  have hne := v₀'_nonempty_of_mem_Sig' G hR
  obtain ⟨g, hg⟩ := principal_tauPowIdeal hX hF G hR m'
  obtain ⟨R₀, hR₀, hd⟩ := sig'_over_structureSpace₀ hX hF G R hR
  exact ⟨g, pull_generator_ne_zero (isVariety_structureSpace₀ hX hF G hne) (((ChartProperties.idealSheafAxioms k).ops (isCoherentIdeal_Iτ G) (isCoherentIdeal_Iτ G)).2.2.1 _) hR₀ hd hg, hg⟩

theorem isCoherentIdeal_secondBlowupCentre (h4 : BracketPushforwardIntegralClosureBound.{u}) (m' : ℕ) : IsCoherentIdeal G.centreBlowup (G.secondBlowupCentre m') := by
  apply (ChartProperties.idealSheafAxioms k).loc
  intro R hR
  have hne := v₀'_nonempty_of_mem_Sig' G hR
  have hS := isVariety_Sig' hX hF G hne
  obtain ⟨e₁, e₂, h1, h2, he1, he2⟩ := exists_generators_firstCentreIdeal_secondCentreIdeal_of_mem_Sig' hX hF G hR
  obtain ⟨g, hg0, hg⟩ := exists_generator_tauPowIdeal hX hF G hR m'
  obtain ⟨A₁, hA₁, hRA₁, hA₁S, t₁, ht₁A, ht₁0, ht₁⟩ := exists_chart_generator_of_eq_spanIn hS (isCoherentIdeal_pull_extendByUnitIdeal_firstCentreIdeal hX hF G hne) hR h1 he1
  obtain ⟨A₂, hA₂, hRA₂, -, t₂, ht₂A, -, ht₂⟩ := exists_chart_generator_of_eq_spanIn hS (isCoherentIdeal_pull_extendByUnitIdeal_secondCentreIdeal hX hF G hne) hR h2 he2
  obtain ⟨A₃, hA₃, hRA₃, -, t₃, ht₃A, ht₃0, ht₃⟩ := exists_chart_generator_of_eq_spanIn hS (isCoherentIdeal_tauPowIdeal hX hF G m' hne) hR hg0 hg
  obtain ⟨B, hB, hRB, hB1, hB2, h1B, h2B⟩ := exists_common_chart hA₁ hA₂ hRA₁ hRA₂
  obtain ⟨C, hC, hRC, hCB, hC3, hBC, h3C⟩ := exists_common_chart hB hA₃ hRB hRA₃
  set x := (t₂ / t₁ ^ G.twistExp) ^ (m' / (G.tauMult * G.deltaDiffMult)) with hx
  have hxC : x ∈ C := by
    apply (ChartProperties.subalgebraSpectrumProperties k).mem_local.2
    intro R' hR'
    have hR'S : R' ∈ G.centreBlowup := hA₁S (hB1 (hCB hR'))
    exact Subalgebra.pow_mem _ (div_pow_mem_of_mem_Sig' hX hF G h4 hR'S ht₁0 (ht₁ R' (hB1 (hCB hR')))
      (ht₂ R' (hB2 (hCB hR')))) _
  refine ⟨C, {t₃, x}, hC, hRC, ⟨?_, fun R' hR' => ?_⟩, ⟨t₃, Set.mem_insert _ _, ht₃0⟩⟩
  · rintro y (rfl | hy)
    · exact h3C ht₃A
    · rw [Set.mem_singleton_iff.1 hy]; exact hxC
  · have hR'B := hCB hR'
    show spanIn R' (G.tauPowIdeal m' R' ∪ G.defectIdeal m' R') = _
    rw [ht₃ R' (hC3 hR'), defectIdeal_eq_spanIn G m' ht₁0 (ht₁ R' (hB1 hR'B)) (ht₂ R' (hB2 hR'B)), GluingDivisorData.spanIn_union_spanIn]
    rfl

end stage

section stage2
variable {k K : Type u} [Field k] [CharZero k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

omit [CharZero k] in

theorem eq_spanIn_one_of_one_mem {V : Model k K} (hV : IsOpenSubspace V V) {J : IdealSheaf k K} (hJ : IsCoherentIdeal V J) {R : Subalgebra k K}
    (hR : R ∈ V) (h1 : (1 : K) ∈ J R) : J R = spanIn R {1} := by
  obtain ⟨hsub, hsp, -⟩ := (ChartProperties.idealSheafAxioms k).at_pt hV hJ hR
  rw [spanIn_one]
  apply le_antisymm hsub
  intro x hx
  rw [← hsp]
  have : x = (⟨x, hx⟩ : R) • (1 : K) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span h1)

variable (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingDivisorData D X W β)
include hX hF

theorem isCosupportedIn_secondBlowupCentre (m' : ℕ) : IsCosupportedIn G.centreBlowup (G.secondBlowupCentre m') (pullback W β) := by
  intro R hR f hf
  have hne := v₀'_nonempty_of_mem_Sig' G hR
  have hW := isVariety_base hX hF
  have hV₀v := isVariety_structureSpace₀ hX hF G hne
  have hS := isVariety_Sig' hX hF G hne
  have hloc : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hS hR
  obtain ⟨R₀, hR₀, hd⟩ := sig'_over_structureSpace₀ hX hF G R hR
  have hIn := ((ChartProperties.idealSheafAxioms k).ops (isCoherentIdeal_Iτ G) (isCoherentIdeal_Iτ G)).2.2.1 (m' / G.tauMult)
  have hcn := ((ChartProperties.idealSheafAxioms k).ops_cos (Seeing.isOpenIn_self_of_isOpenIn (isOpenIn_structureSpace₀ G.blowupData.pairData)) (isCoherentIdeal_Iτ G) (isCoherentIdeal_Iτ G) (isCosupportedIn_Iτ G)).2.2.2.1
    (m' / G.tauMult)
  have hc := ((ChartProperties.idealSheafAxioms k).pull_idl hV₀v (isOpenIn_self hS) (sig'_over_structureSpace₀ hX hF G) hIn).2.1 _ hcn
  have hOV : LiesOver G.blowupData.pairData.structureSpace₀ W := fun R₁ hR₁ => normalizedBlowup₀_over_base hX hF G.blowupData.pairData R₁ ((isOpenIn_structureSpace₀ G.blowupData.pairData).1 hR₁)
  have hpp : pullback G.blowupData.pairData.structureSpace₀ (pullback W β) R = pullback W β R :=
    (ChartProperties.idealSheafAxioms k).pull_pull hW hV₀v hOV hloc ⟨R₀, hR₀, hd⟩
  rw [← hpp] at hf
  obtain ⟨hfR, e, he⟩ := hc R hR hf
  exact ⟨hfR, e, Submodule.span_mono (fun y hy => Submodule.subset_span (Or.inl hy)) he⟩

theorem one_mem_secondBlowupCentre_of_over_Vle_one (m' : ℕ) {R : Subalgebra k K} (hR : R ∈ G.centreBlowup) (h : ∃ R₀ ∈ G.blowupData.pairData.psiLePart 1, Dominates R R₀) :
    (1 : K) ∈ G.secondBlowupCentre m' R := by
  obtain ⟨R₀, hR₀, hd⟩ := h
  have hne := v₀'_nonempty_of_mem_Sig' G hR
  have hS := isVariety_Sig' hX hF G hne
  have hloc : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety hS hR
  have h1 : (1 : K) ∈ G.tauPowIdeal m' R := by
    show (1 : K) ∈ pullback G.blowupData.pairData.structureSpace₀ (powIdeal G.Iτ (m' / G.tauMult)) R
    rw [pull_eq_spanIn (isVariety_structureSpace₀ hX hF G hne) _ (vle_subset_structureSpace₀ G.blowupData.pairData 1 hR₀) hloc hd]
    exact Submodule.subset_span (one_mem_powIdeal (one_mem_Iτ_of_mem_Vle_one hX hF G hR₀) _)
  exact Submodule.subset_span (Or.inl h1)

omit hX hF in
theorem sig0_over_V₀' (m' : ℕ) : LiesOver (G.secondBlowupGlued m') G.blowupData.pairData.chiOrPsiLeOnePart := by
  rintro R (hR | hR)
  · obtain ⟨R₁, hR₁, hd₁⟩ := over_nbl_self _ _ R hR
    obtain ⟨R₀, hR₀, hd₀⟩ := over_nbl_self _ _ R₁ hR₁
    exact ⟨R₀, hR₀, Seeing.dominates_trans hd₁ hd₀⟩
  · exact ⟨R, Or.inr hR, Seeing.dominates_refl R⟩

theorem isCosupportedIn_mulIdeal_extendByUnitIdeal_firstCentreIdeal_secondCentreIdeal : IsCosupportedIn G.blowupData.pairData.chiOrPsiLeOnePart (mulIdeal (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal)) (pullback W β) := by
  have hop := Seeing.isOpenIn_self_of_isOpenIn (isOpenIn_V₀' hX hF G.blowupData.pairData)
  have hW := isVariety_base hX hF
  have hext : ∀ c : IdealSheaf k K, IsCosupportedIn G.blowupData.pairData.chiNonnegPart₀ c (pullback W β) →
      IsCosupportedIn G.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ c) (pullback W β) := by
    intro c hc R hR f hf
    by_cases h : R ∈ G.blowupData.pairData.chiNonnegPart₀
    · unfold extendByUnitIdeal; rw [if_pos h]; exact hc R h hf
    · unfold extendByUnitIdeal; rw [if_neg h]
      have hRW : R ∈ G.blowupData.pairData.normalizedBlowup₀ := (isOpenIn_V₀' hX hF G.blowupData.pairData).1 hR
      obtain ⟨R₁, hR₁, hd⟩ := normalizedBlowup₀_over_base hX hF G.blowupData.pairData R hRW
      have hloc : IsLocalSubalgebra R := Seeing.isLocalSubalgebra_of_mem_isVariety (isVariety_normalizedBlowup₀ hX hF G.blowupData.pairData) hRW
      have hfR : f ∈ R := by
        rw [pull_eq_spanIn hW β hR₁ hloc hd] at hf
        exact Seeing.spanIn_subset_of_subset (fun x hx => hd.1 (isCoherentIdeal_subset hW hF.2.1 hR₁ hx)) hf
      exact ⟨hfR, 1, by rw [pow_one]; exact Submodule.subset_span hfR⟩
  exact ((ChartProperties.idealSheafAxioms k).ops_cos hop (isCoherentIdeal_extendByUnitIdeal_firstCentreIdeal hX hF G) (isCoherentIdeal_extendByUnitIdeal_secondCentreIdeal hX hF G) (hext _ (isCosupportedIn_firstCentreIdeal hX hF G))).1
    (hext _ (isCosupportedIn_secondCentreIdeal hX hF G))

end stage2

end Foliation.Curves.GlobalStep.GluingDivisorData
