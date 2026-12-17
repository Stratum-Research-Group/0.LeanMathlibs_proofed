import Foliation.Curves.GlobalStep.CompactUnionStructureStatements
import Foliation.Curves.GlobalStep.SeparationSetup
import Foliation.Curves.GlobalStep.SeeingFunctionsBasics
import Foliation.Curves.GlobalStep.IdealExtensionToModel
import Foliation.Curves.GlobalStep.ImprovingStructures
import Foliation.Curves.GlobalStep.PiecewiseRationalLattice

namespace Foliation.Curves.GlobalStep.GluingDivisorData
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Compat.Patching Statement.CompleteModels GlobalStep Seeing

universe u

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem isLocalSubalgebra_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : IsLocalSubalgebra R :=
  ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 h).1

theorem le_of_mem_spec {A R : Subalgebra k K} (h : R ∈ spec A) : A ≤ R :=
  ((ChartProperties.subalgebraSpectrumProperties k).spec_iff.1 h).2.1

theorem isOpenIn_union {U U' W : Model k K} (h : IsOpenSubspace U W) (h' : IsOpenSubspace U' W) : IsOpenSubspace (U ∪ U') W := by
  refine ⟨Set.union_subset h.1 h'.1, ?_⟩
  rintro R (hR | hR)
  · obtain ⟨A, hA, hRA, hAU⟩ := h.2 R hR
    exact ⟨A, hA, hRA, hAU.trans Set.subset_union_left⟩
  · obtain ⟨A, hA, hRA, hAU⟩ := h'.2 R hR
    exact ⟨A, hA, hRA, hAU.trans Set.subset_union_right⟩

theorem isOpenIn_trans {U V W : Model k K} (hUV : U ⊆ V) (hV : IsOpenSubspace V W) (hU : IsOpenSubspace U U) : IsOpenSubspace U W :=
  ⟨hUV.trans hV.1, hU.2⟩

theorem posPart_eq_setOf_pull_subset {W W' V : Model k K} (hW : IsNormalVariety W) (hO : LiesOver W' W) (hVW' : V ⊆ W') {β : IdealSheaf k K}
    {p : IdealQuotientPresentation k K} (hs : SeesPresentation W β V p) :
    effectiveLocus W p V = {R | R ∈ V ∧ pullback W p.J₁ R ⊆ pullback W p.J₂ R} := by
  ext R
  constructor
  · rintro ⟨hR, q, ⟨e₁, e₂, h1, h2, he1, he2, rfl⟩, hq⟩
    refine ⟨hR, ?_⟩
    rw [he1, he2]
    unfold spanIn
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    refine Submodule.span_le.2 ?_ hx
    intro y hy
    rw [Set.mem_singleton_iff.1 hy, SetLike.mem_coe, Submodule.mem_span_singleton]
    refine ⟨⟨e₁ / e₂, hq⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    show e₁ / e₂ * e₂ = e₁
    field_simp
  · rintro ⟨hR, hsub⟩
    obtain ⟨R₀, hR₀, hd⟩ := hO R (hVW' hR)
    obtain ⟨e₁, he1⟩ := (hs.2 R hR).1
    obtain ⟨e₂, he2⟩ := (hs.2 R hR).2
    have h1 : e₁ ≠ 0 := pull_generator_ne_zero hW hs.1.1.1 hR₀ hd he1
    have h2 : e₂ ≠ 0 := pull_generator_ne_zero hW hs.1.2.1.1 hR₀ hd he2
    refine ⟨hR, e₁ / e₂, ⟨e₁, e₂, h1, h2, he1, he2, rfl⟩, ?_⟩
    have : e₁ ∈ pullback W p.J₂ R := hsub (he1 ▸ mem_spanIn_singleton_self R e₁)
    rw [he2] at this
    unfold spanIn at this
    rw [SetLike.mem_coe, Submodule.mem_span_singleton] at this
    obtain ⟨r, hr⟩ := this
    rw [Subalgebra.smul_def, smul_eq_mul] at hr
    rw [← hr]
    field_simp
    exact r.2

theorem isOpenIn_posPart {W W' V : Model k K} (hW : IsNormalVariety W) (hW' : IsNormalVariety W') (hO : LiesOver W' W)
    (hV : IsOpenSubspace V W') {β : IdealSheaf k K} {p : IdealQuotientPresentation k K} (hs : SeesPresentation W β V p) : IsOpenSubspace (effectiveLocus W p V) W' := by
  rw [posPart_eq_setOf_pull_subset hW hO hV.1 hs]
  have hI1 : IsCoherentIdeal W' (pullback W p.J₁) := ((ChartProperties.idealSheafAxioms k).pull_idl hW (isOpenIn_self hW') hO hs.1.1.1).1
  have hI2 : IsCoherentIdeal W' (pullback W p.J₂) := ((ChartProperties.idealSheafAxioms k).pull_idl hW (isOpenIn_self hW') hO hs.1.2.1.1).1
  have hU := ((ChartProperties.idealSheafAxioms k).le_open (isOpenIn_self hW') hI1 hI2).1
  have := (ChartProperties.normalVarietyProperties k).inter hV hU
  convert this using 1
  ext R
  constructor
  · rintro ⟨hR, hs'⟩; exact ⟨hR, hV.1 hR, hs'⟩
  · rintro ⟨hR, -, hs'⟩; exact ⟨hR, hs'⟩

theorem sees_neg {W V : Model k K} {β : IdealSheaf k K} {p : IdealQuotientPresentation k K} (hs : SeesPresentation W β V p) : SeesPresentation W β V p.neg :=
  ⟨⟨hs.1.2.1, hs.1.1, hs.1.2.2⟩, fun R hR => ⟨(hs.2 R hR).2, (hs.2 R hR).1⟩⟩

end

section
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]

theorem le_normalize (B : Subalgebra k K) : B ≤ normalization B := by
  intro x hx
  apply Algebra.subset_adjoin
  show IsIntegral B x
  have : x = algebraMap B K ⟨x, hx⟩ := rfl
  rw [this]
  exact isIntegral_algebraMap

theorem pull_eq_span_of_mem_nbl {V : Model k K} (hV : IsNormalVariety V) {J : IdealSheaf k K} {R' : Subalgebra k K}
    (hR' : R' ∈ normalizedBlowup V J) : ∃ R ∈ V, Dominates R' R ∧ ∃ j ∈ J R, j ≠ 0 ∧ pullback V J R' = spanIn R' {j} := by
  obtain ⟨R, hR, j, hj, hj0, A, hA, hR'A, hd⟩ := hR'
  refine ⟨R, hR, hd, j, hj, hj0, ?_⟩
  have hloc : IsLocalSubalgebra R' := isLocalSubalgebra_of_mem_spec hR'A
  have hAR' : A ≤ R' := GluingDivisorData.le_of_mem_spec hR'A
  rw [pull_eq_spanIn hV J hR hloc hd]
  apply le_antisymm
  · unfold spanIn
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    refine Submodule.span_le.2 ?_ hx
    intro f hf
    rw [SetLike.mem_coe, Submodule.mem_span_singleton]
    have hfj : f / j ∈ R' := by
      apply hAR'
      rw [hA]
      apply le_normalize
      apply Algebra.subset_adjoin
      exact Or.inr ⟨f, hf, rfl⟩
    refine ⟨⟨f / j, hfj⟩, ?_⟩
    rw [Subalgebra.smul_def, smul_eq_mul]
    show f / j * j = f
    field_simp
  · unfold spanIn
    intro x hx
    rw [SetLike.mem_coe] at hx ⊢
    refine Submodule.span_le.2 ?_ hx
    intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    exact Submodule.subset_span hj

theorem inorm_pos_of_isCosupportedIn {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) {W' V : Model k K}
    (hW' : IsFrameBlowupModel W β W') (hV : IsOpenSubspace V W') {J : IdealSheaf k K} (hJ : IsCoherentIdeal V J) (hc : IsCosupportedIn V J (pullback W β))
    (w : AnalyticFrameLocus W β) {R : Subalgebra k K} (hR : R ∈ V) (hcw : w.pt.HasCenter R) : 0 < idealNorm V J w.pt :=
  (modelProperties k).idealNorm_pos (FrameOfVariety.isModel_of_isFrameBlowupModel hW hβ hW') hV hJ hc ⟨w.2.1.1, w.2.1.2.1, R, hR, hcw⟩

theorem negLogIdealNorm_addIdeal_eq_min {V : Model k K} (hV : IsNormalVariety V) {I J : IdealSheaf k K} (hI : IsCoherentIdeal V I) (hJ : IsCoherentIdeal V J)
    {w : SeminormPoint k K} (hcw : ∃ R ∈ V, w.HasCenter R) (hpI : 0 < idealNorm V I w) (hpJ : 0 < idealNorm V J w) :
    negLogIdealNorm V (addIdeal I J) w = min (negLogIdealNorm V I w) (negLogIdealNorm V J w) := by
  unfold negLogIdealNorm
  rw [((ChartProperties.valuationPointAxioms k).norm_ops hV hI hJ hcw).2.1]
  rcases le_total (idealNorm V I w) (idealNorm V J w) with h | h
  · rw [max_eq_right h, min_eq_right (neg_le_neg (Real.log_le_log hpI h))]
  · rw [max_eq_left h, min_eq_left (neg_le_neg (Real.log_le_log hpJ h))]

theorem negLogIdealNorm_powIdeal {V : Model k K} (hV : IsNormalVariety V) {I : IdealSheaf k K} (hI : IsCoherentIdeal V I) {w : SeminormPoint k K}
    (hcw : ∃ R ∈ V, w.HasCenter R) (n : ℕ) : negLogIdealNorm V (powIdeal I n) w = n * negLogIdealNorm V I w := by
  unfold negLogIdealNorm
  rw [((ChartProperties.valuationPointAxioms k).norm_ops hV hI hI hcw).2.2.1 n, Real.log_pow]
  ring

theorem inorm_powIdeal {V : Model k K} (hV : IsNormalVariety V) {I : IdealSheaf k K} (hI : IsCoherentIdeal V I) {w : SeminormPoint k K}
    (hcw : ∃ R ∈ V, w.HasCenter R) (n : ℕ) : idealNorm V (powIdeal I n) w = idealNorm V I w ^ n :=
  ((ChartProperties.valuationPointAxioms k).norm_ops hV hI hI hcw).2.2.1 n

theorem one_mem_of_negLogIdealNorm_eq_zero {W : Model k K} {β : IdealSheaf k K} (hW : IsNormalVariety W) (hβ : IsCoherentIdeal W β) {W' V : Model k K}
    (hW' : IsFrameBlowupModel W β W') (hV : IsOpenSubspace V W') {J : IdealSheaf k K} (hJ : IsCoherentIdeal V J) (hc : IsCosupportedIn V J (pullback W β))
    {R : Subalgebra k K} (hR : R ∈ V) (h0 : ∀ w : AnalyticFrameLocus W β, w.pt.HasCenter R → negLogIdealNorm V J w.pt = 0) :
    (1 : K) ∈ J R := by
  have hW'v : IsNormalVariety W' := (isFrameBlowupModel_isVariety_modif hW hW').1
  have hVv : IsNormalVariety V := (ChartProperties.normalVarietyProperties k).openVar K V W' hW'v hV ⟨R, hR⟩
  by_cases h1 : (1 : K) ∈ pullback W β R
  · exact one_mem_of_isCosupportedIn hVv hJ hc hR h1
  · have hO : LiesOver V W := fun R₁ hR₁ => (isFrameBlowupModel_isVariety_modif hW hW').2.1 R₁ (hV.1 hR₁)
    obtain ⟨w₀, hw₀t, hw₀c⟩ := (ChartProperties.valuativeCriterion k).ex (Seeing.isPoint_of_mem_isVariety hVv hR)
    obtain ⟨w', hw', -, -, -, hcw'⟩ := exists_isRpow_mem_analyticFrameSet_centre hW hβ hO hR h1 hw₀t hw₀c
    let w : AnalyticFrameLocus W β := ⟨w', hw'⟩
    have hz : -Real.log (idealNorm V J w') = 0 := h0 w hcw'
    have hpos : 0 < idealNorm V J w' := inorm_pos_of_isCosupportedIn hW hβ hW' hV hJ hc w hR hcw'
    have hval : idealNorm V J w' = 1 := by
      have : Real.log (idealNorm V J w') = 0 := by linarith
      rw [← Real.exp_log hpos, this, Real.exp_zero]
    exact (((ChartProperties.valuationPointAxioms k).norm_ops hVv hJ hJ ⟨R, hR, hcw'⟩).2.2.2.2.2.2 R hR hcw').1 hval

theorem isCoherentIdeal_extendByUnitIdeal {V U W : Model k K} (hV : IsOpenSubspace V W) (hU : IsOpenSubspace U W) {c : IdealSheaf k K} (hc : IsCoherentIdeal V c)
    (hsub : ∀ R ∈ V, c R ⊆ R ∧ spanIn R (c R) = c R) (h1 : ∀ R ∈ V ∩ U, (1 : K) ∈ c R) :
    IsCoherentIdeal (V ∪ U) (extendByUnitIdeal V c) := by
  apply (ChartProperties.idealSheafAxioms k).loc
  rintro R (hR | hR)
  · obtain ⟨A, hA, hRA, hAV⟩ := hV.2 R hR
    obtain ⟨S, -, hSA, hf, hS⟩ := hc A hA hAV
    refine ⟨A, S, hA, hRA, ⟨hSA, fun R' hR' => ?_⟩, hf⟩
    unfold extendByUnitIdeal; rw [if_pos (hAV hR')]; exact hS R' hR'
  · by_cases hRV : R ∈ V
    · obtain ⟨A, hA, hRA, hAV⟩ := hV.2 R hRV
      obtain ⟨S, -, hSA, hf, hS⟩ := hc A hA hAV
      refine ⟨A, S, hA, hRA, ⟨hSA, fun R' hR' => ?_⟩, hf⟩
      unfold extendByUnitIdeal; rw [if_pos (hAV hR')]; exact hS R' hR'
    · obtain ⟨A, hA, hRA, hAU⟩ := hU.2 R hR
      refine ⟨A, {1}, hA, hRA, ⟨Set.singleton_subset_iff.2 A.one_mem, fun R' hR' => ?_⟩,
        ⟨1, rfl, one_ne_zero⟩⟩
      rw [spanIn_one]
      unfold extendByUnitIdeal
      split_ifs with h
      · apply le_antisymm (hsub R' h).1
        intro x hx
        rw [← (hsub R' h).2]
        have : x = (⟨x, hx⟩ : R') • (1 : K) := by rw [Subalgebra.smul_def, smul_eq_mul, mul_one]
        rw [this]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (h1 R' ⟨h, hAU hR'⟩))
      · rfl

end

section stage
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}

theorem isCoherentIdeal_of_subset {U V : Model k K} {J : IdealSheaf k K} (hJ : IsCoherentIdeal V J) (hUV : U ⊆ V) : IsCoherentIdeal U J :=
  fun A hA hAU => hJ A hA (hAU.trans hUV)

theorem isCosupportedIn_of_subset {U V : Model k K} {J π : IdealSheaf k K} (hJ : IsCosupportedIn V J π) (hUV : U ⊆ V) : IsCosupportedIn U J π :=
  fun R hR => hJ R (hUV hR)

theorem one_mem_psiThresholds : (1 : ℚ) ∈ psiThresholds := by simp [psiThresholds]
theorem two_mem_psiThresholds : (2 : ℚ) ∈ psiThresholds := by simp [psiThresholds]

variable (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingPairData D X W β)
include hX hF

theorem isVariety_base : IsNormalVariety W := Seeing.isVariety_of_isPrincipalizingBlowupModel hX hF.1

theorem isFrameBlowupModel_normalizedBlowup₀ : IsFrameBlowupModel W β G.normalizedBlowup₀ := ⟨G.modelIdeal₀, G.isFrameSupportedIdeal_isStructure₀.1, rfl⟩

theorem isVariety_normalizedBlowup₀ : IsNormalVariety G.normalizedBlowup₀ := (isFrameBlowupModel_isVariety_modif (isVariety_base hX hF) (isFrameBlowupModel_normalizedBlowup₀ hX hF G)).1

theorem normalizedBlowup₀_over_base : LiesOver G.normalizedBlowup₀ W := (isFrameBlowupModel_isVariety_modif (isVariety_base hX hF) (isFrameBlowupModel_normalizedBlowup₀ hX hF G)).2.1

omit hX hF in
theorem isOpenIn_structureSpace₀ : IsOpenSubspace G.structureSpace₀ G.normalizedBlowup₀ := G.isFrameSupportedIdeal_isStructure₀.2.2.1.1

theorem isOpenIn_chiNonnegPart₀ : IsOpenSubspace G.chiNonnegPart₀ G.normalizedBlowup₀ :=
  isOpenIn_posPart (isVariety_base hX hF) (isVariety_normalizedBlowup₀ hX hF G) (normalizedBlowup₀_over_base hX hF G) (isOpenIn_structureSpace₀ G) G.seeχ₀.1

theorem isOpenIn_Vle {q : ℚ} (hq : q ∈ psiThresholds) : IsOpenSubspace (G.psiLePart q) G.normalizedBlowup₀ :=
  isOpenIn_posPart (isVariety_base hX hF) (isVariety_normalizedBlowup₀ hX hF G) (normalizedBlowup₀_over_base hX hF G) (isOpenIn_structureSpace₀ G) (sees_neg (G.seeψ₀ q hq).1)

theorem isOpenIn_Vge {q : ℚ} (hq : q ∈ psiThresholds) : IsOpenSubspace (G.psiGePart q) G.normalizedBlowup₀ :=
  isOpenIn_posPart (isVariety_base hX hF) (isVariety_normalizedBlowup₀ hX hF G) (normalizedBlowup₀_over_base hX hF G) (isOpenIn_structureSpace₀ G) (G.seeψ₀ q hq).1

theorem isOpenIn_V₀' : IsOpenSubspace G.chiOrPsiLeOnePart G.normalizedBlowup₀ := isOpenIn_union (isOpenIn_chiNonnegPart₀ hX hF G) (isOpenIn_Vle hX hF G one_mem_psiThresholds)

omit hX hF in
theorem chiNonnegPart₀_subset_structureSpace₀ : G.chiNonnegPart₀ ⊆ G.structureSpace₀ := fun _ hR => hR.1
omit hX hF in
theorem vle_subset_structureSpace₀ (q : ℚ) : G.psiLePart q ⊆ G.structureSpace₀ := fun _ hR => hR.1
omit hX hF in
theorem v₀'_subset_structureSpace₀ : G.chiOrPsiLeOnePart ⊆ G.structureSpace₀ := Set.union_subset (chiNonnegPart₀_subset_structureSpace₀ G) (vle_subset_structureSpace₀ G 1)

theorem ψ_le_of_centre_mem_Vle {q : ℚ} (hq : q ∈ psiThresholds) {R : Subalgebra k K} (hR : R ∈ G.psiLePart q) (w : AnalyticFrameLocus W β)
    (hc : w.pt.HasCenter R) : G.ψ w ≤ q := by
  have hW := isVariety_base hX hF
  have hW₀ := isVariety_normalizedBlowup₀ hX hF G
  have hO := normalizedBlowup₀_over_base hX hF G
  obtain ⟨hRV, q', ⟨e₁, e₂, h1, h2, he1, he2, rfl⟩, hq'⟩ := hR
  have hs : SeesPresentation W β G.structureSpace₀ (G.pψ q).neg := sees_neg (G.seeψ₀ q hq).1
  have hRW : R ∈ G.normalizedBlowup₀ := (isOpenIn_structureSpace₀ G).1 hRV
  have hfn := idealQuotientPresentation_fn_eq_log_generators hW hW₀ hO hs.1 w hRW hc he1 he2
  obtain ⟨-, -, hp1, hp2, hdiv⟩ := localEquation_generators_isUnitIn_v_div hW hW₀ hO hs.1 w hRW hc he1 he2
  have hle : w.pt.v (e₁ / e₂) ≤ 1 := (hc.2 _ hq').1
  rw [hdiv, div_le_one hp2] at hle
  have hlog : Real.log (w.pt.v e₁) ≤ Real.log (w.pt.v e₂) := Real.log_le_log hp1 hle
  have hψ := congrFun (G.ψ_fn q hq) w
  have hN : (0 : ℝ) < (G.pψ q).N := by exact_mod_cast hs.1.2.2
  have hneg : (G.pψ q).neg.toFun W β w = - ((G.pψ q).toFun W β w) := by
    simp only [IdealQuotientPresentation.toFun, IdealQuotientPresentation.neg]; ring
  rw [hneg, hψ] at hfn
  have : ((G.pψ q).neg.N : ℝ) = (G.pψ q).N := rfl
  rw [this] at hfn
  nlinarith

end stage

section stageC
variable {k K : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K]
variable {D : Derivation k K K} {X W : Model k K} {β : IdealSheaf k K}
variable (hX : HasCoherentNonGoodLocus D X) (hF : IsFrame D X W β) (G : GluingDivisorData D X W β)
include hX hF

theorem one_mem_Ib_of_mem_Vle_one {R : Subalgebra k K} (hR : R ∈ G.blowupData.pairData.psiLePart 1) : (1 : K) ∈ G.bIdeal R := by
  obtain ⟨-, -, -, -, -, -, -, hIb, -, hcb, hwb⟩ := G.isTauAndBIdeals
  refine one_mem_of_negLogIdealNorm_eq_zero (isVariety_base hX hF) hF.2.1 (isFrameBlowupModel_normalizedBlowup₀ hX hF G.blowupData.pairData) (isOpenIn_structureSpace₀ G.blowupData.pairData) hIb hcb
    (vle_subset_structureSpace₀ G.blowupData.pairData 1 hR) (fun w hc => ?_)
  rw [hwb w ⟨R, vle_subset_structureSpace₀ G.blowupData.pairData 1 hR, hc⟩]
  have h := ψ_le_of_centre_mem_Vle hX hF G.blowupData.pairData one_mem_psiThresholds hR w hc
  rw [Rat.cast_one] at h
  rw [max_eq_left (by linarith), mul_zero, mul_zero]

theorem one_mem_Iτ_of_mem_Vle_one {R : Subalgebra k K} (hR : R ∈ G.blowupData.pairData.psiLePart 1) : (1 : K) ∈ G.Iτ R := by
  obtain ⟨-, -, -, hIτ, -, hcτ, hwτ, -⟩ := G.isTauAndBIdeals
  refine one_mem_of_negLogIdealNorm_eq_zero (isVariety_base hX hF) hF.2.1 (isFrameBlowupModel_normalizedBlowup₀ hX hF G.blowupData.pairData) (isOpenIn_structureSpace₀ G.blowupData.pairData) hIτ hcτ
    (vle_subset_structureSpace₀ G.blowupData.pairData 1 hR) (fun w hc => ?_)
  rw [hwτ w ⟨R, vle_subset_structureSpace₀ G.blowupData.pairData 1 hR, hc⟩]
  have h := ψ_le_of_centre_mem_Vle hX hF G.blowupData.pairData one_mem_psiThresholds hR w hc
  rw [Rat.cast_one] at h
  rw [max_eq_left (by linarith), mul_zero, mul_zero]

omit hX hF in
theorem one_mem_powIdeal {R : Subalgebra k K} {I : IdealSheaf k K} (h : (1 : K) ∈ I R) (n : ℕ) : (1 : K) ∈ powIdeal I n R := by
  unfold powIdeal
  rw [SetLike.mem_coe, ← one_pow n]
  exact Submodule.pow_mem_pow _ (Submodule.subset_span h) n

theorem one_mem_firstCentreIdeal_of_mem_Vle_one {R : Subalgebra k K} (hR : R ∈ G.blowupData.pairData.psiLePart 1) : (1 : K) ∈ G.firstCentreIdeal R :=
  Submodule.subset_span (Or.inr (one_mem_Ib_of_mem_Vle_one hX hF G hR))

theorem one_mem_secondCentreIdeal_of_mem_Vle_one {R : Subalgebra k K} (hR : R ∈ G.blowupData.pairData.psiLePart 1) : (1 : K) ∈ G.secondCentreIdeal R :=
  Submodule.subset_span (Or.inr (one_mem_powIdeal (one_mem_Ib_of_mem_Vle_one hX hF G hR) G.twistExp))

omit hX hF in
theorem isCoherentIdeal_Ib : IsCoherentIdeal G.blowupData.pairData.structureSpace₀ G.bIdeal := G.isTauAndBIdeals.2.2.2.2.2.2.2.1
omit hX hF in
theorem isCosupportedIn_Ib : IsCosupportedIn G.blowupData.pairData.structureSpace₀ G.bIdeal (pullback W β) := G.isTauAndBIdeals.2.2.2.2.2.2.2.2.2.1
omit hX hF in
theorem isCoherentIdeal_Iτ : IsCoherentIdeal G.blowupData.pairData.structureSpace₀ G.Iτ := G.isTauAndBIdeals.2.2.2.1
omit hX hF in
theorem isCosupportedIn_Iτ : IsCosupportedIn G.blowupData.pairData.structureSpace₀ G.Iτ (pullback W β) := G.isTauAndBIdeals.2.2.2.2.2.1
omit hX hF in
theorem principal_Iτ : ∀ R ∈ G.blowupData.pairData.structureSpace₀, IsPrincipalAt G.Iτ R := G.isTauAndBIdeals.2.2.2.2.1
omit hX hF in
theorem m_pos : 0 < G.tauMult := G.isTauAndBIdeals.1

omit hX hF in
theorem isCoherentIdeal_firstCentreIdeal : IsCoherentIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal :=
  ((ChartProperties.idealSheafAxioms k).ops G.isTwistedBracketPower_centre.1 (GluingDivisorData.isCoherentIdeal_of_subset (isCoherentIdeal_Ib G) (chiNonnegPart₀_subset_structureSpace₀ G.blowupData.pairData))).2.1

omit hX hF in
theorem isCoherentIdeal_secondCentreIdeal : IsCoherentIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal :=
  ((ChartProperties.idealSheafAxioms k).ops G.isTwistedBracketPower_twisted.1 (GluingDivisorData.isCoherentIdeal_of_subset (((ChartProperties.idealSheafAxioms k).ops (isCoherentIdeal_Ib G) (isCoherentIdeal_Ib G)).2.2.1 G.twistExp)
    (chiNonnegPart₀_subset_structureSpace₀ G.blowupData.pairData))).2.1

theorem isCosupportedIn_firstCentreIdeal : IsCosupportedIn G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal (pullback W β) :=
  ((ChartProperties.idealSheafAxioms k).ops_cos (Seeing.isOpenIn_self_of_isOpenIn (isOpenIn_chiNonnegPart₀ hX hF G.blowupData.pairData)) (GluingDivisorData.isCoherentIdeal_of_subset (isCoherentIdeal_Ib G) (chiNonnegPart₀_subset_structureSpace₀ G.blowupData.pairData))
    G.isTwistedBracketPower_centre.1 (isCosupportedIn_of_subset (isCosupportedIn_Ib G) (chiNonnegPart₀_subset_structureSpace₀ G.blowupData.pairData))).2.2.1

theorem isCosupportedIn_secondCentreIdeal : IsCosupportedIn G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal (pullback W β) := by
  have hIbχ := GluingDivisorData.isCoherentIdeal_of_subset (isCoherentIdeal_Ib G) (chiNonnegPart₀_subset_structureSpace₀ G.blowupData.pairData)
  have hop := Seeing.isOpenIn_self_of_isOpenIn (isOpenIn_chiNonnegPart₀ hX hF G.blowupData.pairData)
  have hpow := ((ChartProperties.idealSheafAxioms k).ops_cos hop hIbχ hIbχ (isCosupportedIn_of_subset (isCosupportedIn_Ib G) (chiNonnegPart₀_subset_structureSpace₀ G.blowupData.pairData))).2.2.2.1 G.twistExp
  exact ((ChartProperties.idealSheafAxioms k).ops_cos hop (((ChartProperties.idealSheafAxioms k).ops hIbχ hIbχ).2.2.1 G.twistExp) G.isTwistedBracketPower_twisted.1 hpow).2.2.1

theorem subset_and_spanIn_eq_of_isCoherentIdeal {c : IdealSheaf k K} (hc : IsCoherentIdeal G.blowupData.pairData.chiNonnegPart₀ c) :
    ∀ R ∈ G.blowupData.pairData.chiNonnegPart₀, c R ⊆ R ∧ spanIn R (c R) = c R := fun R hR =>
  ⟨((ChartProperties.idealSheafAxioms k).at_pt (Seeing.isOpenIn_self_of_isOpenIn (isOpenIn_chiNonnegPart₀ hX hF G.blowupData.pairData)) hc hR).1,
   ((ChartProperties.idealSheafAxioms k).at_pt (Seeing.isOpenIn_self_of_isOpenIn (isOpenIn_chiNonnegPart₀ hX hF G.blowupData.pairData)) hc hR).2.1⟩

theorem isCoherentIdeal_extendByUnitIdeal_firstCentreIdeal : IsCoherentIdeal G.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) :=
  isCoherentIdeal_extendByUnitIdeal (isOpenIn_chiNonnegPart₀ hX hF G.blowupData.pairData) (isOpenIn_Vle hX hF G.blowupData.pairData one_mem_psiThresholds) (isCoherentIdeal_firstCentreIdeal G) (subset_and_spanIn_eq_of_isCoherentIdeal hX hF G (isCoherentIdeal_firstCentreIdeal G))
    (fun R hR => one_mem_firstCentreIdeal_of_mem_Vle_one hX hF G hR.2)

theorem isCoherentIdeal_extendByUnitIdeal_secondCentreIdeal : IsCoherentIdeal G.blowupData.pairData.chiOrPsiLeOnePart (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal) :=
  isCoherentIdeal_extendByUnitIdeal (isOpenIn_chiNonnegPart₀ hX hF G.blowupData.pairData) (isOpenIn_Vle hX hF G.blowupData.pairData one_mem_psiThresholds) (isCoherentIdeal_secondCentreIdeal G) (subset_and_spanIn_eq_of_isCoherentIdeal hX hF G (isCoherentIdeal_secondCentreIdeal G))
    (fun R hR => one_mem_secondCentreIdeal_of_mem_Vle_one hX hF G hR.2)

theorem isCoherentIdeal_mulIdeal_extendByUnitIdeal_firstCentreIdeal_secondCentreIdeal : IsCoherentIdeal G.blowupData.pairData.chiOrPsiLeOnePart (mulIdeal (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.firstCentreIdeal) (extendByUnitIdeal G.blowupData.pairData.chiNonnegPart₀ G.secondCentreIdeal)) :=
  ((ChartProperties.idealSheafAxioms k).ops (isCoherentIdeal_extendByUnitIdeal_firstCentreIdeal hX hF G) (isCoherentIdeal_extendByUnitIdeal_secondCentreIdeal hX hF G)).1

theorem isVariety_V₀' (hne : G.blowupData.pairData.chiOrPsiLeOnePart.Nonempty) : IsNormalVariety G.blowupData.pairData.chiOrPsiLeOnePart :=
  (ChartProperties.normalVarietyProperties k).openVar K _ _ (isVariety_normalizedBlowup₀ hX hF G.blowupData.pairData) (isOpenIn_V₀' hX hF G.blowupData.pairData) hne

theorem isVariety_Sig' (hne : G.blowupData.pairData.chiOrPsiLeOnePart.Nonempty) : IsNormalVariety G.centreBlowup :=
  ((ChartProperties.normalizedBlowupChartDescription k).var (isVariety_V₀' hX hF G hne) (isCoherentIdeal_mulIdeal_extendByUnitIdeal_firstCentreIdeal_secondCentreIdeal hX hF G)).1

theorem modif_Sig' (hne : G.blowupData.pairData.chiOrPsiLeOnePart.Nonempty) : IsProperBirational G.centreBlowup G.blowupData.pairData.chiOrPsiLeOnePart :=
  ((ChartProperties.normalizedBlowupChartDescription k).var (isVariety_V₀' hX hF G hne) (isCoherentIdeal_mulIdeal_extendByUnitIdeal_firstCentreIdeal_secondCentreIdeal hX hF G)).2.1

omit hX hF in
theorem v₀'_nonempty_of_mem_Sig' {R : Subalgebra k K} (hR : R ∈ G.centreBlowup) : G.blowupData.pairData.chiOrPsiLeOnePart.Nonempty := by
  obtain ⟨R₀, hR₀, -⟩ := hR
  exact ⟨R₀, hR₀⟩

end stageC

end Foliation.Curves.GlobalStep.GluingDivisorData
