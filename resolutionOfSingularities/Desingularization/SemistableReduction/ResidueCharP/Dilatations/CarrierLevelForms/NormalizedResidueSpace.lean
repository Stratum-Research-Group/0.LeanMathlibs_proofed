import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.ImageGrading
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelIdeals.InducedSeries Desingularization.SemistableReduction.LevelIdeals.WeightGrading Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField} {Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField}
  {K' : Type u} [Field K'] [Algebra kk K'] {ρ : ξ →+* K'}

abbrev UniqueBelowOfIsLocal (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ρ : ξ →+* K') : Prop :=
  ∀ R' R₁ R₂, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' → LiesOverLevelPoint Y ρ R' R₁ → LiesOverLevelPoint Y ρ R' R₂ → R₁ = R₂

abbrev ChartImageNormalizeSpec (Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField) (ρ : ξ →+* K') : Prop :=
  ∀ O, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O ⊆ Y → O ≤ ξ → Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalizationOf O ξ ∧ Desingularization.LogRegularModels.IsAffineChart (Desingularization.LogRegularModels.normalization (imageSubalgebra ρ O)) ∧
      ∀ R', R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (imageSubalgebra ρ O)) ↔ R' ∈ normalizedResidueSpace Y ρ ∧ ∃ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O, LiesOverLevelPoint Y ρ R' R

theorem isLocal_of_mem_residueSpace (hBk : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) {R' : Subalgebra kk K'} (h : R' ∈ normalizedResidueSpace Y ρ) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R' := by
  obtain ⟨R, -, hs⟩ := h
  exact (hBk.spec_iff.1 hs).1

theorem residueIdeal_eq_span_of_below (hBk : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (hRC1 : UniqueBelowOfIsLocal Y ρ) {R' : Subalgebra kk K'} (hR' : R' ∈ normalizedResidueSpace Y ρ) {R : Subalgebra L.valuation.integer L.FormField}
    (hb : LiesOverLevelPoint Y ρ R' R) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField) : residueIdeal Y ρ J R' = Desingularization.LogRegularModels.spanIn R' (imageSet ρ (J R)) :=
  residueIdeal_eq_spanIn_imageSet (fun R₂ h2 => hRC1 R' R₂ R (isLocal_of_mem_residueSpace hBk hR') h2 hb) hb J

theorem dominates_trans {k₀ K₀ : Type u} [Field k₀] [Field K₀] [Algebra k₀ K₀] {R₁ R₂ R₃ : Subalgebra k₀ K₀}
    (h1 : Desingularization.LogRegularModels.Dominates R₁ R₂) (h2 : Desingularization.LogRegularModels.Dominates R₂ R₃) : Desingularization.LogRegularModels.Dominates R₁ R₃ := ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem residueImage_le_normalize {O : Subalgebra L.valuation.integer L.FormField} : imageSubalgebra ρ O ≤ Desingularization.LogRegularModels.normalization (imageSubalgebra ρ O) := by
  intro z hz
  apply Algebra.subset_adjoin
  simpa using isIntegral_algebraMap (R := imageSubalgebra ρ O) (A := K') (x := ⟨z, hz⟩)

theorem residueIdeal_eq_span_image_of_span_on_chart (hBk : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (hBL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hRC1 : UniqueBelowOfIsLocal Y ρ) (hRC2 : ChartImageNormalizeSpec Y ρ) {O : Subalgebra L.valuation.integer L.FormField}
    (hOc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O) (hOY : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O ⊆ Y) (hOξ : O ≤ ξ) {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} {S : Set L.FormField} (hSO : S ⊆ O)
    (hJ : ∀ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O, J R = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S) :
    ∀ R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (imageSubalgebra ρ O)), residueIdeal Y ρ J R' = Desingularization.LogRegularModels.spanIn R' (imageSet ρ S) := by
  intro R' hR'
  obtain ⟨hX, R, hRO, hb⟩ := ((hRC2 O hOc hOY hOξ).2.2 R').1 hR'
  rw [residueIdeal_eq_span_of_below hBk hRC1 hX hb, hJ R hRO]
  exact spanIn_imageSet_span_eq hb.2.1 hb.2.2.1 (hSO.trans (hBL.spec_iff.1 hRO).2.1)

theorem ideal_subset_of_mem {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} (hBL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hJ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf Y J)
    (hcov : ∀ S ∈ Y, ∃ O, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O ∧ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O ⊆ Y) {R : Subalgebra L.valuation.integer L.FormField} (hR : R ∈ Y) :
    J R ⊆ R := by
  obtain ⟨O, hOc, hRO, hOY⟩ := hcov R hR
  obtain ⟨S, -, hSO, -, hJS⟩ := hJ O hOc hOY
  rw [hJS R hRO]
  have hOR := (hBL.spec_iff.1 hRO).2.1
  intro x hx
  unfold Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact hOR (hSO hy)
  | zero => exact R.zero_mem
  | add y z _ _ hy hz => exact R.add_mem hy hz
  | smul a y _ hy =>
    rw [Subalgebra.smul_def, smul_eq_mul]
    exact R.mul_mem a.2 hy
end

section
variable {K : Type u} [Field K] [Algebra g.Eb K] {L : FunctionFieldForm g K} {ξ : Subalgebra L.valuation.integer L.FormField} {Y W : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField}
  {K' : Type u} [Field K'] [Algebra kk K'] {ρ : ξ →+* K'}

theorem isNormalVariety_normalizedResidueSpace (hBk : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (hBL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hVL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation) (hW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety W)
    (hYW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsOpenSubspace Y W) (hξ : ξ ∈ Y) (hRC1 : UniqueBelowOfIsLocal Y ρ) (hRC2 : ChartImageNormalizeSpec Y ρ) : Desingularization.LogRegularModels.IsNormalVariety (normalizedResidueSpace Y ρ) := by
  classical
  let ι := {O : Subalgebra L.valuation.integer L.FormField // Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O ⊆ Y}
  obtain ⟨s, hs, hU⟩ := hVL.subcover (ι := ι) (fun i => Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec i.1) hW
    (fun i => ⟨i.2.2.trans hYW.1, fun R hR => ⟨i.1, i.2.1, hR, subset_rfl⟩⟩)
  have hcov : ∀ R ∈ Y, ∃ i ∈ s, R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec i.1 := by
    intro R hR
    obtain ⟨A₀, hA₀, hRA, hAY⟩ := hYW.2 R hR
    have : R ∈ ⋃ i : ι, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec i.1 := Set.mem_iUnion.2 ⟨⟨A₀, hA₀, hAY⟩, hRA⟩
    rw [hU] at this
    simp only [Set.mem_iUnion, exists_prop] at this
    exact this
  refine ⟨⟨(fun i : ι => Desingularization.LogRegularModels.normalization (imageSubalgebra ρ i.1)) '' {i | i ∈ s ∧ i.1 ≤ ξ}, (hs.subset (t := {i | i ∈ s ∧ i.1 ≤ ξ}) (by intro i hi; exact hi.1)).image _, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨i, his, hξi⟩ := hcov ξ hξ
    exact ⟨_, i, ⟨his, (hBL.spec_iff.1 hξi).2.1⟩, rfl⟩
  · rintro _ ⟨i, ⟨-, hiξ⟩, rfl⟩
    exact (hRC2 i.1 i.2.1 i.2.2 hiξ).2.1
  · ext R'
    simp only [Set.mem_iUnion, Set.mem_image, exists_prop]
    constructor
    · intro hR'
      obtain ⟨R, hb, -⟩ := id hR'
      obtain ⟨i, his, hRi⟩ := hcov R hb.1
      have hiξ : i.1 ≤ ξ := (hBL.spec_iff.1 hRi).2.1.trans hb.2.1
      exact ⟨_, ⟨i, ⟨his, hiξ⟩, rfl⟩, ((hRC2 i.1 i.2.1 i.2.2 hiξ).2.2 R').2 ⟨hR', R, hRi, hb⟩⟩
    · rintro ⟨_, ⟨i, ⟨-, hiξ⟩, rfl⟩, h⟩
      exact (((hRC2 i.1 i.2.1 i.2.2 hiξ).2.2 R').1 h).1
  · intro R₁' h1 R₂' h2 O' hval hD1 hD2
    obtain ⟨R₁, hb1, hs1⟩ := h1
    obtain ⟨R₂, hb2, hs2⟩ := h2
    have hloc : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra O' := (hBk.val hval).1
    have e : R₁ = R₂ := hRC1 O' R₁ R₂ hloc ⟨hb1.1, hb1.2.1, dominates_trans hD1 hb1.2.2⟩ ⟨hb2.1, hb2.2.1, dominates_trans hD2 hb2.2.2⟩
    subst e
    have hle : Desingularization.LogRegularModels.normalization (imageSubalgebra ρ R₁) ≤ O' := (hBk.spec_iff.1 hs1).2.1.trans hD1.1
    exact (hBk.centre hloc hle).unique ⟨hs1, hD1⟩ ⟨hs2, hD2⟩

variable {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} {ξ : Subalgebra L.valuation.integer L.FormField} {Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField}
  {ρ : ξ →+* K'} {tor' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'}

theorem invSpace_residueSpace (hρ : IsResidueMap L ξ ρ) (hNIk : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationInvariant kk) (hBL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hInv : IsCoveredByGradedCharts A L Y) (hRC2 : ChartImageNormalizeSpec Y ρ)
    (hind : InducesReducedPresentation ρ A.c.tor tor') (hfr) : (imageGrading hind hfr).IsCoveredByInvariantCharts (normalizedResidueSpace Y ρ) := by
  intro R' hR'
  obtain ⟨R, hb, -⟩ := id hR'
  obtain ⟨O, hOc, hOg, hRO, hOY⟩ := hInv R hb.1
  have hOξ : O ≤ ξ := (hBL.spec_iff.1 hRO).2.1.trans hb.2.1
  obtain ⟨hlo, hch, hiff⟩ := hRC2 O hOc hOY hOξ
  refine ⟨_, hch, ?_, (hiff R').2 ⟨hR', R, hRO, hb⟩, fun R₁' h1 => ((hiff R₁').1 h1).1⟩
  have hI : (imageGrading hind hfr).IsInvariant (imageSubalgebra ρ O) := by
    intro z hz
    obtain ⟨f, hf, rfl⟩ := exists_eq_residue_of_mem_residueImage hρ hOξ hz
    exact residue_mem_iSup_weightSubmodule_inf_residueImage hind hOg hOξ f hf
  exact hNIk hI (fg_residueImage_of_fg hρ hOc.1 hOξ) (isFrac_residueImage_of_isLocalization hρ hlo)

theorem isIdeal_residueIdeal_of_one_mem (hρ : IsResidueMap L ξ ρ) (hBk : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (hIk : Desingularization.SemistableReduction.BirationalAlgebra.CoherentIdealProperties kk) (hBL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hVL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.VarietyProperties L.valuation)
    {W : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField} (hW : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety W) (hYW : Y ⊆ W) (hξ : ξ ∈ Y) (hInv : IsCoveredByGradedCharts A L Y) (hRC1 : UniqueBelowOfIsLocal Y ρ) (hRC2 : ChartImageNormalizeSpec Y ρ)
    {φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField} (hφ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf Y φ) (h1 : (1 : L.FormField) ∈ φ ξ) : Desingularization.LogRegularModels.IsCoherentIdeal (normalizedResidueSpace Y ρ) (residueIdeal Y ρ φ) := by
  apply hIk.loc
  intro R' hR'
  obtain ⟨R, hb, -⟩ := id hR'
  obtain ⟨O, hOc, -, hRO, hOY⟩ := hInv R hb.1
  have hOξ : O ≤ ξ := (hBL.spec_iff.1 hRO).2.1.trans hb.2.1
  obtain ⟨-, hch, hiff⟩ := hRC2 O hOc hOY hOξ
  obtain ⟨S, -, hSO, -, hJS⟩ := hφ O hOc hOY
  refine ⟨_, imageSet ρ S, hch, (hiff R').2 ⟨hR', R, hRO, hb⟩, ⟨?_, residueIdeal_eq_span_image_of_span_on_chart hBk hBL hRC1 hRC2 hOc hOY hOξ hSO hJS⟩, ?_⟩
  · rintro z ⟨f, hf, rfl⟩
    exact residueImage_le_normalize (mem_imageSubalgebra _ (hSO hf))
  · have hξO : ξ ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O := hVL.chart_mem hW (hOY.trans hYW) (hYW hξ) hOξ
    have hlocξ : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra ξ := (hBL.spec_iff.1 hξO).1
    by_contra hne
    push_neg at hne
    have hsub : S ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := fun s hs => (hρ.ker ⟨s, hOξ (hSO hs)⟩).1 (hne _ ⟨⟨s, hOξ (hSO hs)⟩, hs, rfl⟩)
    have h1' : (1 : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span ξ (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ) := by
      rw [hJS ξ hξO] at h1
      exact Submodule.span_mono hsub h1
    rw [hBL.nonU_add hlocξ] at h1'
    exact h1'.2 ⟨ξ.one_mem, one_ne_zero, by simpa using ξ.one_mem⟩
end

end Desingularization.SemistableReduction.LevelIdeals
