import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.NormalizedResidueSpace
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.LevelIdeals.InducedSeries Desingularization.SemistableReduction.LevelIdeals.WeightGrading Desingularization.SemistableReduction.LevelIdeals.VerticalResolutionHypotheses

variable {kk : Type u} [Field kk] {g : RankOneBase kk}

theorem mapsCoeffsInto_span_of_forall_hasCoeffsIn {K' : Type u} [Field K'] [Algebra kk K'] {N : ℕ} (τ : K' →ₐ[kk] MvPowerSeries (Fin N) K') {R' : Subalgebra kk K'}
    (hR' : Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs τ (R' : Set K')) {T : Set K'} (hT : ∀ w ∈ T, Desingularization.SemistableReduction.BallPresentations.HasCoeffsIn (Desingularization.LogRegularModels.spanIn R' T) (τ w)) :
    Desingularization.SemistableReduction.BallFamilies.PreservesCoeffs τ (Desingularization.LogRegularModels.spanIn R' T) := by
  intro z hz
  unfold Desingularization.LogRegularModels.spanIn at hz
  induction hz using Submodule.span_induction with
  | mem w hw => exact hT w hw
  | zero =>
    intro d
    rw [map_zero, map_zero]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    intro d
    rw [map_add, map_add]
    exact Submodule.add_mem _ (hx d) (hy d)
  | smul a w _ hw =>
    intro d
    rw [Subalgebra.smul_def, smul_eq_mul, map_mul, coeff_mul]
    refine Submodule.sum_mem _ fun p _ => ?_
    have hmem := Submodule.smul_mem _ (⟨coeff p.1 (τ a), hR' a a.2 p.1⟩ : R') (hw p.2)
    simpa [Subalgebra.smul_def] using hmem

theorem radical_eq_of_one_mem {K' : Type u} [Field K'] [Algebra kk K'] {R' : Subalgebra kk K'} {T : Set K'} (h1 : (1 : K') ∈ T) :
    Desingularization.LogRegularModels.radical R' T = (R' : Set K') := by
  ext f
  constructor
  · exact fun h => h.1
  · intro hf
    refine ⟨hf, 1, ?_⟩
    rw [pow_one]
    have hmem : (⟨f, hf⟩ : R') • (1 : K') ∈ Submodule.span R' T :=
      Submodule.smul_mem _ _ (Submodule.subset_span h1)
    show f ∈ Submodule.span R' T
    simpa [Subalgebra.smul_def] using hmem

section
variable {A : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LocalizedFrame g.vE} {L : FunctionFieldForm g A.K} {ξ : Subalgebra L.valuation.integer L.FormField} {Y : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace L.valuation L.FormField}
  {K' : Type u} [Field K'] [Algebra kk K'] {ρ : ξ →+* K'} {tor' : Desingularization.SemistableReduction.BallPresentations.LocalPresentation kk K'} {φ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf L.valuation L.FormField}

theorem exists_chart_cover_of_invariant (hInv : IsCoveredByGradedCharts A L Y) : ∀ S ∈ Y, ∃ O, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart O ∧ S ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec O ⊆ Y := by
  intro S hS
  obtain ⟨O, h1, -, h3, h4⟩ := hInv S hS
  exact ⟨O, h1, h3, h4⟩

theorem isInvariantIdeal_residueIdeal (hBk : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (hTk : Desingularization.SemistableReduction.BallFamilies.HasTorusPresentations kk) (hBL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hInv : IsCoveredByGradedCharts A L Y) (hRC1 : UniqueBelowOfIsLocal Y ρ)
    (hφ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf Y φ) (hSt : IsStrictlyStable A L Y φ) (hind : InducesReducedPresentation ρ A.c.tor tor') (hfr) (hIS : (imageGrading hind hfr).IsCoveredByInvariantCharts (normalizedResidueSpace Y ρ))
    (hId : Desingularization.LogRegularModels.IsCoherentIdeal (normalizedResidueSpace Y ρ) (residueIdeal Y ρ φ)) : (imageGrading hind hfr).IsInvariantIdeal (normalizedResidueSpace Y ρ) (residueIdeal Y ρ φ) := by
  have hT := isTorusPresentation_of_induces hind hfr
  refine (hTk.invIdl_iff hT hIS hId).2 fun R' hR' => ?_
  obtain ⟨R, hb, -⟩ := id hR'
  rw [residueIdeal_eq_span_of_below hBk hRC1 hR' hb]
  apply mapsCoeffsInto_span_of_forall_hasCoeffsIn tor'.τ (hTk.keeps_sp hT hIS R' hR')
  rintro w ⟨f, hf, rfl⟩ d
  have hsub := ideal_subset_of_mem hBL hφ (exists_chart_cover_of_invariant hInv) hb.1
  obtain ⟨c, hc, e⟩ := IsInducedPresentation.coeff_expand_mem_map (subalgebraToField_injective L ξ) ((induces_iff_induces_comp_inclusion ρ _ _).1 hind) {c : ξ | (c : L.FormField) ∈ φ R} f (fun d => by
      obtain ⟨c, hc, e⟩ := hSt R hb.1 A.c.tor (Or.inl rfl) (f : L.FormField) hf d
      exact ⟨⟨c, hb.2.1 (hsub hc)⟩, hc, e⟩) d
  rw [e]
  exact Submodule.subset_span ⟨c, hc, rfl⟩

theorem principal_residueIdeal (hBk : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (hBL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hInv : IsCoveredByGradedCharts A L Y) (hRC1 : UniqueBelowOfIsLocal Y ρ) (hφ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf Y φ)
    (hP : ∀ R ∈ Y, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt φ R) : ∀ R' ∈ normalizedResidueSpace Y ρ, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (residueIdeal Y ρ φ) R' := by
  intro R' hR'
  obtain ⟨R, hb, -⟩ := id hR'
  obtain ⟨g0, hg0⟩ := hP R hb.1
  have hsub := ideal_subset_of_mem hBL hφ (exists_chart_cover_of_invariant hInv) hb.1
  have hg0R : g0 ∈ R := hsub (by rw [hg0]; exact Submodule.subset_span rfl)
  refine ⟨ρ ⟨g0, hb.2.1 hg0R⟩, ?_⟩
  rw [residueIdeal_eq_span_of_below hBk hRC1 hR' hb, hg0, spanIn_imageSet_span_eq hb.2.1 hb.2.2.1 (Set.singleton_subset_iff.2 hg0R)]
  congr 1
  ext z
  constructor
  · rintro ⟨f, hf, rfl⟩
    rw [Set.mem_singleton_iff] at hf ⊢
    exact congrArg ρ (Subtype.ext hf)
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    exact ⟨⟨g0, hb.2.1 hg0R⟩, Set.mem_singleton _, hz.symm⟩

theorem hasLogCoordinates_residueIdeal_of_one_mem (hρ : IsResidueMap L ξ ρ) (hBk : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties kk) (hBL : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties L.valuation) (hInv : IsCoveredByGradedCharts A L Y) (hRC1 : UniqueBelowOfIsLocal Y ρ)
    (hφ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf Y φ) (hP : ∀ R ∈ Y, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsPrincipalAt φ R)
    (hCR : ∀ R' ∈ normalizedResidueSpace Y ρ, ∀ R, LiesOverLevelPoint Y ρ R' R → (1 : L.FormField) ∈ φ R → Desingularization.LogRegularModels.IsLogRegular (fun _ => ({1} : Set K')) R') :
    ∀ R' ∈ normalizedResidueSpace Y ρ, (1 : K') ∈ residueIdeal Y ρ φ R' → Desingularization.LogRegularModels.IsLogRegular (residueIdeal Y ρ φ) R' := by
  intro R' hR' h1
  have h1o := h1
  obtain ⟨R, hb, -⟩ := id hR'
  have hloc' := isLocal_of_mem_residueSpace hBk hR'
  rw [residueIdeal_eq_span_of_below hBk hRC1 hR' hb] at h1
  have hsub := ideal_subset_of_mem hBL hφ (exists_chart_cover_of_invariant hInv) hb.1
  obtain ⟨O, -, -, hRO, -⟩ := hInv R hb.1
  have hlocR : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsLocalSubalgebra R := (hBL.spec_iff.1 hRO).1
  have hex : ∃ f : ξ, (f : L.FormField) ∈ φ R ∧ ρ f ∉ Desingularization.LogRegularModels.nonUnits R' := by
    by_contra hne
    push_neg at hne
    have hs : imageSet ρ (φ R) ⊆ Desingularization.LogRegularModels.nonUnits R' := by
      rintro _ ⟨f, hf, rfl⟩
      exact hne f hf
    have h1' : (1 : K') ∈ Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.nonUnits R') := Submodule.span_mono hs h1
    rw [hBk.nonU_add hloc'] at h1'
    exact h1'.2 ⟨R'.one_mem, one_ne_zero, by simpa using R'.one_mem⟩
  obtain ⟨f, hfφ, hfu⟩ := hex
  have hfR : (f : L.FormField) ∈ R := hsub hfφ
  have hUi : Desingularization.LogRegularModels.IsUnitIn (imageSubalgebra ρ R) (ρ f) := by
    by_contra hn
    exact hfu (hb.2.2.2 ⟨mem_imageSubalgebra _ hfR, hn⟩)
  obtain ⟨f', hf'R, hf'e⟩ := exists_eq_residue_of_mem_residueImage hρ hb.2.1 hUi.2.2
  set x : ξ := 1 - f * f' with hx
  have hρ1 : ρ x = 0 := by
    rw [hx, RingHom.map_sub, map_one, map_mul, hf'e, mul_inv_cancel₀ hUi.2.1, sub_self]
  have hm : (x : L.FormField) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.nonunitsIn ξ := (hρ.ker x).1 hρ1
  have hxc : (x : L.FormField) = 1 - (f : L.FormField) * f' := by rw [hx]; push_cast; ring
  have hxR : (x : L.FormField) ∈ R := by
    rw [hxc]
    exact R.sub_mem R.one_mem (R.mul_mem hfR hf'R)
  rcases hlocR _ hxR with hu | hu
  · exact absurd ⟨hm.1, hu.2.1, hb.2.1 hu.2.2⟩ hm.2
  · have e : (1 : L.FormField) - (x : L.FormField) = f * f' := by rw [hxc]; ring
    rw [e] at hu
    have hf0 : (f : L.FormField) ≠ 0 := left_ne_zero_of_mul hu.2.1
    have hf'0 : (f' : L.FormField) ≠ 0 := right_ne_zero_of_mul hu.2.1
    have hfinv : (f : L.FormField)⁻¹ ∈ R := by
      have he : (f : L.FormField)⁻¹ = f' * ((f : L.FormField) * f')⁻¹ := by field_simp
      rw [he]
      exact R.mul_mem hf'R hu.2.2
    have h1R : (1 : L.FormField) ∈ φ R := by
      obtain ⟨g0, hg0⟩ := hP R hb.1
      rw [hg0] at hfφ ⊢
      have hmem := Submodule.smul_mem _ (⟨(f : L.FormField)⁻¹, hfinv⟩ : R) hfφ
      show (1 : L.FormField) ∈ Submodule.span R {g0}
      simpa [Subalgebra.smul_def, inv_mul_cancel₀ hf0] using hmem
    obtain ⟨C⟩ := hCR R' hR' R hb h1R
    obtain ⟨a₀, ha₀, hb₀, hr⟩ := C.bdry
    refine ⟨{ C with bdry := ⟨a₀, ha₀, hb₀, ?_⟩ }⟩
    rw [radical_eq_of_one_mem h1o]
    rw [radical_eq_of_one_mem (Set.mem_singleton (1 : K'))] at hr
    exact hr
end

end Desingularization.SemistableReduction.LevelIdeals
