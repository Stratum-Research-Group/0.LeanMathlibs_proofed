import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.IdealSheafGenerators
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.IdealSheaf.NormalizationModel
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.BaseChangeComponents.Normalization.FiniteNormalization
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupProperties
open AlgebraicGeometry CategoryTheory
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.AffineSectionsFinite
open Desingularization.SemistableReduction.SchemeModels Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra
universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem isUnitIn_of_le {A R : Subalgebra k K} (h : A ≤ R) {b : K} (hb : Desingularization.LogRegularModels.IsUnitIn A b) : Desingularization.LogRegularModels.IsUnitIn R b :=
  ⟨h hb.1, hb.2.1, h hb.2.2⟩

theorem isLocalizationOf_trans {B A R : Subalgebra k K} (h1 : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalizationOf B A) (h2 : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalizationOf A R) : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalizationOf B R := by
  refine ⟨h1.1.trans h2.1, fun r hr => ?_⟩
  obtain ⟨a, ha, b, hb, hbu, rfl⟩ := h2.2 r hr
  obtain ⟨a1, ha1, a2, ha2, ha2u, rfl⟩ := h1.2 a ha
  obtain ⟨b1, hb1, b2, hb2, hb2u, rfl⟩ := h1.2 b hb
  have ha2R := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.AffineSectionsFinite.isUnitIn_of_le h2.1 ha2u
  have hb2R := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.AffineSectionsFinite.isUnitIn_of_le h2.1 hb2u
  have hb1e : b1 = (b1 / b2) * b2 := by rw [div_mul_cancel₀ _ hb2u.2.1]
  refine ⟨a1 * b2, mul_mem ha1 hb2, a2 * b1, mul_mem ha2 hb1, ?_, ?_⟩
  · rw [hb1e, ← mul_assoc]
    exact Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul (Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul ha2R hbu) hb2R
  · have h0 : b1 ≠ 0 := fun h => hbu.2.1 (by rw [h, zero_div])
    field_simp [ha2u.2.1, hb2u.2.1, h0]

variable [Desingularization.PerfectBaseField k]

theorem exists_finite_span_eq_on_spec_of_fg {A A₀ : Subalgebra k K} {𝒳 : Desingularization.LogRegularModels.Model k K} {𝔰 : Desingularization.LogRegularModels.IdealSheaf k K}
    (hfg : A₀.FG) (hle : A₀ ≤ A) (hloc : ∀ a ∈ A, ∃ c ∈ A₀, ∃ b ∈ A₀, Desingularization.LogRegularModels.IsUnitIn A b ∧ a * b = c)
    (hfrac : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A) (hX : Desingularization.LogRegularModels.IsNormalVariety 𝒳) (hI : Desingularization.LogRegularModels.IsCoherentIdeal 𝒳 𝔰) (hpts : Desingularization.LogRegularModels.spec A ⊆ 𝒳) :
    ∃ T : Set K, T.Finite ∧ T ⊆ A ∧ (∃ f ∈ T, f ≠ 0) ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, 𝔰 R = Desingularization.LogRegularModels.spanIn R T := by
  have hB : Desingularization.SemistableReduction.BirationalAlgebra.SubalgebraSpectrumProperties k := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hV : Desingularization.SemistableReduction.BirationalAlgebra.NormalVarietyProperties k := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalVarietyProperties k
  have hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.normalizationFinite k
  have hfrac0 : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField A₀ := by
    intro z
    obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hfrac z
    obtain ⟨c, hc, d, hd, hdu, hcd⟩ := hloc a ha
    obtain ⟨e, he, f, hf, hfu, hef⟩ := hloc b hb
    refine ⟨c * f, mul_mem hc hf, e * d, mul_mem he hd, ?_, ?_⟩
    · rw [← hef]; exact mul_ne_zero (mul_ne_zero hb0 hfu.2.1) hdu.2.1
    · rw [← hcd, ← hef]; field_simp [hb0, hfu.2.1, hdu.2.1]
  set B₀ := Desingularization.LogRegularModels.normalization A₀ with hB₀def
  have hB₀ : Desingularization.LogRegularModels.IsAffineChart B₀ := (hNF hfg hfrac0).1
  have hA₀B₀ : A₀ ≤ B₀ := fun x hx => Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses.mem_normalization_iff.2 (isIntegral_algebraMap (x := (⟨x, hx⟩ : A₀)))
  have hptA : ∀ R ∈ Desingularization.LogRegularModels.spec A, A ≤ R ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R ∧ Desingularization.SemistableReduction.BirationalAlgebra.IsNormal R := by
    intro R hR
    obtain ⟨Ai, hAi, hRAi, -⟩ := hV.pt hX (hpts hR)
    have h3 := hB.pt ⟨Ai, hAi, hRAi⟩
    exact ⟨((hB.spec_iff).1 hR).2.1, h3.1, h3.2.1⟩
  have hB₀A : B₀ ≤ A := by
    refine Algebra.adjoin_le fun x hx => ?_
    refine (hB.mem_local).2 fun R hR => ?_
    obtain ⟨hAR, -, hN⟩ := hptA R hR
    exact hN x (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.isIntegral_mono (hle.trans hAR) hx)
  have hlocB : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalizationOf B₀ A := by
    refine ⟨hB₀A, fun x hx => ?_⟩
    obtain ⟨c, hc, b, hb, hbu, hxb⟩ := hloc x hx
    exact ⟨c, hA₀B₀ hc, b, hA₀B₀ hb, hbu, by rw [← hxb, mul_div_cancel_right₀ _ hbu.2.1]⟩
  let F : Set K := {f | f ∈ B₀ ∧ f ≠ 0 ∧ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away B₀ f) ⊆ 𝒳}
  have hF : ∀ R ∈ Desingularization.LogRegularModels.spec A, ∃ f ∈ F, Desingularization.LogRegularModels.IsUnitIn R f := by
    intro R hR
    obtain ⟨Ai, hAi, hRAi, hAiX⟩ := hV.pt hX (hpts hR)
    have hRB : R ∈ Desingularization.LogRegularModels.spec B₀ := (hB.spec_iff).2 ⟨((hB.spec_iff).1 hR).1, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.AffineSectionsFinite.isLocalizationOf_trans hlocB ((hB.spec_iff).1 hR).2⟩
    obtain ⟨f, hf, g, hg, hfu, hgu, heq⟩ := hB.refine hB₀ hAi hRB hRAi
    refine ⟨f, ⟨hf, hfu.2.1, ?_⟩, hfu⟩
    rw [heq, (hB.away_chart hAi hg hgu.2.1).2]
    exact fun R' hR' => hAiX hR'.1
  have h1 : (1 : K) ∈ Desingularization.LogRegularModels.spanIn A F := by
    refine (hB.span_local).2 fun R hR => ?_
    obtain ⟨f, hfF, hfu⟩ := hF R hR
    have : ((⟨f⁻¹, hfu.2.2⟩ : R) • f) ∈ Submodule.span R F := Submodule.smul_mem _ _ (Submodule.subset_span hfF)
    rw [Subalgebra.smul_def] at this
    show (1 : K) ∈ (Submodule.span R F : Set K)
    simpa [inv_mul_cancel₀ hfu.2.1] using this
  obtain ⟨h, hh, hhu, hspan⟩ := (hB.span_loc hlocB).1 h1
  rw [mul_one] at hspan
  set C := Desingularization.SemistableReduction.BirationalAlgebra.away B₀ h with hCdef
  have hC := hB.away_chart hB₀ hh hhu.2.1
  have hCX : Desingularization.LogRegularModels.spec C ⊆ 𝒳 := by
    intro R' hR'
    rw [hC.2] at hR'
    obtain ⟨hR'B, hR'u⟩ := hR'
    by_contra hno
    have hnu : ∀ f ∈ F, f ∈ Desingularization.LogRegularModels.nonUnits R' := by
      intro f hf
      refine ⟨((hB.spec_iff).1 hR'B).2.1 hf.1, fun hfu => hno ?_⟩
      have : R' ∈ Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.BirationalAlgebra.away B₀ f) := by rw [(hB.away_chart hB₀ hf.1 hf.2.1).2]; exact ⟨hR'B, hfu⟩
      exact hf.2.2 this
    have hsp : h ∈ Desingularization.LogRegularModels.spanIn R' F := (hB.span_local).1 hspan R' hR'B
    have hsp2 : h ∈ Desingularization.LogRegularModels.spanIn R' (Desingularization.LogRegularModels.nonUnits R') := Submodule.span_mono hnu hsp
    rw [hB.nonU_add ((hB.spec_iff).1 hR'B).1] at hsp2
    exact hsp2.2 hR'u
  obtain ⟨T, hT, hTC, hT0, hJEqSpan⟩ := hI C hC.1 hCX
  have hCA : C ≤ A := Algebra.adjoin_le (Set.union_subset hB₀A (Set.singleton_subset_iff.2 hhu.2.2))
  refine ⟨T, hT, hTC.trans hCA, hT0, fun R hR => hJEqSpan R ?_⟩
  exact hV.chart_mem hX hCX (hpts hR) (hCA.trans (hptA R hR).1)

end

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel S k K)

theorem exists_fg_le_sectionsSubalgebra_of_isAffineOpen {O' : Type u} [CommRing O'] (κ : k →+* O') (pz : S ⟶ Spec (CommRingCat.of O'))
    [LocallyOfFiniteType pz] (heft : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.EssFiniteTypeRingHom κ) (hkc : ∀ c : k, M.baseFunction pz (κ c) = algebraMap k K c)
    {U : S.Opens} (hU : IsAffineOpen U) (hη : genericPoint S ∈ U) :
    ∃ A₀ : Subalgebra k K, A₀.FG ∧ A₀ ≤ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη ∧
      (∀ a ∈ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη, ∃ c ∈ A₀, ∃ b ∈ A₀, Desingularization.LogRegularModels.IsUnitIn (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) b ∧ a * b = c) ∧ Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) := by
  have hft := pz.finiteType_appLE (isAffineOpen_top (Spec (CommRingCat.of O'))) hU (show U ≤ pz ⁻¹ᵁ ⊤ from le_top)
  set β : O' →+* Γ(S, U) := (pz.appLE ⊤ U le_top).hom.comp (Scheme.ΓSpecIso (CommRingCat.of O')).inv.hom with hβ
  have hβft : β.FiniteType := hft.comp (RingHom.FiniteType.of_surjective _ fun y =>
    ⟨(Scheme.ΓSpecIso (CommRingCat.of O')).hom.hom y, by simp⟩)
  have hρβ : ∀ y, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη (β y) = M.baseFunction pz y := by
    intro y
    simp only [Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField, β, RingHom.comp_apply, Scheme.Hom.appLE, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ModelOfFunctionField.baseFunction]
    erw [TopCat.Presheaf.germ_res_apply]
    rfl
  set A := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη with hAdef
  have hA : ∀ y, y ∈ A ↔ ∃ a, Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη a = y := fun y => Iff.rfl
  letI aβ : Algebra O' Γ(S, U) := β.toAlgebra
  obtain ⟨t₁, ht₁⟩ := (show Algebra.FiniteType O' Γ(S, U) from hβft).out
  obtain ⟨t, ht⟩ := heft
  classical
  let A₀ : Subalgebra k K := Algebra.adjoin k
    ((t₁.image (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη) ∪ t.image fun y => Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη (β y) : Finset K) : Set K)
  have hfg : A₀.FG := ⟨_, rfl⟩
  have hle : A₀ ≤ A := by
    refine Algebra.adjoin_le fun x hx => ?_
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h; exact ⟨a, rfl⟩
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 h; exact ⟨_, rfl⟩
  have hcl : ∀ z ∈ Subring.closure (Set.range κ ∪ (t : Set O')), Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη (β z) ∈ A₀ := by
    intro z hz
    induction hz using Subring.closure_induction with
    | mem x hx =>
      rcases hx with ⟨c, rfl⟩ | hx
      · rw [hρβ, hkc]; exact A₀.algebraMap_mem c
      · exact Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
    | zero => rw [map_zero, map_zero]; exact A₀.zero_mem
    | one => rw [map_one, map_one]; exact A₀.one_mem
    | add x y _ _ hx hy => rw [map_add, map_add]; exact A₀.add_mem hx hy
    | neg x _ hx => rw [map_neg, map_neg]; exact A₀.neg_mem hx
    | mul x y _ _ hx hy => rw [map_mul, map_mul]; exact A₀.mul_mem hx hy
  have hone : Desingularization.LogRegularModels.IsUnitIn A (1 : K) := ⟨A.one_mem, one_ne_zero, by rw [inv_one]; exact A.one_mem⟩
  have hloc0 : ∀ a : Γ(S, U), ∃ c ∈ A₀, ∃ b ∈ A₀, Desingularization.LogRegularModels.IsUnitIn A b ∧ Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη a * b = c := by
    intro a
    have ha : a ∈ Algebra.adjoin O' (t₁ : Set Γ(S, U)) := ht₁ ▸ Algebra.mem_top
    induction ha using Algebra.adjoin_induction with
    | mem x hx =>
      exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη x, Algebra.subset_adjoin (Finset.mem_coe.2 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hx))),
        1, A₀.one_mem, hone, mul_one _⟩
    | algebraMap y =>
      obtain ⟨a', ha', b', hb', hu, hyb⟩ := ht y
      refine ⟨_, hcl a' ha', _, hcl b' hb', ?_, ?_⟩
      · obtain ⟨u, rfl⟩ := hu
        have h1 : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη (β u) * Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη (β ↑u⁻¹) = 1 := by
          rw [← map_mul, ← map_mul, Units.mul_inv, map_one, map_one]
        refine ⟨⟨_, rfl⟩, left_ne_zero_of_mul_eq_one h1, ?_⟩
        rw [← eq_inv_of_mul_eq_one_right h1]
        exact ⟨_, rfl⟩
      · show Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη (β y) * Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη (β b') = Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsToField M U hη (β a')
        rw [← map_mul, ← map_mul, hyb]
    | add x y _ _ hx hy =>
      obtain ⟨c1, hc1, b1, hb1, hu1, h1⟩ := hx
      obtain ⟨c2, hc2, b2, hb2, hu2, h2⟩ := hy
      refine ⟨c1 * b2 + c2 * b1, A₀.add_mem (A₀.mul_mem hc1 hb2) (A₀.mul_mem hc2 hb1), b1 * b2, A₀.mul_mem hb1 hb2,
        Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hu1 hu2, ?_⟩
      rw [map_add, ← h1, ← h2]; ring
    | mul x y _ _ hx hy =>
      obtain ⟨c1, hc1, b1, hb1, hu1, h1⟩ := hx
      obtain ⟨c2, hc2, b2, hb2, hu2, h2⟩ := hy
      refine ⟨c1 * c2, A₀.mul_mem hc1 hc2, b1 * b2, A₀.mul_mem hb1 hb2, Desingularization.SemistableReduction.BirationalAlgebra.Localizations.IsUnitIn.mul hu1 hu2, ?_⟩
      rw [map_mul, ← h1, ← h2]; ring
  refine ⟨A₀, hfg, hle, ?_, fun z => ?_⟩
  · rintro _ ⟨a, rfl⟩; exact hloc0 a
  · obtain ⟨a, b, hb, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.SemistableCharts.NormalizationModel.exists_sectionsToField_div_eq M.toModelOfFunctionField hη hU z
    exact ⟨_, (hA _).2 ⟨a, rfl⟩, _, (hA _).2 ⟨b, rfl⟩, hb, rfl⟩

end
end Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.AffineSectionsFinite

namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.AffineSectionsFinite
universe u

theorem existsIdealSheafOfCoherentIdeal : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.ExistsIdealSheafOfCoherentIdeal.{u} := by
  intro k _ _ O' _ _ _ κ Zn _ pn _ _ _ Ks _ _ Mn 𝒳 𝔰 heft hkc _ hX hI hpts
  let M : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SeparatedModel Zn k Ks := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.ofSeparatedOverSpec Mn κ pn hkc
  have hJ : Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.IsFinitelyGeneratedOnAffines M 𝔰 := by
    intro U hU hη
    obtain ⟨A₀, hfg, hle, hloc, hfrac⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.AffineSectionsFinite.exists_fg_le_sectionsSubalgebra_of_isAffineOpen M κ pn heft hkc hU hη
    have hsp : Desingularization.LogRegularModels.spec (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.sectionsSubalgebra M U hη) ⊆ 𝒳 := by
      intro R hR
      obtain ⟨x, -, rfl⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.exists_stalkSubalgebra_eq_of_mem_spec M hU hη hR
      exact hpts x
    obtain ⟨T, hT, hTA, hT0, hJEqSpan⟩ := Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.AffineSectionsFinite.exists_finite_span_eq_on_spec_of_fg hfg hle hloc hfrac hX hI hsp
    exact ⟨T, hT, hTA, hT0, fun x hx => hJEqSpan _ (Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.stalkSubalgebra_mem_spec M hU hx)⟩
  exact ⟨Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.idealSheaf M hJ, fun x => Desingularization.SemistableReduction.FamilyLocalUniformization.NormalizationModels.SectionsSubalgebra.toIdealSheaf_idealSheaf M hJ x⟩

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
