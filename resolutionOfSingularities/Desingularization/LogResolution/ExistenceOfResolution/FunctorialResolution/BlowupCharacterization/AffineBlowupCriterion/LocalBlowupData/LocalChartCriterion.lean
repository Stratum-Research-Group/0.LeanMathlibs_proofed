import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupChartPreimages
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.ReesGrading
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData.ChartRanges
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData.IsomorphismOnCharts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData.LocalBlowupData
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.ChartFractionBasicOpens
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData.LocalChartCriterion
open AlgebraicGeometry CategoryTheory

noncomputable section

universe u

section

variable {X : Scheme.{u}} {R : Type u} [CommRing R] {ρ : X ⟶ Spec (CommRingCat.of R)}
  {ι : Type u} {s : Finset ι} {g : ι → R} {J : Ideal R} {O : ι → X.Opens}

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData.mem_iSup_opensRange_of_generator_notMem (hsurj : Function.Surjective ρ.base) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData ρ s g 1 J O) (c : ↥J)
    (q : Spec (CommRingCat.of (HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading J) (_root_.Desingularization.Blowup.reesGenerator J c))))
    (hq : _root_.Desingularization.Blowup.chartRingHom J c (c : R) ∉ q.asIdeal) :
    (_root_.Desingularization.Blowup.affineBlowupChart J c).base q ∈
      (⨆ a : {a // a ∈ s}, (_root_.Desingularization.Blowup.affineBlowupChart J (D.generatorInIdeal a.2)).opensRange : (_root_.Desingularization.Blowup.affineBlowup J).Opens) := by
  set h' := _root_.Desingularization.Blowup.affineBlowupChart J c ≫ _root_.Desingularization.Blowup.AffineBlowup.toSpec J with hh'
  have hp : ∀ r : R, r ∈ (h'.base q).asIdeal ↔ _root_.Desingularization.Blowup.chartRingHom J c r ∈ q.asIdeal := by
    intro r
    rw [hh', _root_.Desingularization.Blowup.affineBlowupChart_comp_toSpec]
    rfl
  obtain ⟨x, hx⟩ := hsurj (h'.base q)
  obtain ⟨a, ha, hxa⟩ := D.exists_mem_cover x
  have hga : g a ∉ (h'.base q).asIdeal := by
    intro hg
    obtain ⟨t, ht⟩ := D.exists_mul_eq_of_mem a ha c c.2
    have hnot : x ∉ X.basicOpen (_root_.Desingularization.Blowup.sectionsRingHom ρ (O a) (g a)) := by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.mem_basicOpen_specSectionHom_iff _ _ _ hxa, hx]; exact not_not.mpr hg
    have h2 : x ∉ X.basicOpen (_root_.Desingularization.Blowup.sectionsRingHom ρ (O a) (c : R)) := by
      rw [← ht, pow_one, Scheme.basicOpen_mul]; exact fun h => hnot h.1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.mem_basicOpen_specSectionHom_iff _ _ _ hxa, hx, not_not] at h2
    exact hq ((hp c).1 h2)
  have hcart : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor ((_root_.Desingularization.Blowup.specIdealSheaf J).comap h') := by
    rw [hh', Scheme.IdealSheafData.comap_comp]
    exact _root_.Desingularization.Blowup.IsLocallyGeneratedByNonZeroDivisor.comap_of_isOpenImmersion (_root_.Desingularization.Blowup.isLocallyGeneratedByNonZeroDivisor_comap_toSpec J) _
  set f := _root_.Desingularization.Blowup.sectionsRingHom h' ⊤ (g a ^ 1) with hf
  have hV' : IsAffineOpen (Scheme.basicOpen _ f) := (isAffineOpen_top _).basicOpen f
  have hqV : q ∈ Scheme.basicOpen _ f := by
    rw [hf, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.mem_basicOpen_specSectionHom_iff h' ⊤ q trivial, pow_one]; exact hga
  have hex : ∃ V : (Spec (CommRingCat.of (HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading J) (_root_.Desingularization.Blowup.reesGenerator J c)))).affineOpens,
      q ∈ (V : Scheme.Opens _) ∧ ((_root_.Desingularization.Blowup.specIdealSheaf J).comap h').ideal V =
        Ideal.span {_root_.Desingularization.Blowup.sectionsRingHom h' (V : Scheme.Opens _) ((D.generatorInIdeal ha : J) : R)} := by
    refine ⟨⟨_, hV'⟩, hqV, ?_⟩
    have hu : IsUnit (_root_.Desingularization.Blowup.sectionsRingHom h' (Scheme.basicOpen _ f) ((D.generatorInIdeal ha : J) : R)) := by
      rw [_root_.Desingularization.Blowup.sectionsRingHom_restrict h' le_top]
      exact RingedSpace.isUnit_res_basicOpen _ f
    rw [_root_.Desingularization.Blowup.comap_specIdealSheaf_ideal, Ideal.span_singleton_eq_top.2 hu]
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _ (D.generatorInIdeal ha).2) hu
  have hmem := _root_.Desingularization.Blowup.mem_opensRange_affineBlowupChart_of_ideal_eq_span J (_root_.Desingularization.Blowup.affineBlowupChart J c) hcart q
    (D.generatorInIdeal ha) hex
  exact TopologicalSpace.Opens.mem_iSup.2 ⟨⟨a, ha⟩, hmem⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData.iSup_opensRange_eq_top_of_surjective [IsNoetherianRing R] [UniversallyClosed ρ] (hsurj : Function.Surjective ρ.base)
    (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData ρ s g 1 J O) :
    ⨆ a : {a // a ∈ s}, (_root_.Desingularization.Blowup.affineBlowupChart J (D.generatorInIdeal a.2)).opensRange = ⊤ := by
  set V := (⨆ a : {a // a ∈ s}, (_root_.Desingularization.Blowup.affineBlowupChart J (D.generatorInIdeal a.2)).opensRange : (_root_.Desingularization.Blowup.affineBlowup J).Opens) with hV
  have hcl : IsClosed (V : Set (_root_.Desingularization.Blowup.affineBlowup J)) := by rw [hV, D.iSup_opensRange_eq_range]; exact D.isClosed_range_toAffineBlowup
  rw [eq_top_iff]
  intro b _
  obtain ⟨c, hc⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IntegralClosurePowers.exists_mem_opensRange_chart J b
  obtain ⟨q, rfl⟩ := hc
  by_contra hb
  have ho : IsOpen ((_root_.Desingularization.Blowup.affineBlowupChart J c).base ⁻¹' (V : Set (_root_.Desingularization.Blowup.affineBlowup J))ᶜ) :=
    hcl.isOpen_compl.preimage (_root_.Desingularization.Blowup.affineBlowupChart J c).base.hom.continuous
  obtain ⟨_, ⟨x, rfl⟩, hqx, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open (a := q) hb ho
  have hγ := _root_.Desingularization.Blowup.chartRingHom_mem_nonZeroDivisors J c
  have hnil : ¬ IsNilpotent (x * _root_.Desingularization.Blowup.chartRingHom J c (c : R)) := by
    rintro ⟨n, hn⟩
    rw [mul_pow] at hn
    have hx0 : x ^ n = 0 := (mem_nonZeroDivisors_iff.mp (_root_.pow_mem hγ n)).2 _ hn
    exact hqx (q.isPrime.mem_of_pow_mem n (hx0 ▸ q.asIdeal.zero_mem))
  obtain ⟨P, hP, hxP⟩ : ∃ P : Ideal (HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading J) (_root_.Desingularization.Blowup.reesGenerator J c)),
      P.IsPrime ∧ x * _root_.Desingularization.Blowup.chartRingHom J c (c : R) ∉ P := by
    by_contra h
    push Not at h
    exact hnil (nilpotent_iff_mem_prime.2 h)
  let q' : PrimeSpectrum (HomogeneousLocalization.Away (_root_.Desingularization.Blowup.reesGrading J) (_root_.Desingularization.Blowup.reesGenerator J c)) := ⟨P, hP⟩
  have hq'x : q' ∈ PrimeSpectrum.basicOpen x := fun h => hxP (P.mul_mem_right _ h)
  have hq'γ : _root_.Desingularization.Blowup.chartRingHom J c (c : R) ∉ q'.asIdeal := fun h => hxP (P.mul_mem_left _ h)
  exact hsub hq'x (D.mem_iSup_opensRange_of_generator_notMem hsurj c q' hq'γ)

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.local_chart_criterion : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalChartCriterionForBlowup.{u} := by
  intro X R _ _ ρ _ ι s g J O hsurj hgJ hO hcov hα h6 hc1 hc2 h4 hbo
  have D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData ρ s g 1 J O :=
    { exponent_pos := one_pos
      span_pow_le := by
        rw [pow_one, Ideal.span_le]
        rintro _ ⟨a, ha, rfl⟩
        exact hgJ a ha
      isAffineOpen := hO
      exists_mem_cover := hcov
      mem_nonZeroDivisors := hα
      exists_mul_eq_generator := h6
      exists_mul_eq_of_mem := fun a ha j hj => by simpa only [pow_one] using hc1 a ha j hj
      mem_closure := fun a ha c => by simpa only [pow_one] using hc2 a ha c
      exists_pow_mul_eq_zero := h4
      basicOpen_le := hbo }
  exact D.isBlowupAlong_of_iSup_eq_top (D.iSup_opensRange_eq_top_of_surjective hsurj)

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.isBlowupAlong_of_local_chart_data : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.LocalChartCriterionForBlowup.{u} := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.local_chart_criterion

end

end
end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BlowupCharacterization.AffineBlowupCriterion.LocalBlowupData.LocalChartCriterion
