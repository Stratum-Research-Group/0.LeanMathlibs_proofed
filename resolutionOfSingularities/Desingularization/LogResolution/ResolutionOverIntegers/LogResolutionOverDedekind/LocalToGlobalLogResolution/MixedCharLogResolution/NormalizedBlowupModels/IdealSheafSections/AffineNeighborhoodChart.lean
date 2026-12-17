import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.StalkImageRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.VarietyValuativeSeparation
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ChartLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.NormalizedBlowupPropositions
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.VarietyCharts (stalkToField stalkToFunctionField_germ point_eq_stalkImage stalkEquivImage)

universe u

namespace FunctionFieldModels.AffineSectionSubalgebra

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S] (M : FunctionFieldModel S k K)

theorem genericPoint_mem_of_mem {U : S.Opens} {x : S} (hx : x ∈ U) : genericPoint S ∈ U :=
  ((genericPoint_spec S).mem_open_set_iff U.isOpen).mpr ⟨x, trivial, hx⟩

noncomputable def sectionsToField (U : S.Opens) (h : genericPoint S ∈ U) : Γ(S, U) →+* K :=
  M.φ.comp (S.presheaf.germ U (genericPoint S) h).hom

theorem stalkToField_germ (U : S.Opens) (x : S) (hx : x ∈ U) (a : Γ(S, U)) :
    stalkToField M x ((S.presheaf.germ U x hx).hom a) = sectionsToField M U (genericPoint_mem_of_mem hx) a := by
  simp only [stalkToField, sectionsToField, RingHom.comp_apply]
  exact congrArg M.φ (stalkToFunctionField_germ x U hx a)

theorem sectionsToField_injective (U : S.Opens) (h : genericPoint S ∈ U) : Function.Injective (sectionsToField M U h) :=
  M.bij.1.comp (germ_injective_of_isIntegral S _ h)

theorem algebraMap_mem_range_sectionsToField (U : S.Opens) (h : genericPoint S ∈ U) (c : k) : algebraMap k K c ∈ (sectionsToField M U h).range := by
  rw [← M.kcomp c]
  refine ⟨(S.presheaf.map (homOfLE le_top : U ⟶ ⊤).op).hom
    (M.s.appTop.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom c)), ?_⟩
  simp only [sectionsToField, RingHom.comp_apply]
  rw [TopCat.Presheaf.germ_res_apply]

noncomputable def sectionImageSubalgebra (U : S.Opens) (h : genericPoint S ∈ U) : Subalgebra k K :=
  { (sectionsToField M U h).range with algebraMap_mem' := algebraMap_mem_range_sectionsToField M U h }

theorem mem_sectionImageSubalgebra_iff {U : S.Opens} {h : genericPoint S ∈ U} {z : K} : z ∈ sectionImageSubalgebra M U h ↔ ∃ a, sectionsToField M U h a = z := Iff.rfl

theorem mem_point_iff {x : S} {z : K} : z ∈ M.point x ↔ ∃ t, stalkToField M x t = z := by
  rw [point_eq_stalkImage]; exact Iff.rfl

theorem isUnitIn_point_stalkToField_iff (x : S) (t : S.presheaf.stalk x) :
    IsUnitIn (M.point x) (stalkToField M x t) ↔ IsUnit t := by
  have h1 := NormalizedBlowupHypotheses.LocalSubalgebra.isUnitIn_coe_iff_isUnit (R := M.point x) (stalkEquivImage M x t)
  have h2 : ((stalkEquivImage M x t : M.point x) : K) = stalkToField M x t := rfl
  rw [h2] at h1
  rw [h1]
  exact isUnit_map_iff (stalkEquivImage M x) t

instance instIsLocalRingPoint (x : S) : IsLocalRing (M.point x) :=
  (stalkEquivImage M x).isLocalRing

theorem sectionImageSubalgebra_le_point (U : S.Opens) (x : S) (hx : x ∈ U) : sectionImageSubalgebra M U (genericPoint_mem_of_mem hx) ≤ M.point x := by
  intro z hz
  obtain ⟨a, rfl⟩ := (mem_sectionImageSubalgebra_iff M).1 hz
  exact (mem_point_iff M).2 ⟨_, stalkToField_germ M U x hx a⟩

theorem point_mem_spec_of_isLocalization (U : S.Opens) (x : S) (hx : x ∈ U) (P : Ideal Γ(S, U)) [P.IsPrime]
    (hL : @IsLocalization.AtPrime _ _ (S.presheaf.stalk x) _
      (S.presheaf.algebra_section_stalk (U := U) ⟨x, hx⟩) P _) :
    M.point x ∈ spec (sectionImageSubalgebra M U (genericPoint_mem_of_mem hx)) ∧ ∀ a, IsUnitIn (M.point x) (sectionsToField M U (genericPoint_mem_of_mem hx) a) ↔ a ∉ P := by
  let _ := S.presheaf.algebra_section_stalk (U := U) ⟨x, hx⟩
  have hU : ∀ a, IsUnitIn (M.point x) (sectionsToField M U (genericPoint_mem_of_mem hx) a) ↔ a ∉ P := by
    intro a
    rw [← stalkToField_germ M U x hx a, isUnitIn_point_stalkToField_iff M]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff (S := S.presheaf.stalk x) P a)
  refine ⟨NormalizedBlowupHypotheses.LocalSubalgebra.mem_spec_iff.2 ⟨NormalizedBlowupHypotheses.LocalSubalgebra.isLocalSubalgebra_iff_isLocalRing.2 inferInstance, sectionImageSubalgebra_le_point M U x hx, ?_⟩, hU⟩
  intro z hz
  obtain ⟨t, rfl⟩ := (mem_point_iff M).1 hz
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective P.primeCompl t
  have hsU := (hU s).2 s.2
  refine ⟨sectionsToField M U (genericPoint_mem_of_mem hx) a, (mem_sectionImageSubalgebra_iff M).2 ⟨a, rfl⟩, sectionsToField M U (genericPoint_mem_of_mem hx) s, (mem_sectionImageSubalgebra_iff M).2 ⟨s, rfl⟩, hsU, ?_⟩
  have hne : sectionsToField M U (genericPoint_mem_of_mem hx) s ≠ 0 := hsU.2.1
  rw [eq_div_iff hne, ← hs, ← stalkToField_germ, ← stalkToField_germ, ← map_mul]
  congr 1
  exact IsLocalization.mk'_spec _ a s

theorem point_mem_spec_sectionImageSubalgebra {U : S.Opens} (hU : IsAffineOpen U) (x : S) (hx : x ∈ U) :
    M.point x ∈ spec (sectionImageSubalgebra M U (genericPoint_mem_of_mem hx)) :=
  (point_mem_spec_of_isLocalization M U x hx (hU.primeIdealOf ⟨x, hx⟩).asIdeal (hU.isLocalization_stalk ⟨x, hx⟩)).1

noncomputable def sectionsToImage (U : S.Opens) (h : genericPoint S ∈ U) : Γ(S, U) →+* sectionImageSubalgebra M U h :=
  (sectionsToField M U h).codRestrict (sectionImageSubalgebra M U h) (fun a => (mem_sectionImageSubalgebra_iff M).2 ⟨a, rfl⟩)

theorem exists_mem_eq_point_of_mem_spec {U : S.Opens} (hU : IsAffineOpen U) (h : genericPoint S ∈ U)
    (R : Subalgebra k K) (hR : R ∈ spec (sectionImageSubalgebra M U h)) : ∃ x, x ∈ U ∧ R = M.point x := by
  obtain ⟨p, hp, rfl⟩ := hR
  let y : PrimeSpectrum Γ(S, U) := ⟨p.comap (sectionsToImage M U h), Ideal.comap_isPrime _ _⟩
  have hy : hU.fromSpec y ∈ U := by
    have : hU.fromSpec y ∈ Set.range hU.fromSpec := ⟨y, rfl⟩
    rwa [hU.range_fromSpec] at this
  obtain ⟨hmem, hiff⟩ := point_mem_spec_of_isLocalization M U (hU.fromSpec y) hy y.asIdeal (hU.isLocalization_stalk' y hy)
  refine ⟨hU.fromSpec y, hy, ?_⟩
  have hle : sectionImageSubalgebra M U h ≤ M.point (hU.fromSpec y) := sectionImageSubalgebra_le_point M U _ hy
  obtain ⟨p', hp', hiff', heq, -⟩ := NormalizedBlowupHypotheses.LocalSubalgebra.exists_isPrime_eq_localizationAt_of_mem_spec hle hmem
  rw [heq]
  congr 1
  ext a
  obtain ⟨b, rfl⟩ : ∃ b, sectionsToImage M U h b = a := by
    obtain ⟨b, hb⟩ := (mem_sectionImageSubalgebra_iff M).1 a.2
    exact ⟨b, Subtype.ext hb⟩
  rw [hiff']
  have := hiff b
  change _ ↔ ¬ IsUnitIn _ (sectionsToField M U h b)
  rw [this, not_not]
  exact Iff.rfl

theorem isFractionField_sectionImageSubalgebra {U : S.Opens} (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : IsFractionField (sectionImageSubalgebra M U h) := by
  have : Nonempty U := ⟨⟨_, h⟩⟩
  have := functionField_isFractionRing_of_isAffineOpen S U hU
  intro z
  obtain ⟨w, rfl⟩ := M.bij.2 z
  obtain ⟨a, b, hb, e⟩ := IsFractionRing.div_surjective (A := Γ(S, U)) w
  have hb0 : b ≠ 0 := nonZeroDivisors.ne_zero hb
  refine ⟨sectionsToField M U h a, (mem_sectionImageSubalgebra_iff M).2 ⟨a, rfl⟩, sectionsToField M U h b, (mem_sectionImageSubalgebra_iff M).2 ⟨b, rfl⟩,
    fun h0 => hb0 (sectionsToField_injective M U h (h0.trans (map_zero _).symm)), ?_⟩
  rw [← e, map_div₀]
  rfl

theorem isFractionRing_point {x : S} {U : S.Opens} (hU : IsAffineOpen U) (hx : x ∈ U) :
    IsFractionRing (M.point x) K := by
  have hF := isFractionField_sectionImageSubalgebra M hU (genericPoint_mem_of_mem hx)
  have hle := sectionImageSubalgebra_le_point M U x hx
  have : FaithfulSMul (M.point x) K :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine IsFractionRing.of_field (M.point x) K ?_
  intro z
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hF z
  exact ⟨⟨a, hle ha⟩, ⟨b, hle hb⟩, rfl⟩

theorem mem_sectionImageSubalgebra_of_isIntegral (hN : ∀ x, IsIntegrallyClosed (M.point x)) {U : S.Opens}
    (hU : IsAffineOpen U) (h : genericPoint S ∈ U) (z : K) (hz : IsIntegral (sectionImageSubalgebra M U h) z) : z ∈ sectionImageSubalgebra M U h := by
  rw [NormalizedBlowupHypotheses.LocalSubalgebra.mem_iff_forall_mem_spec]
  intro R hR
  obtain ⟨x, hx, rfl⟩ := exists_mem_eq_point_of_mem_spec M hU h R hR
  have hle : sectionImageSubalgebra M U h ≤ M.point x := sectionImageSubalgebra_le_point M U x hx
  have hz' : IsIntegral (M.point x) z :=
    NormalizedBlowupHypotheses.ChartLocalizationAway.isIntegral_iff_forall_isValuationSubalgebra.2 (fun O hO hO' => NormalizedBlowupHypotheses.ChartLocalizationAway.isIntegral_iff_forall_isValuationSubalgebra.1 hz O hO (hle.trans hO'))
  have := isFractionRing_point M hU hx
  obtain ⟨w, hw⟩ := (IsIntegrallyClosed.isIntegral_iff (R := M.point x) (K := K)).1 hz'
  rw [← hw]
  exact w.2

noncomputable def baseToSections (U : S.Opens) : k →+* Γ(S, U) :=
  (M.s.appLE ⊤ U (by simp)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom

theorem sectionsToField_baseToSections (U : S.Opens) (h : genericPoint S ∈ U) (c : k) : sectionsToField M U h (baseToSections M U c) = algebraMap k K c := by
  rw [← M.kcomp c]
  simp only [baseToSections, sectionsToField, RingHom.comp_apply, Scheme.Hom.appLE]
  rw [CommRingCat.comp_apply, TopCat.Presheaf.germ_res_apply]
  rfl

theorem sectionImageSubalgebra_fg {U : S.Opens} (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : (sectionImageSubalgebra M U h).FG := by
  have H := HasRingHomProperty.appLE (P := @LocallyOfFiniteType) M.s M.ft ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  have hft : (baseToSections M U).FiniteType :=
    RingHom.FiniteType.comp H (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2)
  let _ : Algebra k Γ(S, U) := (baseToSections M U).toAlgebra
  have : Algebra.FiniteType k Γ(S, U) := hft
  let ψk : Γ(S, U) →ₐ[k] K := { sectionsToField M U h with commutes' := sectionsToField_baseToSections M U h }
  have hA : sectionImageSubalgebra M U h = ψk.range := by
    ext z; exact Iff.rfl
  rw [hA, ← Algebra.map_top]
  exact Algebra.FiniteType.out.map ψk

theorem isNormalAffineChart_sectionImageSubalgebra (hN : ∀ x, IsIntegrallyClosed (M.point x)) {U : S.Opens}
    (hU : IsAffineOpen U) (h : genericPoint S ∈ U) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (sectionImageSubalgebra M U h) :=
  ⟨sectionImageSubalgebra_fg M hU h, isFractionField_sectionImageSubalgebra M hU h, mem_sectionImageSubalgebra_of_isIntegral M hN hU h⟩

theorem exists_isAffineOpen_mem (x : S) : ∃ U : S.Opens, IsAffineOpen U ∧ x ∈ U := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨U, hU, hxU⟩

end FunctionFieldModels.AffineSectionSubalgebra

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
