import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.CoactionGrading
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.QuotientCoactionGrading
import Mathlib.RingTheory.Localization.Away.Basic

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace WeightGradingCoaction

open AddMonoidAlgebra Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension

variable {M : Type*} [AddCommGroup M]

structure IsCoaction {T : Type*} [CommRing T] (ρ : T →+* AddMonoidAlgebra T M) : Prop where
  cnt : (counit T).comp ρ = RingHom.id T
  co : (mapCoeffRingHom ρ).comp ρ = (comul T).comp ρ

theorem counit_mapCoeffRingHom {T T' : Type*} [CommRing T] [CommRing T'] (φ : T →+* T') (y : AddMonoidAlgebra T M) :
    counit T' (mapCoeffRingHom φ y) = φ (counit T y) := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]
  | single m r => rw [mapCoeffRingHom_single, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.counit_single, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.counit_single]

theorem mapCoeffRingHom_mapCoeffRingHom {T T' T'' : Type*} [CommRing T] [CommRing T'] [CommRing T''] (φ : T →+* T') (φ' : T' →+* T'')
    (y : AddMonoidAlgebra T M) : mapCoeffRingHom φ' (mapCoeffRingHom φ y) = mapCoeffRingHom (φ'.comp φ) y := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
  | single m r => rw [mapCoeffRingHom_single, mapCoeffRingHom_single, mapCoeffRingHom_single, RingHom.comp_apply]

theorem comul_mapCoeffRingHom {T T' : Type*} [CommRing T] [CommRing T'] (φ : T →+* T') (y : AddMonoidAlgebra T M) :
    comul T' (mapCoeffRingHom φ y) = mapCoeffRingHom (mapCoeffRingHom φ) (comul T y) := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]
  | single m r => rw [mapCoeffRingHom_single, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.comul_single, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsZariskiChartOnPolynomialExtension.comul_single, mapCoeffRingHom_single, mapCoeffRingHom_single]

theorem mapCoeffRingHom_apply_eq_comul_of_comp_eq {T T' : Type*} [CommRing T] [CommRing T'] {ρ : T →+* AddMonoidAlgebra T M}
    {ρ' : T' →+* AddMonoidAlgebra T' M} (φ : T →+* T') (hφ : ρ'.comp φ = (mapCoeffRingHom φ).comp ρ) (hρ : IsCoaction ρ) (a : T) :
    mapCoeffRingHom ρ' (ρ' (φ a)) = comul T' (ρ' (φ a)) := by
  have e1 : ρ' (φ a) = mapCoeffRingHom φ (ρ a) := RingHom.congr_fun hφ a
  have e2 : ρ'.comp φ = (mapCoeffRingHom φ).comp ρ := hφ
  rw [e1, mapCoeffRingHom_mapCoeffRingHom, e2, ← mapCoeffRingHom_mapCoeffRingHom, ← RingHom.comp_apply (mapCoeffRingHom ρ) ρ, hρ.co, RingHom.comp_apply, comul_mapCoeffRingHom]

theorem counit_apply_map_of_comp_eq {T T' : Type*} [CommRing T] [CommRing T'] {ρ : T →+* AddMonoidAlgebra T M}
    {ρ' : T' →+* AddMonoidAlgebra T' M} (φ : T →+* T') (hφ : ρ'.comp φ = (mapCoeffRingHom φ).comp ρ) (hρ : IsCoaction ρ) (a : T) :
    counit T' (ρ' (φ a)) = φ a := by
  rw [← RingHom.comp_apply ρ' φ, hφ, RingHom.comp_apply, counit_mapCoeffRingHom, ← RingHom.comp_apply (counit T) ρ, hρ.cnt,
    RingHom.id_apply]

section
variable {T : Type*} [CommRing T]

theorem isUnit_mapCoeffRingHom_algebraMap_comp_apply (ρ : T →+* AddMonoidAlgebra T M) (h : T) (d : M) (hh : ρ h = single d h)
    (L : Type*) [CommRing L] [Algebra T L] [IsLocalization.Away h L] :
    IsUnit ((mapCoeffRingHom (algebraMap T L)).comp ρ h) := by
  rw [RingHom.comp_apply, hh, mapCoeffRingHom_single]
  refine IsUnit.of_mul_eq_one (single (-d) (IsLocalization.Away.invSelf (S := L) h)) ?_
  rw [single_mul_single, add_neg_cancel, IsLocalization.Away.mul_invSelf, ← one_def]

noncomputable def localizationCoaction (ρ : T →+* AddMonoidAlgebra T M) (h : T) (d : M) (hh : ρ h = single d h)
    (L : Type*) [CommRing L] [Algebra T L] [IsLocalization.Away h L] : L →+* AddMonoidAlgebra L M :=
  IsLocalization.Away.lift h (isUnit_mapCoeffRingHom_algebraMap_comp_apply ρ h d hh L)

theorem localizationCoaction_algebraMap (ρ : T →+* AddMonoidAlgebra T M) (h : T) (d : M) (hh : ρ h = single d h)
    (L : Type*) [CommRing L] [Algebra T L] [IsLocalization.Away h L] (a : T) :
    localizationCoaction ρ h d hh L (algebraMap T L a) = mapCoeffRingHom (algebraMap T L) (ρ a) :=
  IsLocalization.Away.lift_eq _ _ _

theorem localizationCoaction_comp_algebraMap (ρ : T →+* AddMonoidAlgebra T M) (h : T) (d : M) (hh : ρ h = single d h)
    (L : Type*) [CommRing L] [Algebra T L] [IsLocalization.Away h L] :
    (localizationCoaction ρ h d hh L).comp (algebraMap T L) = (mapCoeffRingHom (algebraMap T L)).comp ρ :=
  RingHom.ext fun a => localizationCoaction_algebraMap ρ h d hh L a

theorem isCoaction_localizationCoaction (ρ : T →+* AddMonoidAlgebra T M) (h : T) (d : M) (hh : ρ h = single d h)
    (L : Type*) [CommRing L] [Algebra T L] [IsLocalization.Away h L] (hρ : IsCoaction ρ) :
    IsCoaction (localizationCoaction ρ h d hh L) := by
  constructor
  · apply IsLocalization.ringHom_ext (Submonoid.powers h)
    refine RingHom.ext fun a => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, counit_apply_map_of_comp_eq _ (localizationCoaction_comp_algebraMap ρ h d hh L) hρ a]
    rfl
  · apply IsLocalization.ringHom_ext (Submonoid.powers h)
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply]
    exact mapCoeffRingHom_apply_eq_comul_of_comp_eq _ (localizationCoaction_comp_algebraMap ρ h d hh L) hρ a

end

section
variable {T : Type*} [CommRing T] (ρ : T →+* AddMonoidAlgebra T M) (I : Ideal T)
  (hI : ∀ a ∈ I, mapCoeffRingHom (Ideal.Quotient.mk I) (ρ a) = 0)

noncomputable def quotientCoaction : T ⧸ I →+* AddMonoidAlgebra (T ⧸ I) M :=
  Ideal.Quotient.lift I ((mapCoeffRingHom (Ideal.Quotient.mk I)).comp ρ) hI

theorem quotientCoaction_mk (a : T) : quotientCoaction ρ I hI (Ideal.Quotient.mk I a) = mapCoeffRingHom (Ideal.Quotient.mk I) (ρ a) :=
  Ideal.Quotient.lift_mk _ _ _

theorem quotientCoaction_comp_mk : (quotientCoaction ρ I hI).comp (Ideal.Quotient.mk I) = (mapCoeffRingHom (Ideal.Quotient.mk I)).comp ρ :=
  RingHom.ext fun a => quotientCoaction_mk ρ I hI a

theorem isCoaction_quotientCoaction (hρ : IsCoaction ρ) : IsCoaction (quotientCoaction ρ I hI) := by
  constructor
  · apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun a => ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, counit_apply_map_of_comp_eq _ (quotientCoaction_comp_mk ρ I hI) hρ a]
    rfl
  · apply Ideal.Quotient.ringHom_ext
    refine RingHom.ext fun a => ?_
    simp only [RingHom.comp_apply]
    exact mapCoeffRingHom_apply_eq_comul_of_comp_eq _ (quotientCoaction_comp_mk ρ I hI) hρ a

theorem mapCoeffRingHom_mk_apply_eq_zero_of_mem_span {s : Set T} (hs : ∀ g ∈ s, ∃ e, ρ g = single e g) :
    ∀ a ∈ Ideal.span s, mapCoeffRingHom (Ideal.Quotient.mk (Ideal.span s)) (ρ a) = 0 := by
  intro a ha
  induction ha using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨e, he⟩ := hs g hg
    rw [he, mapCoeffRingHom_single, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span hg), single_zero]
  | zero => rw [map_zero, map_zero]
  | add a b _ _ ha hb => rw [map_add, map_add, ha, hb, add_zero]
  | smul c a _ ha => rw [smul_eq_mul, map_mul, map_mul, ha, mul_zero]

end

section
variable [DecidableEq M] {κ : Type*} [CommRing κ] {T : Type*} [CommRing T] [Algebra κ T]
  {ρ : T →+* AddMonoidAlgebra T M}

abbrev gradeSubmodule (hC : ∀ c, ρ (algebraMap κ T c) = single 0 (algebraMap κ T c)) : M → Submodule κ T :=
  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ComponentModPIsGraded.coactionComponent ρ hC

@[instance_reducible] noncomputable def gradedAlgebra (hρ : IsCoaction ρ) (hC : ∀ c, ρ (algebraMap κ T c) = single 0 (algebraMap κ T c)) :
    GradedAlgebra (gradeSubmodule hC) :=
  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ComponentModPIsGraded.gradedAlgebraCoaction hC
    (fun x => by rw [Finsupp.sum, ← counit_eq_sum]; exact RingHom.congr_fun hρ.cnt x)
    (fun x m => coeff_mem_coactionGrading hρ.co x m)

end

theorem apply_map_eq_single_of_comp_eq {T T' : Type*} [CommRing T] [CommRing T'] {ρ : T →+* AddMonoidAlgebra T M}
    {ρ' : T' →+* AddMonoidAlgebra T' M} (φ : T →+* T') (hφ : ρ'.comp φ = (mapCoeffRingHom φ).comp ρ) {x : T} {l : M}
    (hx : ρ x = single l x) : ρ' (φ x) = single l (φ x) := by
  rw [← RingHom.comp_apply, hφ, RingHom.comp_apply, hx, mapCoeffRingHom_single]

theorem coeff_single_mul_single_add {T : Type*} [CommRing T] (l m : M) (a b : T) :
    (single l a * single m b : AddMonoidAlgebra T M).coeff (l + m) = a * b := by
  rw [single_mul_single, coeff_single, Finsupp.single_eq_same]

end WeightGradingCoaction
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
