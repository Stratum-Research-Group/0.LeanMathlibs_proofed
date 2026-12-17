import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.StrictTransformProperties
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.IdealSheafSections.IdealSheafPullback
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.StalkGeneralizations.StalkGeneralizationCorrespondence
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.SncAlongStrictTransform

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkGeneralization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts

theorem stalkIdeal_mono {X : Scheme.{u}} {I J : X.IdealSheafData} (h : I ≤ J) (x : X) :
    stalkIdeal I x ≤ stalkIdeal J x := by
  unfold stalkIdeal
  exact iSup₂_mono fun U hx => Ideal.map_mono (h U)

theorem stalkIdeal_radical_le {X : Scheme.{u}} (I : X.IdealSheafData) (x : X) :
    stalkIdeal I.radical x ≤ (stalkIdeal I x).radical := by
  unfold stalkIdeal
  refine iSup₂_le fun U hx => ?_
  rw [Scheme.IdealSheafData.radical_ideal]
  refine (Ideal.map_radical_le _).trans (Ideal.radical_mono ?_)
  exact le_iSup₂ (f := fun (U : X.affineOpens) (hx : x ∈ U.1) =>
    Ideal.map (X.presheaf.germ U.1 x hx).hom (I.ideal U)) U hx

theorem generalizationPrime_isPrime {X : Scheme.{u}} {x y : X} (h : y ⤳ x) : (generalizationPrime h).IsPrime :=
  Ideal.comap_isPrime _ _

theorem mem_support_iff_stalkIdeal_le_generalizationPrime (hK : StalkGeneralizationCorrespondence.{u}) {X : Scheme.{u}} (I : X.IdealSheafData) {x y : X} (h : y ⤳ x) :
    y ∈ I.support ↔ stalkIdeal I x ≤ generalizationPrime h := by
  rw [hK.1 X I.support x y h]
  constructor
  · intro h1
    exact (stalkIdeal_mono (Scheme.IdealSheafData.le_support_iff_le_vanishingIdeal.1 le_rfl) x).trans h1
  · intro h1
    rw [Scheme.IdealSheafData.vanishingIdeal_support]
    exact (stalkIdeal_radical_le I x).trans ((generalizationPrime_isPrime h).radical_le_iff.2 h1)

theorem generalizationPrime_self {X : Scheme.{u}} {x : X} (h : x ⤳ x) :
    generalizationPrime h = maximalIdeal (X.presheaf.stalk x) := by
  unfold generalizationPrime
  rw [TopCat.Presheaf.stalkSpecializes_refl]
  exact Ideal.comap_id _

theorem stalkIdeal_eq_top_of_not_mem_support (hK : StalkGeneralizationCorrespondence.{u}) {X : Scheme.{u}} (I : X.IdealSheafData) {x : X}
    (hx : x ∉ I.support) : stalkIdeal I x = ⊤ := by
  by_contra hne
  apply hx
  rw [mem_support_iff_stalkIdeal_le_generalizationPrime hK I (specializes_refl x), generalizationPrime_self]
  exact le_maximalIdeal hne

theorem exists_mul_stalkSpecializes_eq {X : Scheme.{u}} {x y : X} (h : y ⤳ x) (b : X.presheaf.stalk y) :
    ∃ s t : X.presheaf.stalk x, IsUnit ((X.presheaf.stalkSpecializes h).hom t) ∧
      b * (X.presheaf.stalkSpecializes h).hom t = (X.presheaf.stalkSpecializes h).hom s := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hyU : y ∈ U := h.mem_open U.isOpen hxU
  let _ : Algebra Γ(X, U) (X.presheaf.stalk y) :=
    TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨y, hyU⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk y) (hU.primeIdealOf ⟨y, hyU⟩).asIdeal :=
    IsAffineOpen.isLocalization_stalk hU ⟨y, hyU⟩
  obtain ⟨⟨s, t⟩, hst⟩ := IsLocalization.surj (hU.primeIdealOf ⟨y, hyU⟩).asIdeal.primeCompl b
  have e : ∀ a, (X.presheaf.stalkSpecializes h).hom ((X.presheaf.germ U x hxU).hom a) =
      (X.presheaf.germ U y hyU).hom a :=
    fun a => by rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes]
  refine ⟨(X.presheaf.germ U x hxU).hom s, (X.presheaf.germ U x hxU).hom t.1, ?_, ?_⟩
  · rw [e]; exact IsLocalization.map_units (X.presheaf.stalk y) t
  · rw [e, e]; exact hst

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]

theorem stalkToField_mem_point (M : FunctionFieldModel S k K) (x : S) (a : S.presheaf.stalk x) : stalkToField M x a ∈ M.point x :=
  (FunctionFieldModels.PullbackIdeal.mem_point_iff M).2 ⟨a, rfl⟩

theorem isUnitIn_point_stalkToField_iff (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (M : FunctionFieldModel S k K) (x : S) (t : S.presheaf.stalk x) :
    IsUnitIn (M.point x) (stalkToField M x t) ↔ IsUnit t := by
  have h1 := hB.isU_iff (R := M.point x) (stalkEquivPoint M x t)
  have h2 : ((stalkEquivPoint M x t : M.point x) : K) = stalkToField M x t := rfl
  rw [h2] at h1
  rw [h1]
  exact isUnit_map_iff (stalkEquivPoint M x) t

theorem stalkToField_stalkSpecializes (M : FunctionFieldModel S k K) {x y : S} (h : y ⤳ x) (a : S.presheaf.stalk x) :
    stalkToField M y ((S.presheaf.stalkSpecializes h).hom a) = stalkToField M x a := by
  show M.φ ((stalkToFunctionField y).hom _) = M.φ ((stalkToFunctionField x).hom a)
  rw [← CommRingCat.comp_apply, stalkToFunctionField, stalkToFunctionField, TopCat.Presheaf.stalkSpecializes_comp]

theorem point_le_of_specializes (M : FunctionFieldModel S k K) {x y : S} (h : y ⤳ x) : M.point x ≤ M.point y := by
  intro z hz
  obtain ⟨a, rfl⟩ := (FunctionFieldModels.PullbackIdeal.mem_point_iff M).1 hz
  rw [← stalkToField_stalkSpecializes M h]
  exact stalkToField_mem_point M y _

theorem mem_generalizationPrime_iff (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (M : FunctionFieldModel S k K) {x y : S} (h : y ⤳ x)
    (a : S.presheaf.stalk x) : a ∈ generalizationPrime h ↔ ¬ IsUnitIn (M.point y) (stalkToField M x a) := by
  rw [← stalkToField_stalkSpecializes M h, isUnitIn_point_stalkToField_iff hB M, generalizationPrime, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal,
    mem_nonunits_iff]

theorem isUnitIn_mul {R : Subalgebra k K} {a b : K} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem spanIn_subset_image_stalkToField (M : FunctionFieldModel S k K) (x : S) (Q : Ideal (S.presheaf.stalk x)) {X : Set K}
    (hX : X ⊆ stalkToField M x '' (Q : Set (S.presheaf.stalk x))) :
    spanIn (M.point x) X ⊆ stalkToField M x '' (Q : Set (S.presheaf.stalk x)) := by
  have h1 := FunctionFieldModels.PullbackIdeal.image_span_eq_spanIn M x (Q : Set (S.presheaf.stalk x))
  rw [Ideal.span_eq] at h1
  rw [h1]
  exact Submodule.span_mono hX

theorem exists_specializes_dominates (hK : StalkGeneralizationCorrespondence.{u}) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (M : FunctionFieldModel S k K) (x : S)
    (O : Subalgebra k K) [IsLocalRing O] (hle : M.point x ≤ O) :
    ∃ y, y ⤳ x ∧ Dominates O (M.point y) := by
  let f : S.presheaf.stalk x →+* O := (stalkToField M x).codRestrict O (fun a => hle (stalkToField_mem_point M x a))
  have hP : ((maximalIdeal O).comap f).IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨y, h, e⟩ := hK.2.2.2.1 S x _ hP
  have hmem : ∀ a, a ∈ generalizationPrime h ↔ ¬ IsUnitIn O (stalkToField M x a) := fun a => by
    rw [e, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, ← hB.isU_iff]; rfl
  have key : ∀ b : S.presheaf.stalk y, ∃ s t : S.presheaf.stalk x, IsUnitIn O (stalkToField M x t) ∧
      stalkToField M y b * stalkToField M x t = stalkToField M x s ∧ (¬ IsUnit b → ¬ IsUnitIn O (stalkToField M x s)) := by
    intro b
    obtain ⟨s, t, ht, hst⟩ := exists_mul_stalkSpecializes_eq h b
    refine ⟨s, t, ?_, ?_, fun hb => ?_⟩
    · by_contra hc
      have h1 := (hmem t).2 hc
      rw [generalizationPrime, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff] at h1
      exact h1 ht
    · rw [← stalkToField_stalkSpecializes M h t, ← stalkToField_stalkSpecializes M h s, ← map_mul, hst]
    · rw [← hmem, generalizationPrime, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, ← hst]
      exact fun hu => hb (isUnit_of_mul_isUnit_left hu)
  have hsub : M.point y ≤ O := by
    intro z hz
    obtain ⟨b, rfl⟩ := (FunctionFieldModels.PullbackIdeal.mem_point_iff M).1 hz
    obtain ⟨s, t, ht, hst, -⟩ := key b
    rw [(eq_mul_inv_iff_mul_eq₀ ht.2.1).2 hst]
    exact O.mul_mem (hle (stalkToField_mem_point M x s)) ht.2.2
  refine ⟨y, h, hsub, ?_⟩
  rintro z ⟨hz, hzu⟩
  refine ⟨hsub hz, fun hu => ?_⟩
  obtain ⟨b, rfl⟩ := (FunctionFieldModels.PullbackIdeal.mem_point_iff M).1 hz
  obtain ⟨s, t, ht, hst, hs⟩ := key b
  rw [isUnitIn_point_stalkToField_iff hB M] at hzu
  exact hs hzu (hst ▸ isUnitIn_mul hu ht)

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties.SncAlongStrictTransform
