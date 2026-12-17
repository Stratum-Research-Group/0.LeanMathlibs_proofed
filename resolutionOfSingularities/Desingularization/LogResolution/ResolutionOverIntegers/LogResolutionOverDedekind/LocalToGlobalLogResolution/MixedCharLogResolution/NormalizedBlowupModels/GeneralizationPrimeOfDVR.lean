import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupModels.GeneralizationPrime
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.MaximalIdealGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialExponents
open AlgebraicGeometry CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties

namespace GeneralizationPrimeSnc

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.StalkGeneralization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.IdealSheaves.AffineCharts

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

theorem stalkToField_eq_stalkToField_stalkSpecializes (M : FunctionFieldModel S k K) {x y : S} (h : y ⤳ x) (a : S.presheaf.stalk x) :
    stalkToField M x a = stalkToField M y ((S.presheaf.stalkSpecializes h).hom a) := by
  have e : (stalkToFunctionField x).hom a = (stalkToFunctionField y).hom ((S.presheaf.stalkSpecializes h).hom a) := by
    rw [← CommRingCat.comp_apply, stalkToFunctionField, stalkToFunctionField, TopCat.Presheaf.stalkSpecializes_comp]
  exact congrArg M.φ e

theorem mem_generalizationPrime_iff (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (M : FunctionFieldModel S k K) {x y : S} (h : y ⤳ x) (a : S.presheaf.stalk x) :
    a ∈ generalizationPrime h ↔ ¬ IsUnitIn (M.point y) (stalkToField M x a) := by
  rw [stalkToField_eq_stalkToField_stalkSpecializes M h, isUnitIn_point_stalkToField_iff hB M, generalizationPrime, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

theorem eq_of_isDVRSubalgebra_of_specializes (M : FunctionFieldModel S k K) {y y' : S} (hy : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (M.point y)) (h : y' ⤳ y) {w : K}
    (hw : w ∉ M.point y') : y' = y := by
  apply FunctionFieldModels.PullbackIdeal.point_injective M
  refine le_antisymm ?_ (SncBoundaryTransfer.point_le_of_specializes M h)
  by_contra hne
  exact hw (mem_of_isDVRSubalgebra_of_le_of_not_le hy (SncBoundaryTransfer.point_le_of_specializes M h) hne w)

theorem generalizationPrime_eq_span_of_isDVRSubalgebra (hK : StalkGeneralizationCorrespondence.{u}) (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms k) (M : FunctionFieldModel S k K) {x y : S} (h : y ⤳ x)
    (hy : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra (M.point y)) {r : S.presheaf.stalk x} (hr : Prime r) (hmem : r ∈ generalizationPrime h) :
    generalizationPrime h = Ideal.span {r} := by
  obtain ⟨η, hη, e⟩ := hK.2.2.2.1 S x _ ((Ideal.span_singleton_prime hr.ne_zero).2 hr)
  have hs : η ⤳ y := (generalizationPrime_le_iff hK h hη).1 (by rw [e]; exact (Ideal.span_singleton_le_iff_mem _).2 hmem)
  have hnu : ¬ IsUnitIn (M.point η) (stalkToField M x r) := (mem_generalizationPrime_iff hB M hη r).1 (by rw [e]; exact Ideal.subset_span rfl)
  have hw : (stalkToField M x r)⁻¹ ∉ M.point η := fun hi =>
    hnu ⟨SncBoundaryTransfer.point_le_of_specializes M hη (stalkToField_mem_point M x r),
      fun h0 => hr.ne_zero (stalkToField_injective M x (by rw [h0, map_zero])), hi⟩
  obtain rfl := eq_of_isDVRSubalgebra_of_specializes M hy hs hw
  exact e

theorem mem_support_iff_mem_generalizationPrime {X : Scheme.{u}} (I : X.IdealSheafData) {t x : X} (h : t ⤳ x) (g : X.presheaf.stalk x)
    (hg : stalkIdeal I x = Ideal.span {g}) : t ∈ I.support ↔ g ∈ generalizationPrime h := by
  rw [Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.memSupportIffStalkIdealNeTop X I t, Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.stalkIdealGeneralizationEqMap X I t x h, hg, Ideal.map_span, Set.image_singleton, ne_eq,
    Ideal.span_singleton_eq_top, generalizationPrime, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]

theorem one_mem_idealOfSheaf_iff_not_mem_support (M : FunctionFieldModel S k K) (I : S.IdealSheafData) (t : S) :
    (1 : K) ∈ M.idealOfSheaf I (M.point t) ↔ t ∉ I.support := by
  rw [FunctionFieldModels.PullbackIdeal.idealOfSheaf_point, Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ElkikReduction.memSupportIffStalkIdealNeTop S I t, not_not, Ideal.eq_top_iff_one]
  constructor
  · rintro ⟨a, ha, e⟩
    have : a = 1 := stalkToField_injective M t (by rw [e, map_one])
    exact this ▸ ha
  · intro h
    exact ⟨1, h, map_one _⟩

theorem mem_of_stalkToField_mem_spanIn_boundaryIdeal (M : FunctionFieldModel S k K) (P : S.IdealSheafData) {m : ℕ} (D : Fin m → Set (Subalgebra k K)) (x : S)
    (c : Ideal (S.presheaf.stalk x))
    (hc : ∀ a b : S.presheaf.stalk x, a ∈ stalkIdeal P x → stalkToField M x b ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D (M.point x) → a * b ∈ c)
    (a : S.presheaf.stalk x)
    (ha : stalkToField M x a ∈ spanIn (M.point x) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (M.idealOfSheaf P) D (M.point x))) : a ∈ c := by
  have himg : stalkToField M x '' (c : Set (S.presheaf.stalk x)) = spanIn (M.point x) (stalkToField M x '' (c : Set (S.presheaf.stalk x))) := by
    have := FunctionFieldModels.PullbackIdeal.image_span_eq_spanIn M x (c : Set (S.presheaf.stalk x))
    rwa [Ideal.span_eq] at this
  have h1 : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (M.idealOfSheaf P) D (M.point x) ⊆
      spanIn (M.point x) (stalkToField M x '' (c : Set (S.presheaf.stalk x))) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨a', ha', b', hb', rfl⟩
    rw [FunctionFieldModels.PullbackIdeal.idealOfSheaf_point] at ha'
    obtain ⟨a₁, ha₁, rfl⟩ := ha'
    obtain ⟨b₁, rfl⟩ := (FunctionFieldModels.PullbackIdeal.mem_point_iff M).1 hb'.1
    exact Submodule.subset_span ⟨a₁ * b₁, hc a₁ b₁ ha₁ hb', map_mul _ _ _⟩
  have h2 : stalkToField M x a ∈ spanIn (M.point x) (stalkToField M x '' (c : Set (S.presheaf.stalk x))) :=
    (Submodule.span_le.2 h1) ha
  rw [← himg] at h2
  obtain ⟨a', ha', e⟩ := h2
  exact stalkToField_injective M x e ▸ ha'

end GeneralizationPrimeSnc

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ModelSchemeProperties
