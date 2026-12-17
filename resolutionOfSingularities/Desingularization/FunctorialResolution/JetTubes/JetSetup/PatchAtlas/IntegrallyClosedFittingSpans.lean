import Desingularization.FunctorialResolution.JetTubes.GroupCoordinateRings.SmoothLocalizations
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchParameters.PatchParameters
import Desingularization.FunctorialResolution.IntegralClosurePowers.IntegralClosureIdeal
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.RegularParametersSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.FunctorialResolution.VectorExtensionGroup Desingularization.Functorial.StableCharts Desingularization.FunctorialResolution.JetTubes.CoefficientExtension MvPolynomial

noncomputable section

namespace GroupCoordinateRings

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_span_iff_mem_spanIn (C : Subalgebra k K) {G : Set K} (hG : G ⊆ C) (x : C) :
    x ∈ Ideal.span {y : C | (y : K) ∈ G} ↔ (x : K) ∈ _root_.Desingularization.LogRegularModels.spanIn C G := by
  have key : (Submodule.span C G : Submodule C K) =
      (Submodule.span C {y : C | (y : K) ∈ G}).map (Algebra.linearMap C K) := by
    rw [← Submodule.span_image]
    congr 1
    ext z
    simp only [Set.mem_image, Set.mem_ofPred_eq, Algebra.linearMap_apply]
    constructor
    · intro hz
      exact ⟨⟨z, hG hz⟩, hz, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  unfold Desingularization.LogRegularModels.spanIn
  rw [key]
  simp only [SetLike.mem_coe, Submodule.mem_map, Algebra.linearMap_apply]
  constructor
  · intro hx
    exact ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hyx⟩
    have hyx' : y = x := Subtype.ext hyx
    subst hyx'
    exact hy

theorem integrallyClosed_of_bijective {C C' : Type u} [CommRing C] [CommRing C'] (f : C →+* C') (hf : Function.Bijective f)
    (I : Ideal C) (hI : Desingularization.FunctorialResolution.Ingredients.integralClosureSet I = (I : Set C)) (J : Ideal C') (hJ : ∀ y, y ∈ J ↔ ∃ z ∈ I, f z = y) :
    Desingularization.FunctorialResolution.Ingredients.integralClosureSet J = (J : Set C') := by
  have hJmap : J = I.map f := by
    ext y
    rw [hJ, Ideal.mem_map_iff_of_surjective f hf.2]
  let e := RingEquiv.ofBijective f hf
  have hcomp : (e.symm : C' →+* C).comp f = RingHom.id C := by
    ext z
    exact e.symm_apply_apply z
  ext y
  constructor
  · intro hy
    rw [Desingularization.FunctorialResolution.IntegralClosurePowers.mem_integralClosureSet_iff, hJmap] at hy
    have h2 := hy.map (e.symm : C' →+* C)
    rw [Ideal.map_map, hcomp, Ideal.map_id] at h2
    have hmem : e.symm y ∈ Desingularization.FunctorialResolution.Ingredients.integralClosureSet I :=
      (Desingularization.FunctorialResolution.IntegralClosurePowers.mem_integralClosureSet_iff I _).2 h2
    rw [hI] at hmem
    rw [SetLike.mem_coe, hJ]
    exact ⟨_, hmem, e.apply_symm_apply y⟩
  · intro hy
    exact (Desingularization.FunctorialResolution.IntegralClosurePowers.mem_integralClosureSet_iff J y).2
      (Desingularization.FunctorialResolution.IntegralClosurePowers.IsIntegralOverIdeal.of_mem hy)

theorem integrallyClosed_span_of_embedding {C₀ : Type u} [CommRing C₀] (f : C₀ →+* K) (hinj : Function.Injective f) (C : Subalgebra k K)
    (hrange : Set.range f = (C : Set K)) (nn : Ideal C₀) (hnn : Desingularization.FunctorialResolution.Ingredients.integralClosureSet nn = (nn : Set C₀))
    (G : Set K) (hG : G ⊆ C) (hspan : _root_.Desingularization.LogRegularModels.spanIn C G = _root_.Desingularization.LogRegularModels.spanIn C (f '' (nn : Set C₀))) :
    Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x : C | (x : K) ∈ G}) = ((Ideal.span {x : C | (x : K) ∈ G} : Ideal C) : Set C) := by
  have hmemC : ∀ z, f z ∈ C := by
    intro z
    have hz : f z ∈ Set.range f := ⟨z, rfl⟩
    rw [hrange] at hz
    exact hz
  let g : C₀ →+* C := f.codRestrict C hmemC
  have hg : Function.Bijective g := by
    refine ⟨fun z₁ z₂ h => hinj (congrArg Subtype.val h), fun y => ?_⟩
    have hy : (y : K) ∈ Set.range f := by
      rw [hrange]
      exact y.2
    obtain ⟨z, hz⟩ := hy
    exact ⟨z, Subtype.ext hz⟩
  have hGf : f '' (nn : Set C₀) ⊆ C := by
    rintro _ ⟨z, -, rfl⟩
    exact hmemC z
  have hset : {x : C | (x : K) ∈ f '' (nn : Set C₀)} = g '' (nn : Set C₀) := by
    ext x
    constructor
    · rintro ⟨z, hz, hzx⟩
      exact ⟨z, hz, Subtype.ext hzx⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, rfl⟩
  apply integrallyClosed_of_bijective g hg nn hnn
  intro y
  refine (mem_span_iff_mem_spanIn C hG y).trans ?_
  rw [hspan]
  refine (mem_span_iff_mem_spanIn C hGf y).symm.trans ?_
  rw [hset]
  exact Ideal.mem_map_iff_of_surjective g hg.2

end GroupCoordinateRings

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

theorem integralClosureIdeal_top {C : Type u} [CommRing C] : Desingularization.FunctorialResolution.Ingredients.integralClosureSet (⊤ : Ideal C) = ((⊤ : Ideal C) : Set C) := by
  ext x
  refine ⟨fun _ => Submodule.mem_top, fun _ => ?_⟩
  exact (Desingularization.FunctorialResolution.IntegralClosurePowers.mem_integralClosureSet_iff _ x).2
    (Desingularization.FunctorialResolution.IntegralClosurePowers.IsIntegralOverIdeal.of_mem Submodule.mem_top)

theorem integrallyClosed_span_standardBlowupChart (hDI : S.BlowupRingEmbeds) {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0)
    {𝔞 : Ideal (S.DilatationPolynomialRing h)} {b : S.DilatationPolynomialRing h} (hb : toField hh b ≠ 0) (C : Subalgebra k S.AmbientFunctionField) (hC : C = idealBlowupChart hh 𝔞 b)
    (nn : Ideal (S.normalizedChart h 𝔞 b)) (hnn : Desingularization.FunctorialResolution.Ingredients.integralClosureSet nn = (nn : Set (S.normalizedChart h 𝔞 b)))
    (G : Set S.AmbientFunctionField) (hG : G ⊆ C)
    (hspan : _root_.Desingularization.LogRegularModels.spanIn C G = _root_.Desingularization.LogRegularModels.spanIn C (blowupRingToField hh 𝔞 b hb '' (nn : Set (S.normalizedChart h 𝔞 b)))) :
    Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x : C | (x : S.AmbientFunctionField) ∈ G}) =
      ((Ideal.span {x : C | (x : S.AmbientFunctionField) ∈ G} : Ideal C) : Set C) := by
  obtain ⟨hinj, hrange⟩ := hDI h hh 𝔞 b hb
  subst hC
  exact GroupCoordinateRings.integrallyClosed_span_of_embedding (blowupRingToField hh 𝔞 b hb) hinj _ hrange nn hnn G hG hspan

namespace PatchAtlas

variable {D : S.PatchAtlas}

theorem weightedFittingSpan_integrallyClosed_blowupChart (hDI : S.BlowupRingEmbeds) (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial) (a : Fin D.numPatches) :
    Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x : D.blowupChart a | (x : S.AmbientFunctionField) ∈ D.weightedFittingSet a}) =
      ((Ideal.span {x : D.blowupChart a | (x : S.AmbientFunctionField) ∈ D.weightedFittingSet a} : Ideal (D.blowupChart a)) : Set (D.blowupChart a)) := by
  rcases hF a with hT | ⟨h, hh, φ, 𝔞, 𝔟, b, hb, n, jj, nf, hP⟩
  · obtain ⟨-, -, -, hfs, hws⟩ := hT
    have hset : {x : D.blowupChart a | (x : S.AmbientFunctionField) ∈ D.weightedFittingSet a} = {1} := by
      ext x
      rw [hws]
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hx => Subtype.ext hx, fun hx => by subst hx; rfl⟩
    rw [hset, Ideal.span_singleton_one]
    exact integralClosureIdeal_top
  · obtain ⟨-, -, -, -, -, hfit, -, -, -, hC, -, hJ, hW⟩ := hP
    obtain ⟨-, -, hjj, hnf, -⟩ := hfit
    exact integrallyClosed_span_standardBlowupChart hDI hh hb (D.blowupChart a) hC nf hnf _
      (by
        rintro _ ⟨e, rfl⟩
        exact hD.weightedFittingGenerator_mem a e) hW

theorem fittingSpan_integrallyClosed_blowupChart (hDI : S.BlowupRingEmbeds) (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial) (a : Fin D.numPatches) :
    Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x : D.blowupChart a | (x : S.AmbientFunctionField) ∈ D.fittingSet a}) =
      ((Ideal.span {x : D.blowupChart a | (x : S.AmbientFunctionField) ∈ D.fittingSet a} : Ideal (D.blowupChart a)) : Set (D.blowupChart a)) := by
  rcases hF a with hT | ⟨h, hh, φ, 𝔞, 𝔟, b, hb, n, jj, nf, hP⟩
  · obtain ⟨-, -, -, hfs, hws⟩ := hT
    have hset : {x : D.blowupChart a | (x : S.AmbientFunctionField) ∈ D.fittingSet a} = {1} := by
      ext x
      rw [hfs]
      simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun hx => Subtype.ext hx, fun hx => by subst hx; rfl⟩
    rw [hset, Ideal.span_singleton_one]
    exact integralClosureIdeal_top
  · obtain ⟨-, -, -, -, -, hfit, -, -, -, hC, -, hJ, hW⟩ := hP
    obtain ⟨-, -, hjj, hnf, -⟩ := hfit
    exact integrallyClosed_span_standardBlowupChart hDI hh hb (D.blowupChart a) hC jj hjj _
      (by
        rintro _ ⟨e, rfl⟩
        exact hD.fittingGenerator_mem a e) hJ

theorem isNoetherianRing_blowupChart (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (a : Fin D.numPatches) : IsNoetherianRing (D.blowupChart a) := by
  have := (Subalgebra.fg_iff_finiteType _).1 (fg_blowupChart (D := D) hNF a)
  exact Algebra.FiniteType.isNoetherianRing k _

theorem weightedFittingSpan_integrallyClosed_localizedGroupRing (hIS : Desingularization.FunctorialResolution.Ingredients.IntegralClosureIdealSmoothBaseChange.{u}) (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (hDI : S.BlowupRingEmbeds) (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial)
    (a : Fin D.numPatches) {h' : S.GroupFunctionField} (hh' : h' ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a)) :
    Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x : localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h' |
        ∃ s ∈ D.weightedFittingSet a, (x : S.GroupFunctionField) = algebraMap S.AmbientFunctionField S.GroupFunctionField s}) =
      ((Ideal.span {x : localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h' | ∃ s ∈ D.weightedFittingSet a, (x : S.GroupFunctionField) = algebraMap S.AmbientFunctionField S.GroupFunctionField s} :
        Ideal (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h')) : Set (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h')) := by
  have := isNoetherianRing_blowupChart (D := D) hNF a
  exact GroupCoordinateRings.integrallyClosed_span_localizedGroupRing hIS (D.blowupChart a) hh' (D.weightedFittingSet a)
    (by
      rintro _ ⟨e, rfl⟩
      exact hD.weightedFittingGenerator_mem a e)
    (weightedFittingSpan_integrallyClosed_blowupChart hDI hD hF a)

theorem fittingSpan_integrallyClosed_localizedGroupRing (hIS : Desingularization.FunctorialResolution.Ingredients.IntegralClosureIdealSmoothBaseChange.{u}) (hNF : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k) (hDI : S.BlowupRingEmbeds) (hD : D.IsAdmissible) (hF : D.AllPatchesStandardOrTrivial)
    (a : Fin D.numPatches) {h' : S.GroupFunctionField} (hh' : h' ∈ coordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a)) :
    Desingularization.FunctorialResolution.Ingredients.integralClosureSet (Ideal.span {x : localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h' |
        ∃ s ∈ D.fittingSet a, (x : S.GroupFunctionField) = algebraMap S.AmbientFunctionField S.GroupFunctionField s}) =
      ((Ideal.span {x : localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h' | ∃ s ∈ D.fittingSet a, (x : S.GroupFunctionField) = algebraMap S.AmbientFunctionField S.GroupFunctionField s} :
        Ideal (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h')) : Set (localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (D.blowupChart a) h')) := by
  have := isNoetherianRing_blowupChart (D := D) hNF a
  exact GroupCoordinateRings.integrallyClosed_span_localizedGroupRing hIS (D.blowupChart a) hh' (D.fittingSet a)
    (by
      rintro _ ⟨e, rfl⟩
      exact hD.fittingGenerator_mem a e)
    (fittingSpan_integrallyClosed_blowupChart hDI hD hF a)

end PatchAtlas

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
