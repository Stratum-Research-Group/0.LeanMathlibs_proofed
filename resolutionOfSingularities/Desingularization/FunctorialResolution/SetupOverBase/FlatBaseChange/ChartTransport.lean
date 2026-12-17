import Desingularization.FunctorialResolution.SetupOverBase.ChartOverlaps.OverlapSets
import Desingularization.FunctorialResolution.SetupOverBase.StepConditions
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupChartBaseChange
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.SetupOverBase.FlatBaseChange

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothCharts TensorProduct
open scoped nonZeroDivisors

lemma algebraMap_mem_nonZeroDivisors_of_flat {A C : Type u} [CommRing A] [CommRing C] [Algebra A C] [Module.Flat A C] {r : A}
    (hr : r ∈ A⁰) : algebraMap A C r ∈ C⁰ := by
  have h := Module.Flat.isSMulRegular_of_nonZeroDivisors (M := C) hr
  rw [mem_nonZeroDivisors_iff]
  refine ⟨fun z hz => h ?_, fun z hz => h ?_⟩
  · show r • z = r • (0 : C)
    rw [smul_zero, Algebra.smul_def]
    exact hz
  · show r • z = r • (0 : C)
    rw [smul_zero, Algebra.smul_def, mul_comm]
    exact hz

noncomputable def fractionRingMapOfFlat (A C : Type u) [CommRing A] [CommRing C] [Algebra A C] [Module.Flat A C] :
    FractionRing A →+* FractionRing C :=
  IsLocalization.map (M := A⁰) (T := C⁰) _ (algebraMap A C) (fun _ hr => _root_.Desingularization.FunctorialResolution.SetupOverBase.FlatBaseChange.algebraMap_mem_nonZeroDivisors_of_flat hr)

lemma smooth_transport_of_ringEquiv {k C Nf Na R T₁ S T₂ : Type u} [CommRing k] [CommRing C] [CommRing Nf] [CommRing Na]
    [CommRing R] [CommRing T₁] [CommRing S] [CommRing T₂] [Algebra k C] [Algebra C Nf] [Algebra C Na]
    [Algebra C R] [Algebra Nf R] [IsScalarTower C Nf R] [Algebra R T₁] [Algebra Nf T₁] [IsScalarTower Nf R T₁]
    [Algebra C S] [Algebra Na S] [IsScalarTower C Na S] [Algebra S T₂] [Algebra Na T₂] [IsScalarTower Na S T₂]
    (e : T₁ ≃+* T₂)
    (he : ∀ c : C, e (algebraMap Nf T₁ (algebraMap C Nf c)) = algebraMap Na T₂ (algebraMap C Na c))
    (hG : ((algebraMap C S).comp (algebraMap k C)).Smooth) (s : S) [IsLocalization.Away s T₂] :
    ((algebraMap R T₁).comp ((algebraMap C R).comp (algebraMap k C))).Smooth := by
  have hT : ((algebraMap S T₂).comp ((algebraMap C S).comp (algebraMap k C))).Smooth :=
    hG.comp (RingHom.Smooth.holdsForLocalizationAway T₂ s)
  have he' : e.symm.toRingHom.Smooth := RingHom.Smooth.of_bijective e.symm.bijective
  convert hT.comp he' using 1
  ext x
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
  rw [RingEquiv.eq_symm_apply, IsScalarTower.algebraMap_apply C Nf R,
    ← IsScalarTower.algebraMap_apply Nf R T₁, he, IsScalarTower.algebraMap_apply C Na S,
    ← IsScalarTower.algebraMap_apply Na S T₂]

section

variable (k : Type u) [Field k] (A C : Type u) [CommRing A] [CommRing C] [Algebra k A] [Algebra k C]
    [Algebra A C] [IsScalarTower k A C] [Algebra.FiniteType k A] [IsReduced A] [Algebra.Smooth A C]
    (𝔞 : Ideal A) (a0 g0 : A)

include k

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma exists_chart_map : ∃ ψ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a0 →+*
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing C) (Ideal.map (algebraMap A C) 𝔞) (algebraMap A C a0), ψ.Smooth ∧
    ∀ x : A, ψ (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a0) x) =
      algebraMap C (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing C) (Ideal.map (algebraMap A C) 𝔞) (algebraMap A C a0))
        (algebraMap A C x) := by
  obtain ⟨Φ, -⟩ := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart_smooth_base_change
    k A (FractionRing A) C (FractionRing C) (fractionRingMapOfFlat A C) (IsLocalization.map_comp _) 𝔞 a0
  have h1 := RingHom.smooth_algebraMap.mpr (Algebra.Smooth.baseChange A C
    (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a0))
  refine ⟨Φ.toRingEquiv.toRingHom.comp
    ((Algebra.TensorProduct.comm A _ C).toRingEquiv.toRingHom.comp (algebraMap _ _)),
    (h1.comp (RingHom.Smooth.of_bijective (Algebra.TensorProduct.comm A _ C).toRingEquiv.bijective)).comp
      (RingHom.Smooth.of_bijective Φ.toRingEquiv.bijective), fun x => ?_⟩
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
    AlgEquiv.coe_ringEquiv, Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
    Algebra.TensorProduct.comm_tmul]
  rw [← Algebra.TensorProduct.algebraMap_apply', Algebra.TensorProduct.algebraMap_apply]
  exact Φ.commutes (algebraMap A C x)

set_option maxHeartbeats 1600000 in
set_option synthInstance.maxHeartbeats 400000 in
lemma smooth_chart_baseChange (h0 : RingHom.Smooth ((algebraMap A (Localization.Away
      (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a0) g0))).comp (algebraMap k A))) :
    RingHom.Smooth ((algebraMap C (Localization.Away (algebraMap C
      (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing C) (Ideal.map (algebraMap A C) 𝔞) (algebraMap A C a0))
      (algebraMap A C g0)))).comp (algebraMap k C)) := by
  obtain ⟨ψ, hψ, hcomp⟩ := exists_chart_map k A C 𝔞 a0
  have hg := hcomp g0
  haveI : IsLocalization.Away (ψ (algebraMap A _ g0)) (Localization.Away (algebraMap C
      (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing C) (Ideal.map (algebraMap A C) 𝔞) (algebraMap A C a0))
      (algebraMap A C g0))) := by
    rw [hg]; infer_instance
  have hm := RingHom.Smooth.isStableUnderBaseChange.localizationPreserves.away ψ (algebraMap A _ g0)
    (Localization.Away (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a0) g0)) (Localization.Away (algebraMap C
      (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing C) (Ideal.map (algebraMap A C) 𝔞) (algebraMap A C a0))
      (algebraMap A C g0))) hψ
  convert h0.comp hm using 1
  ext x
  simp only [RingHom.comp_apply]
  rw [IsScalarTower.algebraMap_apply A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a0)
      (Localization.Away (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a0) g0)),
    IsLocalization.Away.map, IsLocalization.map_eq, hcomp,
    ← IsScalarTower.algebraMap_apply k A C]
  exact IsScalarTower.algebraMap_apply C _ _ _

end

end Desingularization.FunctorialResolution.SetupOverBase.FlatBaseChange
