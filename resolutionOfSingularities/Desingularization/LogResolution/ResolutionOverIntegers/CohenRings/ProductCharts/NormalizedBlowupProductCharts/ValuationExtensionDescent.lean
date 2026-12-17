import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.ContractionChartHypotheses
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.TranslationToPowerSeries
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.IntegralClosureIdealValuativeCriterion
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IntegralClosureProperties

universe u

namespace BallRepresentatives.RestrictedVariables.ContractionDescent

theorem descent : SpanImageDescends.{u} := by
  intro kb Kb K _ _ _ _ _ ib O₁ O₂ h₁ h₂ htr T t ht
  classical
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties kb
  by_cases hT : (T : Set Kb).Nonempty
  · obtain ⟨g', hgT, hg⟩ := (hB.val h₁).2.2 (ib '' (T : Set Kb)) ((T.finite_toSet).image _) (hT.image _)
    obtain ⟨g, hgT', rfl⟩ := hgT
    unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn at ht hg ⊢
    rw [hg, SetLike.mem_coe, Submodule.mem_span_singleton] at ht
    obtain ⟨o, ho⟩ := ht
    rw [SetLike.mem_coe]
    by_cases hg0 : g = 0
    · have h0 : ib t = 0 := by rw [← ho, hg0, map_zero, smul_zero]
      rw [h0]
      exact Submodule.zero_mem _
    · have hig : ib g ≠ 0 := (map_ne_zero ib).2 hg0
      have ho' : (o : K) * ib g = ib t := ho
      have e : ib (t / g) = (o : K) := by
        rw [map_div₀, ← ho', mul_div_assoc, div_self hig, mul_one]
      have hoO : ib (t / g) ∈ O₂ := (htr _).1 (by rw [e]; exact o.2)
      have e2 : ib t = (⟨_, hoO⟩ : O₂) • ib g := by
        show ib t = ib (t / g) * ib g
        rw [map_div₀, div_mul_cancel₀ _ hig]
      rw [e2]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hgT', rfl⟩)
  · have hT0 : (T : Set Kb) = ∅ := Set.not_nonempty_iff_eq_empty.1 hT
    rw [hT0, Set.image_empty] at ht ⊢
    unfold Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spanIn at ht ⊢
    rw [Submodule.span_empty, Submodule.bot_coe, Set.mem_singleton_iff] at ht
    rw [ht]
    exact Submodule.zero_mem _

theorem valuationExtension : ValuationRingExtends.{u} := by
  intro kb Kb K _ _ _ _ _ N ib β hind Ob hOb
  classical
  have hB := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.subalgebraSpec_properties kb
  letI : IsLocalRing Ob := hB.loc_iff.1 (hB.val hOb).1
  have hinj := ProductChartLift.evalVarsAlgHom_injective ib β hind Ob
  let e : MvPolynomial (Fin N) Ob ≃ₐ[kb] (ProductChartLift.evalVarsAlgHom ib β Ob).range := AlgEquiv.ofInjective _ hinj
  let J : Ideal (MvPolynomial (Fin N) Ob) := (IsLocalRing.maximalIdeal Ob).comap (MvPolynomial.constantCoeff)
  have : J.IsPrime := Ideal.comap_isPrime _ _
  let P : Ideal (ProductChartLift.evalVarsAlgHom ib β Ob).range :=
    J.comap (e.symm : (ProductChartLift.evalVarsAlgHom ib β Ob).range →+* MvPolynomial (Fin N) Ob)
  have hP : P.IsPrime := Ideal.comap_isPrime _ _
  have hmem : ∀ Q ∈ J, ProductChartLift.evalVarsAlgHom ib β Ob Q ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.nonUnitsIn (Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (ProductChartLift.evalVarsAlgHom ib β Ob).range P) := by
    intro Q hQ
    have h1 : e Q ∈ P := by
      show e.symm (e Q) ∈ J
      rw [AlgEquiv.symm_apply_apply]
      exact hQ
    have h2 := mem_nonUnitsIn_localizationAt hP h1
    have h3 : ((e Q : (ProductChartLift.evalVarsAlgHom ib β Ob).range) : K) = ProductChartLift.evalVarsAlgHom ib β Ob Q := rfl
    rwa [h3] at h2
  have hL : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.localizationAt (ProductChartLift.evalVarsAlgHom ib β Ob).range P ∈ Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.spec (ProductChartLift.evalVarsAlgHom ib β Ob).range := ⟨P, hP, rfl⟩
  obtain ⟨O', hO', hdom⟩ := hB.val_ex (hB.spec_iff.1 hL).1
  have hBL : ∀ Q, ProductChartLift.evalVarsAlgHom ib β Ob Q ∈ O' := fun Q =>
    hdom.1 (Algebra.subset_adjoin (Set.mem_union_left _ (show ProductChartLift.evalVarsAlgHom ib β Ob Q ∈ (ProductChartLift.evalVarsAlgHom ib β Ob).range from ⟨Q, rfl⟩)))
  refine ⟨O', hO', fun y => ⟨fun hy => ?_, fun hy => ?_⟩, fun b => ?_⟩
  · by_contra hyn
    rcases hOb y with h | h
    · exact hyn h
    have hy0 : y ≠ 0 := by
      rintro rfl
      exact hyn Ob.zero_mem
    have hnu : (⟨y⁻¹, h⟩ : Ob) ∈ IsLocalRing.maximalIdeal Ob := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      apply hyn
      have h4 := ((hB.isU_iff (⟨y⁻¹, h⟩ : Ob)).2 hu).2.2
      rwa [inv_inv] at h4
    have hQ : (MvPolynomial.C (⟨y⁻¹, h⟩ : Ob) : MvPolynomial (Fin N) Ob) ∈ J := by
      simp only [J, Ideal.mem_comap, MvPolynomial.constantCoeff_C]
      exact hnu
    have h1 := hdom.2 (hmem _ hQ)
    rw [ProductChartLift.evalVarsAlgHom_C] at h1
    apply h1.2
    refine ⟨h1.1, ?_, ?_⟩
    · exact (map_ne_zero ib).2 (inv_ne_zero hy0)
    · show (ib y⁻¹)⁻¹ ∈ O'
      rw [map_inv₀, inv_inv]
      exact hy
  · have h1 := hBL (MvPolynomial.C ⟨y, hy⟩)
    rwa [ProductChartLift.evalVarsAlgHom_C] at h1
  · have hQ : (MvPolynomial.X b : MvPolynomial (Fin N) Ob) ∈ J := by
      simp only [J, Ideal.mem_comap, MvPolynomial.constantCoeff_X]
      exact Ideal.zero_mem _
    have h1 := hdom.2 (hmem _ hQ)
    rwa [ProductChartLift.evalVarsAlgHom_X] at h1

end BallRepresentatives.RestrictedVariables.ContractionDescent

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
