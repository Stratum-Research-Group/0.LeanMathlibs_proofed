import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RegularCharts
import Desingularization.FunctorialResolution.SmoothnessOfRegularAlgebras.OverPerfectFields
import Desingularization.FunctorialResolution.FiniteNormalization.FinitenessOverFiniteType
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.RelativeDimension
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
open AlgebraicGeometry CategoryTheory Desingularization.Functorial Desingularization.SingleBlowup.BlowupResolutions Desingularization.FunctorialResolution.AffineCharts

universe u

namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts

open Desingularization.FunctorialResolution Desingularization.FunctorialResolution.Ingredients

private theorem finiteType_of_integralClosure_ringEquiv {A C L D : Type u} [CommRing A] [CommRing C]
    [CommRing L] [CommRing D] [Algebra C L] [IsFractionRing C L] (i : A →+* C) (hi : i.FiniteType)
    (hfin : Module.Finite C (integralClosure C (FractionRing C))) (Φ : integralClosure C L ≃+* D)
    (j : A →+* D) (hj : ∀ r, Φ (algebraMap C (integralClosure C L) (i r)) = j r) : j.FiniteType := by
  have hfin' : Module.Finite C (integralClosure C L) :=
    Module.Finite.equiv (integralClosureAlgEquivFractionRing C L).symm.toLinearEquiv
  have h2 : (algebraMap C (integralClosure C L)).FiniteType :=
    RingHom.Finite.finiteType (by rw [RingHom.finite_algebraMap]; exact hfin')
  have heq : j = (Φ.toRingHom.comp (algebraMap C (integralClosure C L))).comp i := by
    ext r
    exact (hj r).symm
  rw [heq]
  exact ((RingHom.FiniteType.of_surjective _ Φ.surjective).comp h2).comp hi

theorem chart_finiteType (k : Type u) [Field k] [PerfectField k] {A : Type u} [CommRing A] [IsReduced A]
    [IsNoetherianRing A] [Algebra k A] [Algebra.FiniteType k A] (𝔞 : Ideal A) (f : A) (hf : f ∈ 𝔞) :
    (algebraMap A (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 f)).FiniteType := by
  classical
  obtain ⟨m, c, hc⟩ := Submodule.fg_iff_exists_fin_generating_family.mp (IsNoetherian.noetherian 𝔞)
  have hCfg : (chartSubalgebra 𝔞 f).FG := by
    rw [chartSubalgebra_eq_adjoin 𝔞 f c hc]
    exact Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, rfl⟩
  have hAC : Algebra.FiniteType A (chartSubalgebra 𝔞 f) := (Subalgebra.fg_iff_finiteType _).mp hCfg
  let _ : Algebra k (chartSubalgebra 𝔞 f) :=
    ((algebraMap A (chartSubalgebra 𝔞 f)).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A (chartSubalgebra 𝔞 f) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FiniteType k (chartSubalgebra 𝔞 f) := Algebra.FiniteType.trans (S := A) inferInstance hAC
  have : _root_.IsReduced (chartSubalgebra 𝔞 f) :=
    isReduced_of_injective (chartSubalgebra 𝔞 f).val Subtype.val_injective
  have : IsFractionRing (chartSubalgebra 𝔞 f) (Localization.Away ((algebraMap A (FractionRing A)) f)) :=
    isFractionRing_chartSubalgebra 𝔞 f
  have h1 : @RingHom.FiniteType A (chartSubalgebra 𝔞 f) _ _ (algebraMap A (chartSubalgebra 𝔞 f)) := by
    rw [RingHom.finiteType_algebraMap]; exact hAC
  exact finiteType_of_integralClosure_ringEquiv (L := Localization.Away ((algebraMap A (FractionRing A)) f))
    (algebraMap A (chartSubalgebra 𝔞 f)) h1
    (Desingularization.FunctorialResolution.FiniteNormalization.finite_integralClosure_of_finiteType k _)
    (integralClosureChartEquiv 𝔞 f) _ (integralClosureChartEquiv_algebraMap 𝔞 f)

variable {k : Type u} [Field k] {j : ℕ}

private theorem isRegularLocalRing_atPrime_away {S : Type u} [CommRing S] (x : S)
    (p : Ideal (Localization.Away x)) [hp : p.IsPrime]
    (h : ∀ (P : Ideal S) [P.IsPrime], x ∉ P → IsRegularLocalRing (Localization.AtPrime P)) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  have hx : x ∉ Ideal.comap (algebraMap S (Localization.Away x)) p := by
    intro hm
    exact hp.ne_top (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_comap.mp hm)
      (IsLocalization.Away.algebraMap_isUnit x))
  have := h _ hx
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.localizationLocalizationAtPrimeIsoLocalization (Submonoid.powers x) p).toRingEquiv

theorem normalizedBlowup_smooth_off [PerfectField k] (R : FunctorialBlowupTower k j) (W : Desingularization.Functorial.Variety k) [IsAffine W.scheme] (𝔞 : Ideal Γ(W.scheme, ⊤))
    (hN : IsNormalizedTowerCenter R W 𝔞) [Algebra k Γ(W.scheme, ⊤)] [Algebra.FiniteType k Γ(W.scheme, ⊤)] :
    Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.NormalizedBlowupSmoothAway k (K := FractionRing Γ(W.scheme, ⊤)) 𝔞 (singularLocusIdeal R W) := by
  intro f hf g hg
  have : AlgebraicGeometry.IsReduced W.scheme := W.reduced
  have : _root_.IsReduced Γ(W.scheme, ⊤) := inferInstance
  have : IsNoetherianRing Γ(W.scheme, ⊤) := Algebra.FiniteType.isNoetherianRing k _
  have hB : Algebra.FiniteType Γ(W.scheme, ⊤)
      (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart
        (K := FractionRing Γ(W.scheme, ⊤)) 𝔞 f) :=
    by
      have h := chart_finiteType k 𝔞 f hf
      rw [RingHom.finiteType_algebraMap] at h
      exact h
  have : Algebra.FiniteType k
      (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart
        (K := FractionRing Γ(W.scheme, ⊤)) 𝔞 f) :=
    Algebra.FiniteType.trans (S := Γ(W.scheme, ⊤)) inferInstance hB
  let iL : Algebra k (Localization.Away (algebraMap Γ(W.scheme, ⊤) (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart
        (K := FractionRing Γ(W.scheme, ⊤)) 𝔞 f) g)) :=
    ((algebraMap Γ(W.scheme, ⊤) (Localization.Away (algebraMap Γ(W.scheme, ⊤) (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart
        (K := FractionRing Γ(W.scheme, ⊤)) 𝔞 f) g))).comp (algebraMap k Γ(W.scheme, ⊤))).toAlgebra
  have hfp : Algebra.FinitePresentation (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart
        (K := FractionRing Γ(W.scheme, ⊤)) 𝔞 f) (Localization.Away (algebraMap Γ(W.scheme, ⊤) (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart
        (K := FractionRing Γ(W.scheme, ⊤)) 𝔞 f) g)) :=
    IsLocalization.Away.finitePresentation (S := (Localization.Away (algebraMap Γ(W.scheme, ⊤) (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart
        (K := FractionRing Γ(W.scheme, ⊤)) 𝔞 f) g))) (algebraMap Γ(W.scheme, ⊤) (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart
        (K := FractionRing Γ(W.scheme, ⊤)) 𝔞 f) g)
  have hΓL : Algebra.FiniteType Γ(W.scheme, ⊤) (Localization.Away (algebraMap Γ(W.scheme, ⊤) (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart
        (K := FractionRing Γ(W.scheme, ⊤)) 𝔞 f) g)) :=
    Algebra.FiniteType.trans (S := (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart
        (K := FractionRing Γ(W.scheme, ⊤)) 𝔞 f)) hB Algebra.FiniteType.of_finitePresentation
  have hT : @IsScalarTower k Γ(W.scheme, ⊤) (Localization.Away (algebraMap Γ(W.scheme, ⊤) (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart
        (K := FractionRing Γ(W.scheme, ⊤)) 𝔞 f) g)) _ _ iL.toSMul :=
    @IsScalarTower.of_algebraMap_eq k Γ(W.scheme, ⊤) (Localization.Away (algebraMap Γ(W.scheme, ⊤) (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart
        (K := FractionRing Γ(W.scheme, ⊤)) 𝔞 f) g)) _ _ _ _ _ iL (fun _ => rfl)
  have hL : @Algebra.FiniteType k (Localization.Away (algebraMap Γ(W.scheme, ⊤) (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart
        (K := FractionRing Γ(W.scheme, ⊤)) 𝔞 f) g)) _ _ iL :=
    @Algebra.FiniteType.trans k Γ(W.scheme, ⊤) (Localization.Away (algebraMap Γ(W.scheme, ⊤) (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart
        (K := FractionRing Γ(W.scheme, ⊤)) 𝔞 f) g)) _ _ _ _ iL _ hT inferInstance hΓL
  refine @Desingularization.FunctorialResolution.SmoothnessOfRegularAlgebras.smooth_of_regular_over_perfect
    k _ _ (Localization.Away (algebraMap Γ(W.scheme, ⊤) (Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart
        (K := FractionRing Γ(W.scheme, ⊤)) 𝔞 f) g)) _ iL hL ?_
  intro p _
  exact isRegularLocalRing_atPrime_away _ p
    (fun P _ hP => isRegular_chart_localization R W 𝔞 hN f hf g hg P hP)

end Desingularization.FunctorialResolution.NormalizedBlowupCharts
