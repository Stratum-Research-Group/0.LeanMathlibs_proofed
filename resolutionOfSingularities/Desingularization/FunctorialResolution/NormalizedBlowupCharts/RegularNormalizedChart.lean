import Desingularization.FunctorialResolution.NormalizedBlowupCharts.RegularityTransfer.RegularityTransfer
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.NormalizedBlowupCharts

open Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.NormalizedBlowupCharts.RegularityTransfer

theorem exists_regular_normalized_chart : ExistsRegularNormalizedChart.{u} := by
  intro k _ A _ _ 𝔞 IS hsm f hf𝔞 hf
  classical
  have hu : IsUnit (algebraMap A (FractionRing A) f) :=
    IsLocalization.map_units (FractionRing A) (⟨f, hf⟩ : nonZeroDivisors A)
  let θK : FractionRing A ≃ₐ[FractionRing A] Localization.Away (algebraMap A (FractionRing A) f) :=
    IsLocalization.atUnit (FractionRing A) _ (algebraMap A (FractionRing A) f) hu
  let θ : Localization.Away (algebraMap A (FractionRing A) f) ≃ₐ[A] FractionRing A :=
    (θK.restrictScalars A).symm
  have hθK : ∀ x : FractionRing A,
      θ (algebraMap (FractionRing A) (Localization.Away (algebraMap A (FractionRing A) f)) x) = x := by
    intro x
    show θK.symm _ = x
    simp
  have hθalg : ∀ a : A,
      θ (algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) a) = algebraMap A (FractionRing A) a :=
    fun a => θ.commutes a
  have hθinv : θ (IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f)) *
      algebraMap A (FractionRing A) f = 1 := by
    have h := IsLocalization.Away.mul_invSelf
      (S := Localization.Away (algebraMap A (FractionRing A) f)) (algebraMap A (FractionRing A) f)
    calc θ (IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f)) * algebraMap A (FractionRing A) f
        = θ (IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f)) *
            θ (algebraMap (FractionRing A) _ (algebraMap A (FractionRing A) f)) := by rw [hθK]
      _ = θ (algebraMap (FractionRing A) _ (algebraMap A (FractionRing A) f) *
            IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f)) := by
          rw [map_mul, mul_comm]
      _ = 1 := by rw [h, map_one]
  let SL : Set (Localization.Away (algebraMap A (FractionRing A) f)) :=
    {x | ∃ g ∈ 𝔞, x = algebraMap A (Localization.Away (algebraMap A (FractionRing A) f)) g *
      IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f)}
  let E : Subalgebra A (Localization.Away (algebraMap A (FractionRing A) f)) := Algebra.adjoin A SL
  let C := normalizedBlowupChart (K := FractionRing A) 𝔞 f
  have hC : C = relIntegralClosure E := rfl
  have hS : ∀ x ∈ SL, θ x ∈ ratioSet (FractionRing A) 𝔞 f := by
    rintro x ⟨g, hg, rfl⟩
    refine ⟨g, hg, ?_⟩
    rw [map_mul, hθalg, mul_assoc, hθinv, mul_one]
  refine ⟨C.map (θ : Localization.Away (algebraMap A (FractionRing A) f) →ₐ[A] FractionRing A),
    ?_, ?_, ?_, ?_⟩
  · rintro y ⟨a, ha, hy⟩
    refine Subalgebra.mem_map.mpr ⟨algebraMap A _ a * IsLocalization.Away.invSelf (algebraMap A (FractionRing A) f),
      ?_, ?_⟩
    · rw [hC]
      exact le_relIntegralClosure E (Algebra.subset_adjoin ⟨a, ha, rfl⟩)
    · show θ _ = y
      rw [map_mul, hθalg, ← hy, mul_assoc, mul_comm (algebraMap A (FractionRing A) f), hθinv, mul_one]
  · intro x hx
    have h1 := isIntegral_map_subalgebra
      (θ.symm : FractionRing A →ₐ[A] Localization.Away (algebraMap A (FractionRing A) f)) _ hx
    have h2 : IsIntegral C (θ.symm x) := by
      refine isIntegral_of_subset ?_ h1
      intro z hz
      obtain ⟨w, hw, rfl⟩ := Subalgebra.mem_map.mp hz
      obtain ⟨v, hv, rfl⟩ := Subalgebra.mem_map.mp hw
      simpa using hv
    have h3 : θ.symm x ∈ C :=
      mem_relIntegralClosure_of_isIntegral (D := E) (E := C) (subset_refl _) h2
    exact Subalgebra.mem_map.mpr ⟨θ.symm x, h3, by simp⟩
  · intro D hD y hy
    obtain ⟨z, hz, rfl⟩ := Subalgebra.mem_map.mp hy
    have hzE : IsIntegral E z := mem_relIntegralClosure.mp hz
    have h1 := isIntegral_map_subalgebra
      (θ : Localization.Away (algebraMap A (FractionRing A) f) →ₐ[A] FractionRing A) E hzE
    have hle : E.map (θ : Localization.Away (algebraMap A (FractionRing A) f) →ₐ[A] FractionRing A) ≤
        relIntegralClosure D :=
      Subalgebra.map_le.mpr (Algebra.adjoin_le (fun x hx => hD (hS x hx)))
    exact mem_relIntegralClosure_of_isIntegral hle h1
  · intro q _ g hg hgq
    let ψ := θ.subalgebraMap C
    let p : Ideal C := Ideal.comap ψ.toRingEquiv q
    have : p.IsPrime := Ideal.comap_isPrime _ _
    refine isRegularLocalRing_of_ringEquiv ψ.toRingEquiv q p rfl ?_
    refine isRegularLocalRing_of_away (algebraMap A C g) p ?_ ?_
    · intro hmem
      apply hgq
      have hc : ψ.toRingEquiv (algebraMap A C g) = algebraMap A _ g := ψ.commutes g
      have := Ideal.mem_comap.mp hmem
      rwa [hc] at this
    · intro Q _
      have hreg := RegularityAlongSmooth.regular_of_smooth_over_field
        RegularityUnderFlatMaps.regular_iff_of_flat_of_regular_closedFiber
      unfold RegularityAlongSmooth.RegularOfSmoothOverField at hreg
      exact @hreg k _ _ _ ((algebraMap A _).comp (algebraMap k A)).toAlgebra (hsm f hf𝔞 g hg) Q _

end Desingularization.FunctorialResolution.NormalizedBlowupCharts
