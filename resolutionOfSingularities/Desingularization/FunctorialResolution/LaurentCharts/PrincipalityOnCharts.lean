import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.ChartGenerators
import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.LocalEmbeddings
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
namespace Desingularization.FunctorialResolution.LaurentCharts.PrincipalityOnCharts
universe u

section

def _root_.Desingularization.FunctorialResolution.LaurentCharts.PrincipalOnNormalizedChart : Prop :=
  ∀ (A : Type u) [CommRing A] [IsDomain A] (𝔟 J : Ideal A), _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts 𝔟 J → ∀ f ∈ 𝔟,
    algebraMap A (FractionRing A) f ≠ 0 → ∀ O : Subalgebra A (FractionRing A), _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.IsIntegrallyClosedSubalgebra O →
    (∀ g ∈ 𝔟, algebraMap A (FractionRing A) g * (algebraMap A (FractionRing A) f)⁻¹ ∈ O) →
    ∀ (Q : Ideal O) [Q.IsPrime], ∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
      J.map (algebraMap A (Localization.AtPrime Q)) = Ideal.span {t}

section

variable {A : Type u} [CommRing A] [IsDomain A]

private theorem exists_generator_at_prime (𝔟 J : Ideal A) (hJ : _root_.Desingularization.FunctorialResolution.GoodSetups.IsPrincipalOnBlowupCharts 𝔟 J) (f : A) (hf𝔟 : f ∈ 𝔟)
    (hf : algebraMap A (FractionRing A) f ≠ 0) (O : Subalgebra A (FractionRing A)) (hO : _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.IsIntegrallyClosedSubalgebra O)
    (hgen : ∀ g ∈ 𝔟, algebraMap A (FractionRing A) g * (algebraMap A (FractionRing A) f)⁻¹ ∈ O)
    (Q : Ideal O) [Q.IsPrime] : ∃ t ∈ nonZeroDivisors (Localization.AtPrime Q),
      J.map (algebraMap A (Localization.AtPrime Q)) = Ideal.span {t} := by
  have hle := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.range_chartEmbedding_le 𝔟 f hf O hO hgen
  let ψ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 f →ₐ[A] O :=
    (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 f hf).codRestrict O fun y => hle ⟨y, rfl⟩
  have hψ : Function.Injective ψ := fun a b h =>
    _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding_injective 𝔟 f hf (congrArg Subtype.val h)
  let P : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 f) := Q.comap (ψ : _ →+* O)
  haveI : P.IsPrime := Ideal.comap_isPrime _ Q
  have h := hJ f hf𝔟 P
  refine h.elim fun g hg => ?_
  let h' : Localization.AtPrime P →+* Localization.AtPrime Q :=
    Localization.localRingHom P Q (ψ : _ →+* O) rfl
  have hcomp : h'.comp (algebraMap A (Localization.AtPrime P)) =
      algebraMap A (Localization.AtPrime Q) := by
    ext a
    rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 f)
      (Localization.AtPrime P), Localization.localRingHom_to_map, IsScalarTower.algebraMap_apply A O
      (Localization.AtPrime Q)]
    exact congrArg (algebraMap O (Localization.AtPrime Q)) (ψ.commutes a)
  refine ⟨h' g, ?_, ?_⟩
  · refine mem_nonZeroDivisors_of_ne_zero ?_
    intro h0
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl g
    have ha : a ≠ 0 := by
      intro ha0
      apply nonZeroDivisors.ne_zero hg.1
      rw [ha0]
      exact IsLocalization.mk'_zero _
    change h' (IsLocalization.mk' _ a s) = 0 at h0
    rw [Localization.localRingHom_mk'] at h0
    have h1 := IsLocalization.mk'_eq_zero_iff (M := Q.primeCompl)
      (S := Localization.AtPrime Q) (ψ a) _ |>.mp h0
    refine h1.elim fun m hm => ?_
    have hm0 : (m : O) ≠ 0 := fun h => m.2 (h ▸ Q.zero_mem)
    have hψa : ψ a ≠ 0 := fun h => ha (hψ (h.trans (map_zero ψ).symm))
    exact mul_ne_zero hm0 hψa hm
  · rw [← hcomp, ← Ideal.map_map, hg.2, Ideal.map_span, Set.image_singleton]

end

theorem _root_.Desingularization.FunctorialResolution.LaurentCharts.principal_on_normalized_chart : _root_.Desingularization.FunctorialResolution.LaurentCharts.PrincipalOnNormalizedChart.{u} := fun _A _ _ 𝔟 J hJ f hf𝔟 hf O hO hgen Q _ =>
  exists_generator_at_prime 𝔟 J hJ f hf𝔟 hf O hO hgen Q

end

end Desingularization.FunctorialResolution.LaurentCharts.PrincipalityOnCharts
