import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.ChartGenerators
import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.LocalEmbeddings
import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.Transfer
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterDefinitions
import Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.TraceIdealComparison
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.SquareRootCharts.PrincipalTraceCentres
namespace Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.DivisionSteps
universe u

section

variable {A : Type u} [CommRing A]

private theorem map_eq_span_of_forall_mul_eq {X : Type u} [CommRing X] [Algebra A X] (ι : X →ₐ[A] FractionRing A)
    (hι : Function.Injective ι) {J : Ideal A} {f : A} (hfJ : f ∈ J)
    (h : ∀ g ∈ J, ∃ t, ι t * algebraMap A _ f = algebraMap A _ g) :
    J.map (algebraMap A X) = Ideal.span {algebraMap A X f} := by
  refine le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr (Ideal.mem_map_of_mem _ hfJ)))
  rw [Ideal.map_le_iff_le_comap]
  intro g hg
  obtain ⟨t, ht⟩ := h g hg
  rw [Ideal.mem_comap, Ideal.mem_span_singleton']
  refine ⟨t, hι ?_⟩
  rw [map_mul, ι.commutes, ι.commutes, ht]

private theorem exists_mul_eq_of_map_eq_span {X : Type u} [CommRing X] [Algebra A X] (ι : X →ₐ[A] FractionRing A)
    {J : Ideal A} {x : X} (h : J.map (algebraMap A X) = Ideal.span {x}) {g : A} (hg : g ∈ J) {f : A}
    (hf : algebraMap A X f = x) : ∃ t, ι t * algebraMap A _ f = algebraMap A _ g := by
  have hmem : algebraMap A X g ∈ Ideal.span {x} := h ▸ Ideal.mem_map_of_mem _ hg
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp hmem
  refine ⟨t, ?_⟩
  rw [← ι.commutes f, ← ι.commutes g, ← map_mul, hf, ht]

variable [IsDomain A]

private theorem map_eq_span_of_mem_chart_ideal (𝔟 : Ideal A) {f : A} (hf : f ∈ 𝔟) (hf0 : algebraMap A (FractionRing A) f ≠ 0)
    [IsDomain (Localization.Away (algebraMap A (FractionRing A) f))]
    (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 f)) [𝔓.IsPrime] :
    𝔟.map (algebraMap A (Localization.AtPrime 𝔓)) = Ideal.span {algebraMap A (Localization.AtPrime 𝔓) f} ∧
      algebraMap A (Localization.AtPrime 𝔓) f ≠ 0 := by
  have hj := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding_injective 𝔟 f hf0
  refine ⟨map_eq_span_of_forall_mul_eq (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 f hf0) hj 𝔓) (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_injective _ hj 𝔓) hf fun g hg => ?_,
    fun h => hf0 (by rw [← (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 f hf0) hj 𝔓).commutes f, h, map_zero])⟩
  obtain ⟨c, hc⟩ := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.exists_chartEmbedding_mul_eq 𝔟 f hf0 hg
  exact ⟨algebraMap _ _ c, by rw [_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_algebraMap]; exact hc⟩

private theorem map_eq_span_generator_of_mem_mul (𝔞 𝔧 : Ideal A) {f : A} (hf : f ∈ 𝔞 * 𝔧) (hf0 : algebraMap A (FractionRing A) f ≠ 0)
    [IsDomain (Localization.Away (algebraMap A (FractionRing A) f))]
    (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) (𝔞 * 𝔧) f)) [𝔓.IsPrime] :
    ∃ a ∈ 𝔞, ∃ _ : algebraMap A (FractionRing A) a ≠ 0,
      𝔞.map (algebraMap A (Localization.AtPrime 𝔓)) = Ideal.span {algebraMap A (Localization.AtPrime 𝔓) a} := by
  have : IsDomain (Localization.AtPrime 𝔓) := IsLocalization.isDomain_of_atPrime _ 𝔓
  have hj := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding_injective (𝔞 * 𝔧) f hf0
  have hιR := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_injective (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding (𝔞 * 𝔧) f hf0) hj 𝔓
  obtain ⟨hR1, hfR⟩ := map_eq_span_of_mem_chart_ideal (𝔞 * 𝔧) hf hf0 𝔓
  obtain ⟨g, hg0, hJ₁⟩ := _root_.Desingularization.FunctorialResolution.SquareRootCharts.exists_eq_span_singleton_of_mul_eq_span_singleton hfR
    (J₁ := 𝔞.map (algebraMap A (Localization.AtPrime 𝔓))) (J₂ := 𝔧.map (algebraMap A (Localization.AtPrime 𝔓)))
    (by rw [← Ideal.map_mul]; exact hR1)
  have hspan : Ideal.span (algebraMap A (Localization.AtPrime 𝔓) '' 𝔞) = Ideal.span {g} := hJ₁
  obtain ⟨_, ⟨a, ha, rfl⟩, u, hu, hau⟩ := _root_.Desingularization.FunctorialResolution.SquareRootCharts.exists_mem_eq_mul_unit_of_mem_span hg0
    (S := algebraMap A (Localization.AtPrime 𝔓) '' 𝔞) (hspan ▸ Ideal.mem_span_singleton_self g)
    (fun s hs => Ideal.mem_span_singleton.mp (hspan ▸ Ideal.subset_span hs))
  refine ⟨a, ha, fun h0 => ?_, by rw [hJ₁, hau, Ideal.span_singleton_mul_right_unit hu]⟩
  rw [← (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding (𝔞 * 𝔧) f hf0) hj 𝔓).commutes a, map_eq_zero_iff _ hιR, hau] at h0
  exact hg0 ((mul_eq_zero.mp h0).resolve_right hu.ne_zero)

private theorem exists_chart_comparison_hom (𝔟 𝔞 : Ideal A) {f a : A} (hf0 : algebraMap A (FractionRing A) f ≠ 0)
    (ha0K : algebraMap A (FractionRing A) a ≠ 0)
    [IsDomain (Localization.Away (algebraMap A (FractionRing A) f))]
    [IsDomain (Localization.Away (algebraMap A (FractionRing A) a))]
    (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔟 f)) [𝔓.IsPrime]
    (h𝔞R : 𝔞.map (algebraMap A (Localization.AtPrime 𝔓)) = Ideal.span {algebraMap A (Localization.AtPrime 𝔓) a}) :
    ∃ φ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a →ₐ[A] Localization.AtPrime 𝔓,
      ∀ c, _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 f hf0) (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding_injective 𝔟 f hf0) 𝔓 (φ c) = _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔞 a ha0K c := by
  have hj := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding_injective 𝔟 f hf0
  have hιR := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_injective (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 f hf0) hj 𝔓
  have hle : (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔞 a ha0K).range ≤ (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 f hf0) hj 𝔓).range := by
    refine _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.range_chartEmbedding_le 𝔞 a ha0K _ (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.isIntegrallyClosed_range_localizationEmbedding _ hj 𝔓 (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.isIntegrallyClosed_range_chartEmbedding 𝔟 f hf0)) fun g hg => ?_
    obtain ⟨t, ht⟩ := exists_mul_eq_of_map_eq_span (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔟 f hf0) hj 𝔓) h𝔞R hg rfl
    exact (AlgHom.mem_range _).mpr ⟨t, by rw [← ht, mul_inv_cancel_right₀ ha0K]⟩
  exact ⟨(AlgEquiv.ofInjective _ hιR).symm.toAlgHom.comp
    ((_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔞 a ha0K).codRestrict _ fun c => hle (AlgHom.mem_range_self _ c)), fun c => by
      rw [← AlgEquiv.ofInjective_apply _ hιR]
      exact congrArg Subtype.val ((AlgEquiv.ofInjective _ hιR).apply_symm_apply _)⟩

set_option maxHeartbeats 800000 in
theorem _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.locally_principal_of_chart_principal (𝔞 𝔧 IS I : Ideal A) {r : ℕ} (𝔡 : Fin r → Ideal A) (m : ℕ)
    (hCP : ∀ a ∈ 𝔞, 𝔧.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a)) =
      Ideal.span {algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a) a} ^ m *
        _root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal (B := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a) IS 𝔡 I)
    {f : A} (hf : f ∈ 𝔞 * 𝔧) (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) (𝔞 * 𝔧) f)) [𝔓.IsPrime] :
    (∃ g ∈ nonZeroDivisors (Localization.AtPrime 𝔓), 𝔞.map (algebraMap A (Localization.AtPrime 𝔓)) = Ideal.span {g}) ∧
    ∀ J ∈ ({IS, I} ∪ Set.range 𝔡 : Set (Ideal A)),
      ∃ g ∈ nonZeroDivisors (Localization.AtPrime 𝔓), J.map (algebraMap A (Localization.AtPrime 𝔓)) = Ideal.span {g} := by
  have hf0 : algebraMap A (FractionRing A) f ≠ 0 := by
    intro h0
    have hL : Subsingleton (Localization.Away (algebraMap A (FractionRing A) f)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (algebraMap A (FractionRing A) f))
        ⟨1, by simp [h0]⟩
    have hC : (1 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) (𝔞 * 𝔧) f) = 0 := Subtype.ext (hL.elim _ _)
    exact ‹𝔓.IsPrime›.ne_top ((Ideal.eq_top_iff_one _).mpr (hC ▸ 𝔓.zero_mem))
  have : IsDomain (Localization.Away (algebraMap A (FractionRing A) f)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  have : IsDomain (Localization.AtPrime 𝔓) := IsLocalization.isDomain_of_atPrime _ 𝔓
  have hj := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding_injective (𝔞 * 𝔧) f hf0
  have hιR := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_injective (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding (𝔞 * 𝔧) f hf0) hj 𝔓
  obtain ⟨a, ha, ha0K, h𝔞R⟩ := map_eq_span_generator_of_mem_mul 𝔞 𝔧 hf hf0 𝔓
  have : IsDomain (Localization.Away (algebraMap A (FractionRing A) a)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ha0K)
  have haR : algebraMap A (Localization.AtPrime 𝔓) a ≠ 0 := by
    intro h0
    apply ha0K
    rw [← (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding (𝔞 * 𝔧) f hf0) hj 𝔓).commutes a, h0, map_zero]
  refine ⟨⟨_, mem_nonZeroDivisors_of_ne_zero haR, h𝔞R⟩, ?_⟩
  obtain ⟨hR1, hfR⟩ := map_eq_span_of_mem_chart_ideal (𝔞 * 𝔧) hf hf0 𝔓
  obtain ⟨φ, hφ⟩ := exists_chart_comparison_hom (𝔞 * 𝔧) 𝔞 hf0 ha0K 𝔓 h𝔞R
  have hφinj : Function.Injective φ := by
    intro c₁ c₂ h
    apply _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding_injective 𝔞 a ha0K
    rw [← hφ, ← hφ, h]
  have hφA : (φ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a →+* Localization.AtPrime 𝔓).comp
      (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a)) = algebraMap A (Localization.AtPrime 𝔓) :=
    φ.comp_algebraMap
  have h𝔧R : 𝔧.map (algebraMap A (Localization.AtPrime 𝔓)) = Ideal.span {algebraMap A (Localization.AtPrime 𝔓) a} ^ m *
      (_root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal (B := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a) IS 𝔡 I).map
        (φ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a →+* Localization.AtPrime 𝔓) := by
    rw [← hφA, ← Ideal.map_map, hCP a ha, Ideal.map_mul, Ideal.map_pow, Ideal.map_span, Set.image_singleton]
    rfl
  have hX : Ideal.span {algebraMap A (Localization.AtPrime 𝔓) a ^ (m + 1)} *
      (_root_.Desingularization.FunctorialResolution.GoodSetups.traceProductIdeal (B := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a) IS 𝔡 I).map
        (φ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a →+* Localization.AtPrime 𝔓) =
      Ideal.span {algebraMap A (Localization.AtPrime 𝔓) f} := by
    rw [← hR1, Ideal.map_mul, h𝔞R, h𝔧R, ← Ideal.span_singleton_pow, pow_succ', mul_assoc]
  obtain ⟨s, hfs, hs⟩ := _root_.Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.exists_eq_mul_of_span_mul_eq_span (pow_ne_zero _ haR) _ hX
  have hs0 : s ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hfs
    exact hfR hfs
  letI : Algebra (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a) (Localization.AtPrime 𝔓) := φ.toRingHom.toAlgebra
  intro J hJ
  obtain ⟨g, hg0, hg⟩ := _root_.Desingularization.FunctorialResolution.SquareRootCharts.map_eq_span_singleton_of_traceProductCenter_map_eq (B := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a)
    (R := Localization.AtPrime 𝔓) hφA.symm hφinj IS 𝔡 I hs0 hs J hJ
  exact ⟨g, mem_nonZeroDivisors_of_ne_zero hg0, hg⟩

end

end Desingularization.FunctorialResolution.GoodSetups.TraceCenterPrincipality.DivisionSteps
