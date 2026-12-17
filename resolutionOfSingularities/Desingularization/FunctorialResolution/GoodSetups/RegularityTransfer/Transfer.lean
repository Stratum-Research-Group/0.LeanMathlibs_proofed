import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.ChartGenerators
import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.LocalCharacters
import Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.LocalEmbeddings
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ReesData
import Desingularization.FunctorialResolution.SquareRootCharts.PrincipalTraceCentres
namespace Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.Transfer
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

private theorem exists_localization_iso_of_mem_mul (𝔞 𝔧 : Ideal A) {f a : A} (hf : f ∈ 𝔞 * 𝔧) (ha : a ∈ 𝔞)
    (hf0 : algebraMap A (FractionRing A) f ≠ 0) (ha0K : algebraMap A (FractionRing A) a ≠ 0)
    [IsDomain (Localization.Away (algebraMap A (FractionRing A) f))]
    [IsDomain (Localization.Away (algebraMap A (FractionRing A) a))]
    (𝔓 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) (𝔞 * 𝔧) f)) [𝔓.IsPrime]
    (φ : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a →ₐ[A] Localization.AtPrime 𝔓)
    (hφ : ∀ c, _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding (𝔞 * 𝔧) f hf0) (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding_injective (𝔞 * 𝔧) f hf0) 𝔓 (φ c) = _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔞 a ha0K c)
    (𝔮 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a)) [𝔮.IsPrime] (h𝔮 : ∀ c, c ∈ 𝔮 ↔ ¬ IsUnit (φ c))
    {hh : Localization.AtPrime 𝔮} (hhS : 𝔧.map (algebraMap A (Localization.AtPrime 𝔮)) = Ideal.span {hh}) :
    Nonempty (Localization.AtPrime 𝔮 ≃ₐ[A] Localization.AtPrime 𝔓) := by
  have : IsDomain (Localization.AtPrime 𝔓) := IsLocalization.isDomain_of_atPrime _ 𝔓
  have hj := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding_injective (𝔞 * 𝔧) f hf0
  have hjS := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding_injective 𝔞 a ha0K
  have hιS := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_injective (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔞 a ha0K) hjS 𝔮
  obtain ⟨hR1, hfR⟩ := map_eq_span_of_mem_chart_ideal (𝔞 * 𝔧) hf hf0 𝔓
  obtain ⟨χ, hχ, hχloc⟩ := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.exists_localization_comparison (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding (𝔞 * 𝔧) f hf0) hj (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔞 a ha0K) hjS 𝔓 𝔮 φ hφ h𝔮
  have h𝔞S : 𝔞.map (algebraMap A (Localization.AtPrime 𝔮)) =
      Ideal.span {algebraMap A (Localization.AtPrime 𝔮) a} := by
    refine map_eq_span_of_forall_mul_eq (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔞 a ha0K) hjS 𝔮) hιS ha fun g hg => ?_
    obtain ⟨c, hc⟩ := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.exists_chartEmbedding_mul_eq 𝔞 a ha0K hg
    exact ⟨algebraMap _ _ c, by rw [_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding_algebraMap]; exact hc⟩
  have h𝔞𝔧S : (𝔞 * 𝔧).map (algebraMap A (Localization.AtPrime 𝔮)) =
      Ideal.span {algebraMap A (Localization.AtPrime 𝔮) a * hh} := by
    rw [Ideal.map_mul, h𝔞S, hhS, Ideal.span_singleton_mul_span_singleton]
  have h𝔞𝔧S' := _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.map_eq_span_of_local_hom χ hχloc hf h𝔞𝔧S hR1 hfR
  have hCle : (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding (𝔞 * 𝔧) f hf0).range ≤ (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔞 a ha0K) hjS 𝔮).range := by
    refine _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.range_chartEmbedding_le (𝔞 * 𝔧) f hf0 _ (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.isIntegrallyClosed_range_localizationEmbedding _ hjS 𝔮 (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.isIntegrallyClosed_range_chartEmbedding 𝔞 a ha0K)) fun g hg => ?_
    obtain ⟨t, ht⟩ := exists_mul_eq_of_map_eq_span (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localizationEmbedding (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔞 a ha0K) hjS 𝔮) h𝔞𝔧S' hg rfl
    exact (AlgHom.mem_range _).mpr ⟨t, by rw [← ht, mul_inv_cancel_right₀ hf0]⟩
  exact ⟨AlgEquiv.ofBijective χ ⟨fun z z' h => hιS (by rw [← hχ, ← hχ, h]),
    _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.localization_comparison_surjective (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding (𝔞 * 𝔧) f hf0) hj (_root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.chartEmbedding 𝔞 a ha0K) hjS 𝔓 𝔮 χ hχ hχloc hCle⟩⟩

end

section

theorem _root_.Desingularization.FunctorialResolution.GoodSetups.regular_off_center_mul_of_locally_principal : _root_.Desingularization.FunctorialResolution.GoodSetups.GoodOffCenterMulPrincipal.{u} := by
  intro A _ _ r 𝔞 𝔧 IS 𝔡 d hGood hPrinc f hf 𝔓 _ hIS
  have hf0 : algebraMap A (FractionRing A) f ≠ 0 := by
    intro h0
    have hL : Subsingleton (Localization.Away (algebraMap A (FractionRing A) f)) :=
      IsLocalization.subsingleton (M := Submonoid.powers (algebraMap A (FractionRing A) f))
        ⟨1, by simp [h0]⟩
    have hC : (1 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) (𝔞 * 𝔧) f) = 0 := Subtype.ext (hL.elim _ _)
    exact ‹𝔓.IsPrime›.ne_top ((Ideal.eq_top_iff_one _).mpr (hC ▸ 𝔓.zero_mem))
  have : IsDomain (Localization.Away (algebraMap A (FractionRing A) f)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors hf0)
  obtain ⟨a, ha, ha0K, h𝔞R⟩ := map_eq_span_generator_of_mem_mul 𝔞 𝔧 hf hf0 𝔓
  have : IsDomain (Localization.Away (algebraMap A (FractionRing A) a)) :=
    IsLocalization.isDomain_localization (powers_le_nonZeroDivisors_of_noZeroDivisors ha0K)
  obtain ⟨φ, hφ⟩ := exists_chart_comparison_hom (𝔞 * 𝔧) 𝔞 hf0 ha0K 𝔓 h𝔞R
  obtain ⟨𝔮, h𝔮⟩ : ∃ 𝔮 : Ideal (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a),
      𝔮 = (IsLocalRing.maximalIdeal (Localization.AtPrime 𝔓)).comap φ := ⟨_, rfl⟩
  have : 𝔮.IsPrime := h𝔮 ▸ Ideal.comap_isPrime _ _
  have mem𝔮 : ∀ c, c ∈ 𝔮 ↔ ¬ IsUnit (φ c) := fun c => by
    rw [h𝔮, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hIS' : ¬ (IS.map (algebraMap A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) 𝔞 a)) ≤ 𝔮) := by
    intro hle'
    apply hIS
    rw [Ideal.map_le_iff_le_comap]
    intro s hs
    have h1 := (mem𝔮 _).mp (hle' (Ideal.mem_map_of_mem _ hs))
    rw [φ.commutes, IsScalarTower.algebraMap_apply A (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.normalizedBlowupChart (K := FractionRing A) (𝔞 * 𝔧) f)
      (Localization.AtPrime 𝔓), IsLocalization.AtPrime.isUnit_to_map_iff _ 𝔓,
      Ideal.mem_primeCompl_iff, not_not] at h1
    exact h1
  obtain ⟨hh, -, hhS⟩ := hPrinc a ha 𝔮 hIS'
  obtain ⟨e⟩ := exists_localization_iso_of_mem_mul 𝔞 𝔧 hf ha hf0 ha0K 𝔓 φ hφ 𝔮 mem𝔮 hhS
  exact _root_.Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.isMonomialRegular_of_algEquiv e (hGood a ha 𝔮 hIS')

end

end Desingularization.FunctorialResolution.GoodSetups.RegularityTransfer.Transfer
