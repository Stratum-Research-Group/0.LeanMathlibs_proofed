import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeInOneVariable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallQuotients
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k]

lemma exists_mem_wallQuotientOpen_dominated_by_comap (hB : SpecLocalizationProperties vk) (hI : IdealSheafProperties vk) (hV : VarietyProperties vk) (hN : NormalizedBlowupProperties vk) {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K}
    {μ : B.K} {N M : ℕ} {a b : IdealSheaf vk A.K} {Ξ : IdealSheaf vk B.K} (hc : IsCubeInOneVariable A B i μ N) (hM : 0 < M)
    (hΞ : B.IsStableIdeal Ξ) (hs : A.IsStableIdeal (wallQuotientIdeal A N M a b)) {R' : Subalgebra vk.integer B.K} (hR' : R' ∈ normalizedBlowup B.variety Ξ)
    {f g : A.K} (hf0 : f ≠ 0) (hg0 : g ≠ 0) (hu : IsUnitIn R' (μ ^ M * i g / i f))
    (hpa : pullback A.variety a (R'.comap (i.restrictScalars vk.integer)) = span (R'.comap (i.restrictScalars vk.integer)) {f})
    (hpb : pullback A.variety b (R'.comap (i.restrictScalars vk.integer)) = span (R'.comap (i.restrictScalars vk.integer)) {g}) :
    ∃ R₀ ∈ wallQuotientOpen A N M a b, Dominates (R'.comap (i.restrictScalars vk.integer)) R₀ := by
  obtain ⟨R, hRX, hdR, hμ, hpμ, C, hR'C⟩ := exists_mem_variety_dominated_of_isCubeInOneVariable hc hR'
  have hR'loc : IsLocalSubalgebra R' := (hB.spec_iff.mp hR'C).1
  have hvarB := (hN.var B.F.var hΞ.1.1).1
  obtain ⟨A', hA', hR'A', -⟩ := hV.pt hvarB hR'
  have hR'n : IsNormal R' := (hB.pt ⟨A', hA', hR'A'⟩).2.1
  have hql : IsLocalSubalgebra (R'.comap (i.restrictScalars vk.integer)) := isLocalSubalgebra_comap i hR'loc
  have hqn : IsNormal (R'.comap (i.restrictScalars vk.integer)) := isNormal_comap i hR'n
  have hdq : Dominates (R'.comap (i.restrictScalars vk.integer)) R := dominates_comap_of_dominates_map i hdR
  have hμ0 : μ ≠ 0 := by
    intro h0; apply hu.2.1; rw [h0, zero_pow hM.ne', zero_mul, zero_div]
  have hμM : μ ^ M ≠ 0 := pow_ne_zero _ hμ0
  have hif : i f ≠ 0 := (map_ne_zero i).mpr hf0
  have hig : i g ≠ 0 := (map_ne_zero i).mpr hg0
  have hfg : f / g ∈ R'.comap (i.restrictScalars vk.integer) := by
    show i (f / g) ∈ R'
    have e : i (f / g) = μ ^ M * (μ ^ M * i g / i f)⁻¹ := by
      rw [map_div₀]; field_simp
    rw [e]; exact R'.mul_mem (R'.pow_mem hμ M) hu.2.2
  have hπR : A.boundaryIdeal R = A.F.π R := hI.pull_self A.F.var A.F.idl hRX
  have hpx : ∀ x ∈ idealPow A.boundaryIdeal (N * M) R, i x / μ ^ M ∈ R' := by
    intro x hx
    have hx' : x ∈ (Submodule.span R (A.F.π R) ^ N) ^ M := by
      rw [← pow_mul]; unfold idealPow at hx; rw [hπR] at hx; exact hx
    exact map_div_pow_mem_of_mem_pow i hdR.1 (P := Submodule.span R (A.F.π R) ^ N) (fun p hp => hpμ p hp) M x hx'
  have hpg : ∀ x ∈ idealPow A.boundaryIdeal (N * M) R, x * g / f ∈ R'.comap (i.restrictScalars vk.integer) := by
    intro x hx
    show i (x * g / f) ∈ R'
    have e : i (x * g / f) = (i x / μ ^ M) * (μ ^ M * i g / i f) := by
      simp only [map_div₀, map_mul]; field_simp
    rw [e]; exact R'.mul_mem (hpx x hx) hu.1
  have hpaR : pullback A.variety a (R'.comap (i.restrictScalars vk.integer)) = span (R'.comap (i.restrictScalars vk.integer)) (a R) := hI.pull_at A.F.var hRX hql hdq
  have hpbR : pullback A.variety b (R'.comap (i.restrictScalars vk.integer)) = span (R'.comap (i.restrictScalars vk.integer)) (b R) := hI.pull_at A.F.var hRX hql hdq
  have hAq : span (R'.comap (i.restrictScalars vk.integer)) (a R) = span (R'.comap (i.restrictScalars vk.integer)) {f} := hpaR.symm.trans hpa
  have hBq : span (R'.comap (i.restrictScalars vk.integer)) (b R) = span (R'.comap (i.restrictScalars vk.integer)) {g} := hpbR.symm.trans hpb
  set c := idealMul (idealPow A.boundaryIdeal (N * M)) b with hc_def
  have hf_in_g : f ∈ span (R'.comap (i.restrictScalars vk.integer)) {g} :=
    mem_span_singleton.mpr ⟨f / g, hfg, (div_mul_cancel₀ f hg0).symm⟩
  have K1 : span (R'.comap (i.restrictScalars vk.integer)) (a R) ⊆ span (R'.comap (i.restrictScalars vk.integer)) (b R) := by
    rw [hAq, hBq]; exact span_subset_of_subset_span (Set.singleton_subset_iff.mpr hf_in_g)
  have K2 : span (R'.comap (i.restrictScalars vk.integer)) (c R) ⊆ span (R'.comap (i.restrictScalars vk.integer)) (a R) := by
    rw [hAq]
    refine span_subset_of_subset_span (span_subset_span_of_le hdq.1 ?_)
    rintro x ⟨p, hp, q, hq, rfl⟩
    have hq' : q ∈ span (R'.comap (i.restrictScalars vk.integer)) {g} := hBq ▸ subset_span hq
    obtain ⟨r, hr, rfl⟩ := mem_span_singleton.mp hq'
    refine mem_span_singleton.mpr ⟨r * (p * g / f), (R'.comap (i.restrictScalars vk.integer)).mul_mem hr (hpg p hp), ?_⟩
    field_simp
  have hT1 : span (R'.comap (i.restrictScalars vk.integer)) (a R ∪ b R) = span (R'.comap (i.restrictScalars vk.integer)) {g} := by
    rw [← hBq]; apply Set.Subset.antisymm
    · exact span_union_subset (subset_span.trans K1) subset_span
    · exact span_mono Set.subset_union_right
  have hT2 : span (R'.comap (i.restrictScalars vk.integer)) (a R ∪ c R) = span (R'.comap (i.restrictScalars vk.integer)) {f} := by
    rw [← hAq]; apply Set.Subset.antisymm
    · exact span_union_subset subset_span (subset_span.trans K2)
    · exact span_mono Set.subset_union_left
  have hs0R : wallQuotientIdeal A N M a b R = span R (spanProductSet R (a R ∪ b R) (a R ∪ c R)) := rfl
  have hsq : span (R'.comap (i.restrictScalars vk.integer)) (wallQuotientIdeal A N M a b R) = span (R'.comap (i.restrictScalars vk.integer)) {g * f} := by
    rw [hs0R, span_span_spanProductSet hdq.1, span_eq_span_iff.mp hT1, span_eq_span_iff.mp hT2, span_singleton_mul_span_singleton]
    rfl
  obtain ⟨R₀, hR₀, hdq0⟩ := hN.up A.F.var hs.1.1 hRX hql hqn hdq ⟨g * f, hsq⟩
  obtain ⟨R00, hR00, _, _, _, C0, _, hR0C, hd00⟩ := id hR₀
  have hl0 : IsLocalSubalgebra R₀ := (hB.spec_iff.mp hR0C).1
  have hRR : R00 = R := hV.dom_eq A.F.var hR00 hRX hql (dominates_trans hdq0 hd00) hdq
  subst hRR
  have hpa0 : pullback A.variety a R₀ = span R₀ (a R00) := hI.pull_at A.F.var hRX hl0 hd00
  have hpb0 : pullback A.variety b R₀ = span R₀ (b R00) := hI.pull_at A.F.var hRX hl0 hd00
  have hpπ0 : A.boundaryIdeal R₀ = span R₀ (A.F.π R00) := hI.pull_at A.F.var hRX hl0 hd00
  have hps0 : pullback A.variety (wallQuotientIdeal A N M a b) R₀ = span R₀ (wallQuotientIdeal A N M a b R00) := hI.pull_at A.F.var hRX hl0 hd00
  obtain ⟨h, hh⟩ := (hN.var A.F.var hs.1.1).2.2.1 R₀ hR₀
  rw [hps0] at hh
  have hh0 : h ≠ 0 := by
    intro h0
    have e : span (R'.comap (i.restrictScalars vk.integer)) {g * f} = span (R'.comap (i.restrictScalars vk.integer)) {h} := by
      rw [← hsq, ← span_span_of_le hdq0.1, hh, span_span_of_le hdq0.1]
    have hmem : g * f ∈ span (R'.comap (i.restrictScalars vk.integer)) {h} := e ▸ subset_span rfl
    obtain ⟨r, _, hr⟩ := mem_span_singleton.mp hmem
    rw [h0, mul_zero] at hr
    exact mul_ne_zero hg0 hf0 hr
  have hprod : Submodule.span R₀ (a R00 ∪ b R00) * Submodule.span R₀ (a R00 ∪ c R00) =
      Submodule.span R₀ {h} := by
    have := hh
    rw [hs0R, span_span_spanProductSet hd00.1] at this
    exact SetLike.coe_injective this
  obtain ⟨t1, -, ht1⟩ := hB.princ_factor hl0 hh0 hprod
  obtain ⟨t2, -, ht2⟩ := hB.princ_factor hl0 hh0 ((mul_comm _ _).trans hprod)
  have hP1 : ∃ t, span R₀ (b R00 ∪ a R00) = span R₀ {t} :=
    ⟨t1, by rw [Set.union_comm]; exact span_eq_span_iff.mpr ht1⟩
  have hP2 : ∃ t, span R₀ (a R00 ∪ c R00) = span R₀ {t} := ⟨t2, span_eq_span_iff.mpr ht2⟩
  have E1 := span_subset_span_of_dominates hB hql hdq0 hP1 K1
  have E2 := span_subset_span_of_dominates hB hql hdq0 hP2 K2
  refine ⟨R₀, ⟨hR₀, ?_, ?_⟩, hdq0⟩
  · rw [hpa0, hpb0]; exact E1
  · rw [hpa0]
    refine Set.Subset.trans ?_ E2
    apply span_subset_of_subset_span
    rintro x ⟨p, hp, q, hq, rfl⟩
    rw [hpb0] at hq
    unfold idealPow at hp
    rw [hpπ0] at hp
    have hcR : c R00 = span R00 {x | ∃ a ∈ ((Submodule.span R00 (A.F.π R00) ^ (N * M) :
        Submodule R00 A.K) : Set A.K), ∃ b' ∈ b R00, x = a * b'} := by
      rw [hc_def]; unfold idealMul idealPow; rw [hπR]
    rw [hcR]
    exact mul_mem_span_span_pow_mul hd00.1 hp hq

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.WallQuotients
