import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.KaehlerSpanUnderLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricChartCriterion
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension KaehlerDifferential

universe u

theorem map_smul_D_mem_span_image {B0 B1 : Type*} [CommRing B0] [CommRing B1] (φ : B0 →+* B1) (T0 : Set B0) (g x : B0)
    (h : g • D ℤ B0 x ∈ Submodule.span B0 (D ℤ B0 '' T0)) :
    φ g • D ℤ B1 (φ x) ∈ Submodule.span B1 (D ℤ B1 '' (φ '' T0)) := by
  letI := φ.toAlgebra
  have h1 := kaehlerMap_mem_span_D_image φ T0 _ h
  rw [LinearMap.map_smul, KaehlerDifferential.map_D] at h1
  exact h1

variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ]

theorem existsAwayOmegaSpanned : ExistsAwayOmegaSpanned Λ := by
  intro p _ κ _ _ red ee m sb t ph hB K _ _ _ π A P _ Sg r c Q e α y T hA hSg hgen hα hQA hyA hπR hαN hpR htR hU
    hTf hTR
  haveI : IsNoetherianRing Λ := hB.noeth
  have hBase := chartAxioms_of_isNoetherianRing Λ
  have hRA : localizationAt A P ∈ spec A := ⟨P, inferInstance, rfl⟩
  set R := localizationAt A P with hRdef
  have hAR : A ≤ R := (hBase.spec_iff.1 hRA).2.1
  have hmulR : ∀ z ∈ π R, ∃ x ∈ R, z = x * unitMonomial e α := by
    intro z hz
    rw [hπR] at hz
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨x, x.2, by rw [← hx]; rfl⟩
  have hSgR : ∀ σ ∈ Sg, ∃ x ∈ R, σ = x * unitMonomial e α := fun σ hσ =>
    hmulR σ (by rw [hgen.2 R hRA]; exact Submodule.subset_span hσ)
  choose! xs hxsR hxs using hSgR
  have heα : unitMonomial e α ∈ spanIn R Sg := by
    rw [← hgen.2 R hRA, hπR]; exact Submodule.subset_span rfl
  obtain ⟨b, hbA, hbU, hbS⟩ := (hBase.span_loc (hBase.spec_iff.1 hRA).2).1 heα
  obtain ⟨xp, hxpR, hxp⟩ := hmulR _ hpR
  choose xt hxtR hxt using fun i => hmulR _ (htR i)
  let T1 : Set K := T ∪ xs '' Sg ∪ {b⁻¹, xp} ∪ Set.range xt
  have hT1f : T1.Finite :=
    ((hTf.union (hSg.image xs)).union ((Set.finite_singleton xp).insert _)).union (Set.finite_range _)
  have hT1R : T1 ⊆ R := by
    rintro z (((hz | ⟨σ, hσ, rfl⟩) | hz) | ⟨i, rfl⟩)
    · exact hTR hz
    · exact hxsR σ hσ
    · rcases hz with rfl | rfl
      · exact hbU.2.2
      · exact hxpR
    · exact hxtR i
  obtain ⟨f1, hf1A, hf1U, hT1⟩ := hBase.spread hRA hT1f hT1R
  have hf10 : f1 ≠ 0 := hf1U.2.1
  obtain ⟨hA1, hspec1⟩ := hBase.away_chart hA hf1A hf10
  have hR1 : R ∈ spec (away A f1) := by rw [hspec1]; exact ⟨hRA, hf1U⟩
  have hAA1 := le_away A f1
  have hπ1 : ∀ R' ∈ spec (away A f1), π R' = spanIn R' {unitMonomial e α} ∧ (p : K) ∈ π R' ∧
      ∀ i, algebraMap Λ K (t i) ∈ π R' := by
    intro R' hR'
    have hA1R' : away A f1 ≤ R' := (hBase.spec_iff.1 hR').2.1
    rw [hspec1] at hR'
    obtain ⟨hR'A, -⟩ := hR'
    have hAR' : A ≤ R' := (hBase.spec_iff.1 hR'A).2.1
    have hmem1 : ∀ z ∈ T1, z ∈ R' := fun z hz => hA1R' (hT1 hz)
    have hsing : ∀ x ∈ R', x * unitMonomial e α ∈ spanIn R' {unitMonomial e α} := by
      intro x hx
      have h := Submodule.smul_mem (Submodule.span R' {unitMonomial e α}) (⟨x, hx⟩ : R') (Submodule.subset_span rfl)
      exact h
    have heqspan : spanIn R' Sg = spanIn R' {unitMonomial e α} := by
      unfold spanIn; congr 1
      apply le_antisymm
      · rw [Submodule.span_le]; intro σ hσ
        rw [hxs σ hσ]
        exact hsing _ (hmem1 _ (Or.inl (Or.inl (Or.inr ⟨σ, hσ, rfl⟩))))
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        have hb' : b * unitMonomial e α ∈ spanIn R' Sg := mem_spanIn_of_le hAR' Sg hbS
        have hbinv : b⁻¹ ∈ R' := hmem1 _ (Or.inl (Or.inr (Or.inl rfl)))
        have h := Submodule.smul_mem (Submodule.span R' Sg) (⟨b⁻¹, hbinv⟩ : R') hb'
        have h2 : (⟨b⁻¹, hbinv⟩ : R') • (b * unitMonomial e α) = unitMonomial e α := by
          show b⁻¹ * (b * unitMonomial e α) = unitMonomial e α
          rw [← mul_assoc, inv_mul_cancel₀ hbU.2.1, one_mul]
        rw [h2] at h; exact h
    have hπR' : π R' = spanIn R' {unitMonomial e α} := (hgen.2 R' hR'A).trans heqspan
    refine ⟨hπR', ?_, fun i => ?_⟩
    · rw [hπR', hxp]; exact hsing _ (hmem1 _ (Or.inl (Or.inr (Or.inr rfl))))
    · rw [hπR', hxt i]; exact hsing _ (hmem1 _ (Or.inr ⟨i, rfl⟩))
  have hQ1 : ∀ q ∈ Q, unitMonomial e q ∈ away A f1 := fun q hq => hAA1 (hQA q hq)
  have hy1 : ∀ i, y i ∈ away A f1 := fun i => hAA1 (hyA i)
  set J1 := Ideal.span {(⟨unitMonomial e α, hQ1 α hα.1⟩ : away A f1)} with hJ1
  have hft : Algebra.FiniteType Λ (away A f1 ⧸ J1) := by
    haveI : Algebra.FiniteType Λ (away A f1) := (hBase.chart hA1).2.2.2
    exact Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ Λ J1) (Ideal.Quotient.mkₐ_surjective Λ J1)
  have hJmul : ∀ x ∈ away A f1, ∀ z : away A f1, (z : K) = x * unitMonomial e α → z ∈ J1 := by
    intro x hx z hz
    have : z = ⟨x, hx⟩ * ⟨unitMonomial e α, hQ1 α hα.1⟩ := Subtype.ext hz
    rw [this]; exact Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
  have hker : ∀ l, red l = 0 → algebraMap Λ (away A f1 ⧸ J1) l = 0 := by
    intro l hl
    have hl' : l ∈ Ideal.span (insert (p : Λ) (Set.range t)) := by
      rw [← hB.maxl, ← hB.red_ker]; exact hl
    have hle : Ideal.span (insert (p : Λ) (Set.range t)) ≤ RingHom.ker (algebraMap Λ (away A f1 ⧸ J1)) := by
      rw [Ideal.span_le]
      rintro z (rfl | ⟨i, rfl⟩)
      · show algebraMap Λ (away A f1 ⧸ J1) (p : Λ) = 0
        rw [map_natCast, ← map_natCast (Ideal.Quotient.mk J1), Ideal.Quotient.eq_zero_iff_mem]
        exact hJmul xp (hT1 (Or.inl (Or.inr (Or.inr rfl)))) _ (by simpa using hxp)
      · show algebraMap Λ (away A f1 ⧸ J1) (t i) = 0
        rw [IsScalarTower.algebraMap_apply Λ (away A f1) (away A f1 ⧸ J1), Ideal.Quotient.algebraMap_eq,
          Ideal.Quotient.eq_zero_iff_mem]
        exact hJmul (xt i) (hT1 (Or.inr ⟨i, rfl⟩)) _ (hxt i)
    exact hle hl'
  have hfin := finite_kaehler_of_finiteType_of_isPBasis p red hB.red_surj sb hB.pbasis hft hker
  let ι : A →+* away A f1 ⧸ J1 := (Ideal.Quotient.mk J1).comp (Subalgebra.inclusion hAA1).toRingHom
  let N := Submodule.span (away A f1 ⧸ J1) (D ℤ (away A f1 ⧸ J1) '' (Ideal.Quotient.mk J1 '' monomialParameterSet (away A f1) Q e y))
  have hAeach : ∀ a : A, ∃ g : A, g ∉ P ∧ ι g • D ℤ (away A f1 ⧸ J1) (ι a) ∈ N := by
    intro a
    obtain ⟨g, hgP, hg⟩ := hU (D ℤ _ (Ideal.Quotient.mk _ a))
    refine ⟨g, hgP, ?_⟩
    have hle : Ideal.span {(⟨unitMonomial e α, hQA α hα.1⟩ : A)} ≤ J1.comap (Subalgebra.inclusion hAA1).toRingHom := by
      rw [Ideal.span_le, Set.singleton_subset_iff]; exact Ideal.subset_span rfl
    let φ := Ideal.quotientMap J1 (Subalgebra.inclusion hAA1).toRingHom hle
    rw [kaehlerD_union_range_eq_image_of_monomialParameterSet A Q e y hQA hyA] at hg
    have h := map_smul_D_mem_span_image φ _ _ _ hg
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨Subalgebra.inclusion hAA1 x, ?_, rfl⟩, rfl⟩
    rcases hx with ⟨q, hq, hxq⟩ | ⟨j, hj⟩
    · exact Or.inl ⟨q, hq, hxq⟩
    · exact Or.inr ⟨j, hj⟩
  have hf1unit : IsUnit (ι ⟨f1, hf1A⟩) := by
    have hinv : f1⁻¹ ∈ away A f1 := Algebra.subset_adjoin (Or.inr rfl)
    refine (isUnit_iff_exists_inv.2 ⟨⟨f1⁻¹, hinv⟩, Subtype.ext ?_⟩).map (Ideal.Quotient.mk J1)
    show f1 * f1⁻¹ = 1
    exact mul_inv_cancel₀ hf10
  have hlocB : ∀ z : away A f1 ⧸ J1, ∃ a : A, ∃ n : ℕ, ι ⟨f1, hf1A⟩ ^ n * z = ι a := by
    intro z
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨n, hn⟩ := (hBase.mem_away hf1A hf10).1 w.2
    refine ⟨⟨_, hn⟩, n, ?_⟩
    show (Ideal.Quotient.mk J1 (Subalgebra.inclusion hAA1 ⟨f1, hf1A⟩)) ^ n * Ideal.Quotient.mk J1 w =
      Ideal.Quotient.mk J1 (Subalgebra.inclusion hAA1 ⟨_, hn⟩)
    rw [← map_pow, ← map_mul]
    congr 1
  have htop := primeSaturation_eq_top ι P N ⟨f1, hf1A⟩ hf1unit hlocB hAeach
  obtain ⟨g, hgP, hgN⟩ := exists_not_mem_smul_mem_of_primeSaturation_eq_top ι P N hfin htop
  have hg0 : (g : K) ≠ 0 := fun h0 => hgP (by
    have : g = 0 := Subtype.ext h0
    rw [this]; exact P.zero_mem)
  have hginvR : (g : K)⁻¹ ∈ R := Algebra.subset_adjoin (Or.inr ⟨g, hgP, rfl⟩)
  obtain ⟨f2, hf2A1, hf2U, hT2⟩ := hBase.spread hR1 (Set.finite_singleton ((g : K)⁻¹))
    (Set.singleton_subset_iff.2 hginvR)
  have hf20 : f2 ≠ 0 := hf2U.2.1
  obtain ⟨hA2, hspec2⟩ := hBase.away_chart hA1 hf2A1 hf20
  have hle12 := le_away (away A f1) f2
  let g' : away A f1 := Subalgebra.inclusion hAA1 g
  have hg'U : IsUnit (Subalgebra.inclusion hle12 g') := by
    have hinv : (g : K)⁻¹ ∈ away (away A f1) f2 := hT2 rfl
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hinv⟩, Subtype.ext ?_⟩
    show (g : K) * (g : K)⁻¹ = 1
    exact mul_inv_cancel₀ hg0
  have hU2 := kaehler_mem_span_D_of_smul_mem_of_le_localization (away A f1) (away (away A f1) f2) hle12 ⟨unitMonomial e α, hQ1 α hα.1⟩ Q e y
    (exists_isUnit_mul_eq_inclusion_away hf2A1 hf20) g' hg'U (fun ω => hgN ω)
  have hQ2 : ∀ q ∈ Q, unitMonomial e q ∈ away (away A f1) f2 := fun q hq => hle12 (hQ1 q hq)
  have hy2 : ∀ i, y i ∈ away (away A f1) f2 := fun i => hle12 (hy1 i)
  obtain ⟨m1, hm1, heq1⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.EtaleToricBoundary.exists_away_away_eq hf1A hf2A1 hf10 hf20
  have hf1U' : IsUnitIn R f1 := hf1U
  refine ⟨_, A.mul_mem hf1A hm1, isUnitIn_mul R hf1U' (isUnitIn_mul R (isUnitIn_pow R hf1U' m1) hf2U),
    fun z hz => heq1 ▸ hle12 (hT1 (Or.inl (Or.inl (Or.inl hz)))), fun R' hR' => ?_,
    kaehler_mem_span_D_of_subalgebra_eq heq1 Q e α hα.1 y hQ2 hy2 hU2⟩
  rw [← heq1, hspec2] at hR'
  exact hπ1 R' hR'.1

end ToricChartCriterion
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
