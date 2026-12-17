import Desingularization.SemistableReduction.LogChartAlgebra.ChartMonomialUnits
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K}
  {V : Desingularization.LogRegularModels.Model k K}

theorem spanIn_one_eq (R : Subalgebra k K) : Desingularization.LogRegularModels.spanIn R {1} = R :=
  Set.Subset.antisymm (spanIn_subset_of_subset (Set.singleton_subset_iff.mpr R.one_mem))
    (subset_spanIn_of_isUnitIn_mem (Submodule.subset_span rfl) (Localizations.isUnitIn_one R))

theorem ne_top_of_two_le_ncard_components {π : Desingularization.LogRegularModels.IdealSheaf k K} {η : Subalgebra k K} (h : 2 ≤ (components V π η).ncard) : η ≠ ⊤ := by
  rintro rfl
  have hsub : components V π ⊤ ⊆ {⊤} := fun ξ hξ => by
    have := hξ.2.1
    exact Set.mem_singleton_iff.mpr (top_le_iff.mp this)
  have := Set.ncard_le_ncard hsub (Set.finite_singleton _)
  rw [Set.ncard_singleton] at this
  omega

theorem isOpenIn_avoiding_finite (hI : CoherentIdealProperties k) (hVar : NormalVarietyProperties k) (hV : Desingularization.LogRegularModels.IsNormalVariety V) (F : Set (Subalgebra k K)) (hF : F.Finite)
    (hFV : ∀ ρ ∈ F, ρ ∈ V ∧ ρ ≠ ⊤) : Desingularization.LogRegularModels.IsOpenSubspace {R₁ | R₁ ∈ V ∧ ∀ ρ ∈ F, ¬ R₁ ≤ ρ} V := by
  induction F, hF using Set.Finite.induction_on with
  | empty =>
    have : {R₁ | R₁ ∈ V ∧ ∀ ρ ∈ (∅ : Set (Subalgebra k K)), ¬ R₁ ≤ ρ} = V := by ext; simp
    rw [this]; exact isOpenIn_self hV
  | @insert ρ F _ _ ih =>
    have h1 := (hI.closure hV (hFV ρ (Set.mem_insert _ _)).1 (hFV ρ (Set.mem_insert _ _)).2).2
    have h2 := ih (fun ρ' hρ' => hFV ρ' (Set.mem_insert_of_mem _ hρ'))
    have : {R₁ | R₁ ∈ V ∧ ∀ ρ' ∈ insert ρ F, ¬ R₁ ≤ ρ'} =
        {R₁ | R₁ ∈ V ∧ ¬ R₁ ≤ ρ} ∩ {R₁ | R₁ ∈ V ∧ ∀ ρ' ∈ F, ¬ R₁ ≤ ρ'} := by
      ext R₁; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_inter_iff, forall_eq_or_imp]; tauto
    rw [this]; exact hVar.inter h1 h2

variable {η : Subalgebra k K} {w : components V (Desingularization.LogRegularModels.pullback X π₀) η → ℚ}

theorem exists_nsmul_le_weightedOrderSum (hL : LocalToricStructure k) (hI : CoherentIdealProperties k) (hGS : IsGoodModelOver X π₀ V) (hηV : η ∈ V) {R : Subalgebra k K}
    (hR : R ∈ V) (hRη : R ≤ η) {r : ℕ} {e : Fin r → Kˣ} {a : Fin r → ℤ} (hm : laurentMonomial e a ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R)
    (hpos : 0 < weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w (laurentMonomial e a)) (N : ℕ) :
    ∃ n : ℕ, (N : ℚ) ≤ weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w (laurentMonomial e (n • a)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((N : ℚ) / weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w (laurentMonomial e a))
  refine ⟨n, ?_⟩
  rw [ConeMonomials.laurentMonomial_nsmul, weightedOrderSum_pow_of_mem_monomials hL hI hGS hηV hR hRη hm n]
  rwa [div_le_iff₀ hpos] at hn

theorem isIdealSheaf_starIdeal (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hI : CoherentIdealProperties k) (hL : LocalToricStructure k) (hGC : ExistsLogChartNearPoint k)
    (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorUnit : MonomialDivisorUnitTimesMonomial k) (hGS : IsGoodModelOver X π₀ V) (hηV : η ∈ V)
    (hηS : IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) η) (hw : ∀ ξ, 0 < w ξ) (hcard : 2 ≤ (components V (Desingularization.LogRegularModels.pullback X π₀) η).ncard) (N : ℕ) :
    Desingularization.LogRegularModels.IsCoherentIdeal V (starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N) := by
  have hVv := hGS.2.2.1
  have hsub := pullback_subset_of_isGoodModelOver hGS
  apply hI.loc
  intro R hR
  by_cases hRη : R ≤ η
  swap
  · obtain ⟨A, hA, hRA, hAsub⟩ := (hI.closure hVv hηV (ne_top_of_two_le_ncard_components hcard)).2.2 R ⟨hR, hRη⟩
    refine ⟨A, {1}, hA, hRA, ⟨Set.singleton_subset_iff.mpr A.one_mem, fun R₁ hR₁ => ?_⟩, 1, rfl, one_ne_zero⟩
    rw [starIdeal_eq_self_of_not_le (hsub _) (hAsub hR₁).2, spanIn_one_eq]
  have hFfin : {ρ | ρ ∈ strata V (Desingularization.LogRegularModels.pullback X π₀) ∧ ¬ R ≤ ρ}.Finite :=
    (hL.strata K X π₀ V hGS).subset fun ρ hρ => hρ.1
  have hUo := isOpenIn_avoiding_finite hI hVar hVv _ hFfin fun ρ hρ =>
    ⟨hρ.1.1, fun h => hρ.2 (h ▸ le_top)⟩
  obtain ⟨A₁, hA₁, hRA₁, hA₁U⟩ := hUo.2 R ⟨hR, fun ρ hρ h => hρ.2 h⟩
  have hA₁V : Desingularization.LogRegularModels.spec A₁ ⊆ V := fun x hx => (hA₁U hx).1
  obtain ⟨S, hSfin, hSA, -, hS⟩ := isIdealSheaf_pullback hI hGS A₁ hA₁ hA₁V
  obtain ⟨s, hsA, hsu, a₀, hch⟩ :=
    hGC K (Desingularization.LogRegularModels.pullback X π₀) A₁ R hA₁ hRA₁ ⟨S, hSfin, hSA, hS⟩ (Classical.choice (hGS.2.2.2.2 R hR))
  set C := Classical.choice (hGS.2.2.2.2 R hR)
  have hsp := (hB.away_chart hA₁ hsA hsu.2.1).2
  have hRA : R ∈ Desingularization.LogRegularModels.spec (away A₁ s) := by rw [hsp]; exact ⟨hRA₁, hsu⟩
  have hAsub : Desingularization.LogRegularModels.spec (away A₁ s) ⊆ Desingularization.LogRegularModels.spec A₁ := by rw [hsp]; exact fun x hx => hx.1
  have hAV := hAsub.trans hA₁V
  have hU : ∀ R₁ ∈ Desingularization.LogRegularModels.spec (away A₁ s), ∀ ρ ∈ strata V (Desingularization.LogRegularModels.pullback X π₀), R₁ ≤ ρ → R ≤ ρ := by
    intro R₁ hR₁ ρ hρ hle
    by_contra hn
    exact (hA₁U (hAsub hR₁)).2 ρ ⟨hρ, hn⟩ hle
  have hHighWeightSubsetAway : highWeightChartMonomials V (Desingularization.LogRegularModels.pullback X π₀) η w N C.e C.Q ⊆ away A₁ s := by
    rintro x ⟨a, ha, rfl, -⟩; exact laurentMonomial_mem hch ha
  obtain ⟨T, hTSubset, hTfin, hTspan⟩ := hB.fin_span (hB.chart hch.1).1 hHighWeightSubsetAway
  have hEsub : ∀ R₁ ∈ Desingularization.LogRegularModels.spec (away A₁ s), highWeightChartMonomials V (Desingularization.LogRegularModels.pullback X π₀) η w N C.e C.Q ⊆ Desingularization.LogRegularModels.spanIn R₁ T := by
    intro R₁ hR₁ x hx
    have : x ∈ Desingularization.LogRegularModels.spanIn (away A₁ s) T := by rw [hTspan]; exact Submodule.subset_span hx
    exact spanIn_subset_spanIn_of_le (le_of_mem_spec hR₁) T this
  have hne : (components V (Desingularization.LogRegularModels.pullback X π₀) η).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨a₁, ha₁, hpos₁⟩ := exists_chart_monomial_weightedOrderSum_pos hB hVar hL hI hCG hMonomialDivisorUnit hGS hηV hw hch hRA hR hRη hne
  obtain ⟨n₁, hn₁⟩ := exists_nsmul_le_weightedOrderSum hL hI hGS hηV hR hRη (laurentMonomial_mem_monomials_of_isEtaleLogChart hch hRA (hsub _) ha₁) hpos₁ N
  have hE₁ : laurentMonomial C.e (n₁ • a₁) ∈ highWeightChartMonomials V (Desingularization.LogRegularModels.pullback X π₀) η w N C.e C.Q :=
    ⟨n₁ • a₁, AddSubmonoid.nsmul_mem _ ha₁ n₁, rfl, hn₁⟩
  have hTne : ∃ f ∈ T, f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hbot : Submodule.span (away A₁ s) T = ⊥ := Submodule.span_eq_bot.mpr hcon
    have hmem : laurentMonomial C.e (n₁ • a₁) ∈ Desingularization.LogRegularModels.spanIn (away A₁ s) T := by
      rw [hTspan]; exact Submodule.subset_span hE₁
    change laurentMonomial C.e (n₁ • a₁) ∈ Submodule.span (away A₁ s) T at hmem
    rw [hbot, Submodule.mem_bot] at hmem
    exact ConeMonomials.laurentMonomial_ne_zero _ _ hmem
  refine ⟨away A₁ s, T, hch.1, hRA, ⟨hTSubset.trans hHighWeightSubsetAway, fun R₁ hR₁ => ?_⟩, hTne⟩
  by_cases h : R₁ ≤ η
  · rw [starIdeal_eq_spanIn_highWeightChartMonomials hL hCG hMonomialDivisorUnit hGS hch hR₁ h N]
    apply Set.Subset.antisymm
    · exact Submodule.span_le.mpr (hEsub R₁ hR₁)
    · exact Submodule.span_mono hTSubset
  · rw [starIdeal_eq_self_of_not_le (hsub _) h]
    apply Set.Subset.antisymm
    · obtain ⟨a, ha, hua, hpos⟩ := exists_chart_monomial_isUnitIn_of_not_le hL hI hCG hMonomialDivisorUnit hGS hηV hηS hw hch hAV hRA hRη hU hR₁ h
      obtain ⟨n, hn⟩ := exists_nsmul_le_weightedOrderSum hL hI hGS hηV hR hRη (laurentMonomial_mem_monomials_of_isEtaleLogChart hch hRA (hsub _) ha) hpos N
      have hE : laurentMonomial C.e (n • a) ∈ highWeightChartMonomials V (Desingularization.LogRegularModels.pullback X π₀) η w N C.e C.Q :=
        ⟨n • a, AddSubmonoid.nsmul_mem _ ha n, rfl, hn⟩
      have hu : Desingularization.LogRegularModels.IsUnitIn R₁ (laurentMonomial C.e (n • a)) := by rw [ConeMonomials.laurentMonomial_nsmul]; exact isUnitIn_pow hua n
      exact subset_spanIn_of_isUnitIn_mem (hEsub R₁ hR₁ hE) hu
    · exact spanIn_subset_of_subset ((hTSubset.trans hHighWeightSubsetAway).trans (le_of_mem_spec hR₁))
end

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals
