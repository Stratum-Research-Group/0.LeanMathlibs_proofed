import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.PositiveWeightMonomial
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K}
  {V : BirationalSpace k K}

theorem spanIn_one (R : Subalgebra k K) : spanIn R {1} = R :=
  Set.Subset.antisymm (spanIn_subset_self (Set.singleton_subset_iff.mpr R.one_mem))
    (subset_spanIn_of_isUnitIn (Submodule.subset_span rfl) (LocalSubalgebras.isUnitIn_one R))

theorem ne_top_of_two_le_ncard_components {π : IdealSheaf k K} {η : Subalgebra k K} (h : 2 ≤ (components V π η).ncard) : η ≠ ⊤ := by
  rintro rfl
  have hsub : components V π ⊤ ⊆ {⊤} := fun ξ hξ => by
    have := hξ.2.1
    exact Set.mem_singleton_iff.mpr (top_le_iff.mp this)
  have := Set.ncard_le_ncard hsub (Set.finite_singleton _)
  rw [Set.ncard_singleton] at this
  omega

theorem isOpenIn_setOf_forall_not_le (hI : IdealSheafProperties k) (hVar : VarietyProperties k) (hV : IsNormalSeparatedVariety V) (F : Set (Subalgebra k K)) (hF : F.Finite)
    (hFV : ∀ ρ ∈ F, ρ ∈ V ∧ ρ ≠ ⊤) : IsOpenIn {R₁ | R₁ ∈ V ∧ ∀ ρ ∈ F, ¬ R₁ ≤ ρ} V := by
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

variable {η : Subalgebra k K} {w : components V (pullback X π₀) η → ℚ}

theorem exists_le_weightedOrder_nsmul (hL : LocalToricProperties k) (hI : IdealSheafProperties k) (hGS : IsGoodOver X π₀ V) (hηV : η ∈ V) {R : Subalgebra k K}
    (hR : R ∈ V) (hRη : R ≤ η) {r : ℕ} {e : Fin r → Kˣ} {a : Fin r → ℤ} (hm : laurentMonomial e a ∈ monomials (pullback X π₀) R)
    (hpos : 0 < weightedOrder V (pullback X π₀) η w (laurentMonomial e a)) (N : ℕ) :
    ∃ n : ℕ, (N : ℚ) ≤ weightedOrder V (pullback X π₀) η w (laurentMonomial e (n • a)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((N : ℚ) / weightedOrder V (pullback X π₀) η w (laurentMonomial e a))
  refine ⟨n, ?_⟩
  rw [MonomialNonUnits.laurentMonomial_nsmul, weightedOrder_pow_of_le hL hI hGS hηV hR hRη hm n]
  rwa [div_le_iff₀ hpos] at hn

theorem isCoherentIdeal_starIdeal (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hI : IdealSheafProperties k) (hL : LocalToricProperties k) (hGC : LogChartOnBasicOpen k)
    (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hGS : IsGoodOver X π₀ V) (hηV : η ∈ V)
    (hηS : IsStratum (pullback X π₀) η) (hw : ∀ ξ, 0 < w ξ) (hcard : 2 ≤ (components V (pullback X π₀) η).ncard) (N : ℕ) :
    IsCoherentIdeal V (starIdeal V (pullback X π₀) η w N) := by
  have hVv := hGS.2.2.1
  have hsub := pullback_subset_of_isGoodOver hGS
  apply hI.loc
  intro R hR
  by_cases hRη : R ≤ η
  swap
  · obtain ⟨A, hA, hRA, hAsub⟩ := (hI.closure hVv hηV (ne_top_of_two_le_ncard_components hcard)).2.2 R ⟨hR, hRη⟩
    refine ⟨A, {1}, hA, hRA, ⟨Set.singleton_subset_iff.mpr A.one_mem, fun R₁ hR₁ => ?_⟩, 1, rfl, one_ne_zero⟩
    rw [starIdeal_eq_self_of_not_le (hsub _) (hAsub hR₁).2, spanIn_one]
  have hFfin : {ρ | ρ ∈ strata V (pullback X π₀) ∧ ¬ R ≤ ρ}.Finite :=
    (hL.strata K X π₀ V hGS).subset fun ρ hρ => hρ.1
  have hUo := isOpenIn_setOf_forall_not_le hI hVar hVv _ hFfin fun ρ hρ =>
    ⟨hρ.1.1, fun h => hρ.2 (h ▸ le_top)⟩
  obtain ⟨A₁, hA₁, hRA₁, hA₁U⟩ := hUo.2 R ⟨hR, fun ρ hρ h => hρ.2 h⟩
  have hA₁V : spec A₁ ⊆ V := fun x hx => (hA₁U hx).1
  obtain ⟨S, hSfin, hSA, -, hS⟩ := isCoherentIdeal_pullback hI hGS A₁ hA₁ hA₁V
  obtain ⟨s, hsA, hsu, a₀, hch⟩ :=
    hGC K (pullback X π₀) A₁ R hA₁ hRA₁ ⟨S, hSfin, hSA, hS⟩ (Classical.choice (hGS.2.2.2.2 R hR))
  set C := Classical.choice (hGS.2.2.2.2 R hR)
  have hsp := (hB.away_chart hA₁ hsA hsu.2.1).2
  have hRA : R ∈ spec (localizationAway A₁ s) := by rw [hsp]; exact ⟨hRA₁, hsu⟩
  have hAsub : spec (localizationAway A₁ s) ⊆ spec A₁ := by rw [hsp]; exact fun x hx => hx.1
  have hAV := hAsub.trans hA₁V
  have hU : ∀ R₁ ∈ spec (localizationAway A₁ s), ∀ ρ ∈ strata V (pullback X π₀), R₁ ≤ ρ → R ≤ ρ := by
    intro R₁ hR₁ ρ hρ hle
    by_contra hn
    exact (hA₁U (hAsub hR₁)).2 ρ ⟨hρ, hn⟩ hle
  have hWeightMonomialsSubset : weightAtLeastMonomials V (pullback X π₀) η w N C.e C.Q ⊆ localizationAway A₁ s := by
    rintro x ⟨a, ha, rfl, -⟩; exact laurentMonomial_mem_of_isLogChart hch ha
  obtain ⟨T, hTSubset, hTfin, hTspan⟩ := hB.fin_span (hB.chart hch.1).1 hWeightMonomialsSubset
  have hEsub : ∀ R₁ ∈ spec (localizationAway A₁ s), weightAtLeastMonomials V (pullback X π₀) η w N C.e C.Q ⊆ spanIn R₁ T := by
    intro R₁ hR₁ x hx
    have : x ∈ spanIn (localizationAway A₁ s) T := by rw [hTspan]; exact Submodule.subset_span hx
    exact spanIn_subset_spanIn_of_le (le_of_mem_spec hR₁) T this
  have hne : (components V (pullback X π₀) η).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨a₁, ha₁, hpos₁⟩ := exists_weightedOrder_laurentMonomial_pos hB hVar hL hI hCG hMonomialDivisorEqUnitMulMonomial hGS hηV hw hch hRA hR hRη hne
  obtain ⟨n₁, hn₁⟩ := exists_le_weightedOrder_nsmul hL hI hGS hηV hR hRη (laurentMonomial_mem_monomials_of_isLogChart hch hRA (hsub _) ha₁) hpos₁ N
  have hE₁ : laurentMonomial C.e (n₁ • a₁) ∈ weightAtLeastMonomials V (pullback X π₀) η w N C.e C.Q :=
    ⟨n₁ • a₁, AddSubmonoid.nsmul_mem _ ha₁ n₁, rfl, hn₁⟩
  have hTne : ∃ f ∈ T, f ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hbot : Submodule.span (localizationAway A₁ s) T = ⊥ := Submodule.span_eq_bot.mpr hcon
    have hmem : laurentMonomial C.e (n₁ • a₁) ∈ spanIn (localizationAway A₁ s) T := by
      rw [hTspan]; exact Submodule.subset_span hE₁
    change laurentMonomial C.e (n₁ • a₁) ∈ Submodule.span (localizationAway A₁ s) T at hmem
    rw [hbot, Submodule.mem_bot] at hmem
    exact MonomialNonUnits.laurentMonomial_ne_zero _ _ hmem
  refine ⟨localizationAway A₁ s, T, hch.1, hRA, ⟨hTSubset.trans hWeightMonomialsSubset, fun R₁ hR₁ => ?_⟩, hTne⟩
  by_cases h : R₁ ≤ η
  · rw [starIdeal_eq_spanIn_weightAtLeastMonomials hL hCG hMonomialDivisorEqUnitMulMonomial hGS hch hR₁ h N]
    apply Set.Subset.antisymm
    · exact Submodule.span_le.mpr (hEsub R₁ hR₁)
    · exact Submodule.span_mono hTSubset
  · rw [starIdeal_eq_self_of_not_le (hsub _) h]
    apply Set.Subset.antisymm
    · obtain ⟨a, ha, hua, hpos⟩ := exists_isUnitIn_laurentMonomial_weightedOrder_pos hL hI hCG hMonomialDivisorEqUnitMulMonomial hGS hηV hηS hw hch hAV hRA hRη hU hR₁ h
      obtain ⟨n, hn⟩ := exists_le_weightedOrder_nsmul hL hI hGS hηV hR hRη (laurentMonomial_mem_monomials_of_isLogChart hch hRA (hsub _) ha) hpos N
      have hE : laurentMonomial C.e (n • a) ∈ weightAtLeastMonomials V (pullback X π₀) η w N C.e C.Q :=
        ⟨n • a, AddSubmonoid.nsmul_mem _ ha n, rfl, hn⟩
      have hu : IsUnitIn R₁ (laurentMonomial C.e (n • a)) := by rw [MonomialNonUnits.laurentMonomial_nsmul]; exact isUnitIn_pow hua n
      exact subset_spanIn_of_isUnitIn (hEsub R₁ hR₁ hE) hu
    · exact spanIn_subset_self ((hTSubset.trans hWeightMonomialsSubset).trans (le_of_mem_spec hR₁))
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
