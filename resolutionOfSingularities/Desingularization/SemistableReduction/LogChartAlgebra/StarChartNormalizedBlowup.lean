import Desingularization.SemistableReduction.LogChartAlgebra.StarIdealGeneration
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.StarCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K}
  {V : Desingularization.LogRegularModels.Model k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem isLocalSubalgebra_of_mem_variety (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) {W' : Desingularization.LogRegularModels.Model k K} (hW : Desingularization.LogRegularModels.IsNormalVariety W') {P : Subalgebra k K}
    (hP : P ∈ W') : IsLocalSubalgebra P := by
  obtain ⟨A', -, hPA, -⟩ := hVar.pt hW hP
  exact (hB.spec_iff.mp hPA).1

theorem exists_isEtaleLogChart_normalizedBlowupChart (hB : SubalgebraSpectrumProperties k) (hI : CoherentIdealProperties k) (hN : NormalizedBlowupChartDescription k) (hNormBlowupChartEqAdjoinSat : NormalizedBlowupChartEqAdjoinSaturation k) (hCS : LogChartSaturatedExtension k)
    (hGS : IsGoodModelOver X π₀ V) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hch : IsEtaleLogChart (Desingularization.LogRegularModels.pullback X π₀) A e Q y W a₀) (hAV : Desingularization.LogRegularModels.spec A ⊆ V)
    {Γ : Set (Fin r → ℤ)} (hGen : IsGeneratedOn A J (laurentMonomial e '' Γ)) (hΓfin : Γ.Finite) (hΓQ : Γ ⊆ Q)
    {j : Fin r → ℤ} (hj : j ∈ Γ) :
    ∃ M : AddSubmonoid (Fin r → ℤ), (M : Set (Fin r → ℤ)) = saturationAddDifferences Q Γ j ∧ Q ≤ M ∧
      Desingularization.LogRegularModels.spec (normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j)) ⊆ Desingularization.LogRegularModels.normalizedBlowup V J ∧ A ≤ normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j) ∧
      IsEtaleLogChart (Desingularization.LogRegularModels.pullback X π₀) (normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j)) e M y W a₀ := by
  obtain ⟨M, hMs, hMfg, hblc⟩ := hNormBlowupChartEqAdjoinSat K (Desingularization.LogRegularModels.pullback X π₀) A r c d e Q y W a₀ Γ j hch hΓfin hΓQ hj
  have hMm : ∀ a, a ∈ M ↔ a ∈ saturationAddDifferences Q Γ j := fun a => by rw [← hMs]; rfl
  have hQM : Q ≤ M := fun a ha => (hMm a).mpr
    ⟨1, one_pos, by rw [one_smul]; exact AddSubmonoid.subset_closure (Or.inl ha)⟩
  have hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ M → a ∈ M := by
    intro a n hn ha
    obtain ⟨m, hm, hcl⟩ := (hMm _).mp ha
    exact (hMm a).mpr ⟨m * n, Nat.mul_pos hm hn, by rw [← smul_smul]; exact hcl⟩
  have hspecN : Desingularization.LogRegularModels.spec (normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j)) ⊆ Desingularization.LogRegularModels.normalizedBlowup V J := fun R' hR' =>
    ((hN.charts hGS.2.2.1 hAV hGen).mpr ⟨laurentMonomial e j, ⟨j, hj, rfl⟩, ConeMonomials.laurentMonomial_ne_zero e j, hR'⟩).1
  have hAB : A ≤ normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j) := by
    rw [hblc]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hrad : ∀ R ∈ Desingularization.LogRegularModels.spec (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ M, f = laurentMonomial e a})),
      Desingularization.LogRegularModels.radical R (Desingularization.LogRegularModels.pullback X π₀ R) = Desingularization.LogRegularModels.radical R {laurentMonomial e a₀} := by
    intro R hR
    rw [← hblc] at hR
    exact rad_pull_eq_rad_laurentMonomial hB hI hGS hch hAV (hB.spec_iff.mp hR).1 (hAB.trans (le_of_mem_spec hR))
  refine ⟨M, hMs, hQM, hspecN, hAB, ?_⟩
  rw [hblc]
  exact (hCS K (Desingularization.LogRegularModels.pullback X π₀) (Desingularization.LogRegularModels.pullback X π₀) A r c d e Q M y W a₀ hch hQM hMfg hsat hrad).2

theorem mem_normalizedBlowup_of_isU_laurentMonomial (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hN : NormalizedBlowupChartDescription k) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J)
    (hAV : Desingularization.LogRegularModels.spec A ⊆ V) {Γ : Set (Fin r → ℤ)} (hGen : IsGeneratedOn A J (laurentMonomial e '' Γ)) {j : Fin r → ℤ} (hj : j ∈ Γ)
    {P : Subalgebra k K} (hPV : P ∈ V) (hAP : A ≤ P) (hu : Desingularization.LogRegularModels.IsUnitIn P (laurentMonomial e j)) : P ∈ Desingularization.LogRegularModels.normalizedBlowup V J ∧ P ∈ Desingularization.LogRegularModels.spec A := by
  have hPA : P ∈ Desingularization.LogRegularModels.spec A := hVar.chart_mem hVv hAV hPV hAP
  refine ⟨(hN.of_princ hVv hJ hPV).mpr ⟨1, ?_⟩, hPA⟩
  rw [hGen.2 P hPA, spanIn_one_eq]
  exact Set.Subset.antisymm (spanIn_subset_of_subset (hGen.1.trans hAP))
    (subset_spanIn_of_isUnitIn_mem (Submodule.subset_span ⟨j, hj, rfl⟩) hu)

theorem mem_variety_of_mem_normalizedBlowup_of_isU (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hN : NormalizedBlowupChartDescription k) {J : Desingularization.LogRegularModels.IdealSheaf k K} (hVv : Desingularization.LogRegularModels.IsNormalVariety V) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal V J)
    (hAV : Desingularization.LogRegularModels.spec A ⊆ V) {Γ : Set (Fin r → ℤ)} (hGen : IsGeneratedOn A J (laurentMonomial e '' Γ)) {j : Fin r → ℤ} (hj : j ∈ Γ)
    {P : Subalgebra k K} (hPN : P ∈ Desingularization.LogRegularModels.normalizedBlowup V J) (hAP : A ≤ P) (hu : Desingularization.LogRegularModels.IsUnitIn P (laurentMonomial e j)) : P ∈ V ∧ P ∈ Desingularization.LogRegularModels.spec A := by
  have hNv := (hN.var hVv hJ).1
  have hloc := isLocalSubalgebra_of_mem_variety hB hVar hNv hPN
  obtain ⟨P₀, ⟨hP₀A, hdom⟩, -⟩ := hB.centre hloc hAP
  have hAP₀ := le_of_mem_spec hP₀A
  have hjP₀ : laurentMonomial e j ∈ P₀ := hAP₀ (hGen.1 ⟨j, hj, rfl⟩)
  have hu₀ : Desingularization.LogRegularModels.IsUnitIn P₀ (laurentMonomial e j) := by
    by_contra hn
    exact (hdom.2 ⟨hjP₀, hn⟩).2 hu
  have hP₀N := (mem_normalizedBlowup_of_isU_laurentMonomial hB hVar hN hVv hJ hAV hGen hj (hAV hP₀A) hAP₀ hu₀).1
  have heq := hVar.dom_eq hNv hPN hP₀N hloc (Localizations.dominates_refl P) hdom
  rw [heq]
  exact ⟨hAV hP₀A, hP₀A⟩
end

theorem weightedFunctional_ne_facetFunctional {r n : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {φ : Fin n → ((Fin r → ℤ) →+ ℤ)} {wt : Fin n → ℚ}
    (hinj : Function.Injective φ) (hfac : ∀ i, IsFacetFunctional (Q : Set (Fin r → ℤ)) (φ i)) (hwnn : ∀ i, 0 ≤ wt i)
    (htwo : 2 ≤ {i | 0 < wt i}.ncard) (hface : ∃ b ∈ Q, ∀ i, φ i b = 0 ↔ 0 < wt i) {c : ℕ} (hc : 0 < c)
    {ψ₀ : (Fin r → ℤ) →+ ℤ} (hψ : ∀ a, (c : ℚ) * ψ₀ a = ∑ i, wt i * (φ i a : ℚ)) (i₀ : Fin n) : ψ₀ ≠ φ i₀ := by
  intro heq
  obtain ⟨b, -, hb⟩ := hface
  have hcq : (0 : ℚ) < c := by exact_mod_cast hc
  have h0 : ∑ i, wt i * (φ i b : ℚ) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases h : 0 < wt i
    · rw [(hb i).mpr h]; simp
    · rw [le_antisymm (not_lt.mp h) (hwnn i)]; simp
  have hb0 : φ i₀ b = 0 := by
    have := hψ b
    rw [h0, heq] at this
    have : (φ i₀ b : ℚ) = 0 := by
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hcq.ne'
      · exact h
    exact_mod_cast this
  have hw₀ := (hb i₀).mp hb0
  obtain ⟨i₁, hi₁, hne⟩ := Set.exists_ne_of_one_lt_ncard (by omega : 1 < {i | 0 < wt i}.ncard) i₀
  obtain ⟨a, ha, ha0, ha1⟩ := exists_mem_facet_zero_and_pos_of_ne (hfac i₀) (hfac i₁) (fun h => hne (hinj h).symm)
  have hsum : wt i₁ * (φ i₁ a : ℚ) ≤ ∑ i, wt i * (φ i a : ℚ) :=
    Finset.single_le_sum (f := fun i => wt i * (φ i a : ℚ))
      (fun i _ => mul_nonneg (hwnn i) (by exact_mod_cast (hfac i).1 a ha)) (Finset.mem_univ i₁)
  have hpos : 0 < wt i₁ * (φ i₁ a : ℚ) := mul_pos hi₁ (by exact_mod_cast ha1)
  have := hψ a
  rw [heq, ha0] at this
  simp at this
  linarith
end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.StarCharts
