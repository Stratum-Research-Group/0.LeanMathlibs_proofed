import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StarIdealGeneration
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {X : PointSpace k K} {π₀ : IdealSheaf k K} {T : EtaleChartStructure k}
  {V : PointSpace k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem isLocalSubalgebra_of_mem (hB : ChartAxioms k) (hVar : VarietyProperties k) {W' : PointSpace k K} (hW : IsNormalVariety W') {P : Subalgebra k K}
    (hP : P ∈ W') : IsLocalSubalgebra P := by
  obtain ⟨A', -, hPA, -⟩ := hVar.pt hW hP
  exact (hB.spec_iff.mp hPA).1

theorem exists_isToricLogChart_normalizedBlowupChart (hB : ChartAxioms k) (hI : IdealSheafProperties k) (hN : NormalizedBlowupProperties k) (hLogChartMonomialBlowupChart : LogChartMonomialBlowupChart k T) (hCS : LogChartSaturatedBaseChange k T)
    (hGS : IsGoodLogSetting X π₀ V) {J : IdealSheaf k K} (hch : IsToricLogChart T (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V)
    {Γ : Set (Fin r → ℤ)} (hGen : IsGeneratedOn A J (laurentMonomial e '' Γ)) (hΓfin : Γ.Finite) (hΓQ : Γ ⊆ Q)
    {j : Fin r → ℤ} (hj : j ∈ Γ) :
    ∃ M : AddSubmonoid (Fin r → ℤ), (M : Set (Fin r → ℤ)) = saturationClosure Q Γ j ∧ Q ≤ M ∧
      spec (normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j)) ⊆ normalizedBlowup V J ∧ A ≤ normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j) ∧
      IsToricLogChart T (pullback X π₀) (normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j)) e M y W a₀ := by
  obtain ⟨M, hMs, hMfg, hblc⟩ := hLogChartMonomialBlowupChart K (pullback X π₀) A r c d e Q y W a₀ Γ j hch hΓfin hΓQ hj
  have hMm : ∀ a, a ∈ M ↔ a ∈ saturationClosure Q Γ j := fun a => by rw [← hMs]; rfl
  have hQM : Q ≤ M := fun a ha => (hMm a).mpr
    ⟨1, one_pos, by rw [one_smul]; exact AddSubmonoid.subset_closure (Or.inl ha)⟩
  have hsat : ∀ a, ∀ n : ℕ, 0 < n → n • a ∈ M → a ∈ M := by
    intro a n hn ha
    obtain ⟨m, hm, hcl⟩ := (hMm _).mp ha
    exact (hMm a).mpr ⟨m * n, Nat.mul_pos hm hn, by rw [← smul_smul]; exact hcl⟩
  have hspecN : spec (normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j)) ⊆ normalizedBlowup V J := fun R' hR' =>
    ((hN.charts hGS.2.2.1 hAV hGen).mpr ⟨laurentMonomial e j, ⟨j, hj, rfl⟩, Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_ne_zero e j, hR'⟩).1
  have hAB : A ≤ normalizedBlowupChart A (laurentMonomial e '' Γ) (laurentMonomial e j) := by
    rw [hblc]; exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hrad : ∀ R ∈ spec (Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ M, f = laurentMonomial e a})),
      radicalIn R (pullback X π₀ R) = radicalIn R {laurentMonomial e a₀} := by
    intro R hR
    rw [← hblc] at hR
    exact radicalIn_pullback_eq_radicalIn_laurentMonomial hB hI hGS hch hAV (hB.spec_iff.mp hR).1 (hAB.trans (le_of_mem_spec hR))
  refine ⟨M, hMs, hQM, hspecN, hAB, ?_⟩
  rw [hblc]
  exact (hCS K (pullback X π₀) (pullback X π₀) A r c d e Q M y W a₀ hch hQM hMfg hsat hrad).2

theorem mem_normalizedBlowup_of_isUnitIn (hB : ChartAxioms k) (hVar : VarietyProperties k) (hN : NormalizedBlowupProperties k) {J : IdealSheaf k K} (hVv : IsNormalVariety V) (hJ : IsCoherentIdeal V J)
    (hAV : spec A ⊆ V) {Γ : Set (Fin r → ℤ)} (hGen : IsGeneratedOn A J (laurentMonomial e '' Γ)) {j : Fin r → ℤ} (hj : j ∈ Γ)
    {P : Subalgebra k K} (hPV : P ∈ V) (hAP : A ≤ P) (hu : IsUnitIn P (laurentMonomial e j)) : P ∈ normalizedBlowup V J ∧ P ∈ spec A := by
  have hPA : P ∈ spec A := hVar.chart_mem hVv hAV hPV hAP
  refine ⟨(hN.of_princ hVv hJ hPV).mpr ⟨1, ?_⟩, hPA⟩
  rw [hGen.2 P hPA, spanIn_one_eq]
  exact Set.Subset.antisymm (spanIn_subset_self (hGen.1.trans hAP))
    (subset_spanIn_of_isUnitIn_mem (Submodule.subset_span ⟨j, hj, rfl⟩) hu)

theorem mem_spec_of_mem_normalizedBlowup_of_isUnitIn (hB : ChartAxioms k) (hVar : VarietyProperties k) (hN : NormalizedBlowupProperties k) {J : IdealSheaf k K} (hVv : IsNormalVariety V) (hJ : IsCoherentIdeal V J)
    (hAV : spec A ⊆ V) {Γ : Set (Fin r → ℤ)} (hGen : IsGeneratedOn A J (laurentMonomial e '' Γ)) {j : Fin r → ℤ} (hj : j ∈ Γ)
    {P : Subalgebra k K} (hPN : P ∈ normalizedBlowup V J) (hAP : A ≤ P) (hu : IsUnitIn P (laurentMonomial e j)) : P ∈ V ∧ P ∈ spec A := by
  have hNv := (hN.var hVv hJ).1
  have hloc := isLocalSubalgebra_of_mem hB hVar hNv hPN
  obtain ⟨P₀, ⟨hP₀A, hdom⟩, -⟩ := hB.centre hloc hAP
  have hAP₀ := le_of_mem_spec hP₀A
  have hjP₀ : laurentMonomial e j ∈ P₀ := hAP₀ (hGen.1 ⟨j, hj, rfl⟩)
  have hu₀ : IsUnitIn P₀ (laurentMonomial e j) := by
    by_contra hn
    exact (hdom.2 ⟨hjP₀, hn⟩).2 hu
  have hP₀N := (mem_normalizedBlowup_of_isUnitIn hB hVar hN hVv hJ hAV hGen hj (hAV hP₀A) hAP₀ hu₀).1
  have heq := hVar.dom_eq hNv hPN hP₀N hloc (NormalAffineChart.dominates_refl P) hdom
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
  obtain ⟨a, ha, ha0, ha1⟩ := exists_eq_zero_pos_of_isFacetFunctional_ne (hfac i₀) (hfac i₁) (fun h => hne (hinj h).symm)
  have hsum : wt i₁ * (φ i₁ a : ℚ) ≤ ∑ i, wt i * (φ i a : ℚ) :=
    Finset.single_le_sum (f := fun i => wt i * (φ i a : ℚ))
      (fun i _ => mul_nonneg (hwnn i) (by exact_mod_cast (hfac i).1 a ha)) (Finset.mem_univ i₁)
  have hpos : 0 < wt i₁ * (φ i₁ a : ℚ) := mul_pos hi₁ (by exact_mod_cast ha1)
  have := hψ a
  rw [heq, ha0] at this
  simp at this
  linarith
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics
