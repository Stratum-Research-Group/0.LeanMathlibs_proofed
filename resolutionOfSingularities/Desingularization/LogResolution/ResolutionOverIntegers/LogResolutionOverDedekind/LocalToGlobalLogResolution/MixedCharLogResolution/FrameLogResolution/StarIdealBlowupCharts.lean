import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.LogChartData
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricResolution Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.BoundaryOrder Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricLogChart.LogChartCombinatorics
open Desingularization.LogResolution.BirationalAlgebra.LogCharts (laurentMonomial)
open Desingularization.LogResolution.BirationalAlgebra.ToricFans (IsFacetFunctional IsFace saturationClosure StarSubdivisionNormalFan)
universe u

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {πb : IdealSheaf k K} {T : EtaleChartStructure k}
  {V : PointSpace k K} {η : Subalgebra k K} {w : components V (πb) η → ℚ} {A : Subalgebra k K}
  {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
  {a₀ : Fin r → ℤ}

theorem laurentMonomial_eq_mul_sub (e : Fin r → Kˣ) (a g : Fin r → ℤ) : laurentMonomial e a = laurentMonomial e (a - g) * laurentMonomial e g := by
  rw [← Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_add, sub_add_cancel]

theorem isGeneratedOn_starIdeal (hI : IdealSheafProperties k) (hL : OrdIsMonoidValuation k) (hCG : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToroidalChartNeighborhood.ExistsLogCoordOfLogChart k T) (hMonomialUnitLogCoord : MonomialEqUnitMulLogCoordMonomial k) (hGS : StarSubdivisionSetting T πb V η)
    (hηV : η ∈ V) (hηS : IsStratum (πb) η) (hw : ∀ ξ, 0 < w ξ)
    (hch : IsToricLogChart T (πb) A e Q y W a₀) (hAV : spec A ⊆ V) {R : Subalgebra k K} (hRA : R ∈ spec A)
    (hRη : R ≤ η) (hU : ∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (πb), R₁ ≤ ρ → R ≤ ρ) {N : ℕ}
    {Γ : Set (Fin r → ℤ)} (hΓ : ∀ g ∈ Γ, g ∈ Q ∧ (N : ℚ) ≤ weightedOrderSum V (πb) η w (laurentMonomial e g))
    (hcov : ∀ a ∈ Q, (N : ℚ) ≤ weightedOrderSum V (πb) η w (laurentMonomial e a) → ∃ g ∈ Γ, a - g ∈ Q) :
    IsGeneratedOn A (starIdeal V (πb) η w N) (laurentMonomial e '' Γ) := by
  have hΓA : laurentMonomial e '' Γ ⊆ A := by rintro x ⟨g, hg, rfl⟩; exact laurentMonomial_mem_of_isToricLogChart hch (hΓ g hg).1
  refine ⟨hΓA, fun R₁ hR₁ => ?_⟩
  have hAR₁ := le_of_mem_spec hR₁
  by_cases h : R₁ ≤ η
  · rw [starIdeal_eq_spanIn_monomialsOfWeightGE hL hCG hMonomialUnitLogCoord hGS hch hR₁ h N]
    apply Set.Subset.antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨a, ha, rfl, hN⟩
      obtain ⟨g, hg, hag⟩ := hcov a ha hN
      have : laurentMonomial e a = (⟨laurentMonomial e (a - g), hAR₁ (laurentMonomial_mem_of_isToricLogChart hch hag)⟩ : R₁) • laurentMonomial e g := by
        rw [Subalgebra.smul_def]; exact laurentMonomial_eq_mul_sub e a g
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg, rfl⟩)
    · apply Submodule.span_mono
      rintro x ⟨g, hg, rfl⟩
      exact ⟨g, (hΓ g hg).1, rfl, (hΓ g hg).2⟩
  · rw [starIdeal_of_not_le (boundaryIdeal_subset hGS _) h]
    apply Set.Subset.antisymm
    · obtain ⟨a, ha, hua, hpos⟩ := exists_isUnitIn_weightedOrderSum_pos_of_not_le hL hI hCG hMonomialUnitLogCoord hGS hηV hηS hw hch hAV hRA hRη hU hR₁ h
      obtain ⟨n, hn⟩ := exists_le_weightedOrderSum_laurentMonomial_nsmul hL hI hGS hηV (hAV hRA) hRη (laurentMonomial_mem_boundaryMonoid_of_isToricLogChart hch hRA (boundaryIdeal_subset hGS _) ha) hpos N
      have hna : n • a ∈ Q := AddSubmonoid.nsmul_mem _ ha n
      obtain ⟨g, hg, hng⟩ := hcov (n • a) hna hn
      have hu : IsUnitIn R₁ (laurentMonomial e (n • a)) := by rw [Desingularization.LogResolution.BirationalAlgebra.LogCharts.MonomialRadicals.laurentMonomial_nsmul]; exact isUnitIn_pow hua n
      rw [laurentMonomial_eq_mul_sub e (n • a) g, mul_comm] at hu
      have hug := NormalAffineChart.IsUnitIn.of_mul_left hu (hAR₁ (laurentMonomial_mem_of_isToricLogChart hch (hΓ g hg).1)) (hAR₁ (laurentMonomial_mem_of_isToricLogChart hch hng))
      exact subset_spanIn_of_isUnitIn_mem (Submodule.subset_span ⟨g, hg, rfl⟩) hug
    · exact spanIn_subset_self (hΓA.trans hAR₁)

theorem spanIn_spanIn_of_le {R₀ R₁ : Subalgebra k K} (hle : R₀ ≤ R₁) (S : Set K) :
    spanIn R₁ (spanIn R₀ S) = spanIn R₁ S := by
  apply Set.Subset.antisymm
  · have := spanIn_subset_spanIn_of_le hle S
    unfold spanIn at this ⊢
    exact Submodule.span_le.mpr this
  · unfold spanIn
    exact Submodule.span_mono (Submodule.subset_span)

end

section
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {πb : IdealSheaf k K} {T : EtaleChartStructure k}
  {V : PointSpace k K} {η : Subalgebra k K} {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)}
  {y : Fin c → K} {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem isLocalSubalgebra_of_isNormalVariety (hB : ChartAxioms k) (hVar : VarietyProperties k) {W' : PointSpace k K} (hW : IsNormalVariety W') {P : Subalgebra k K}
    (hP : P ∈ W') : IsLocalSubalgebra P := by
  obtain ⟨A', -, hPA, -⟩ := hVar.pt hW hP
  exact (hB.spec_iff.mp hPA).1

theorem mem_normalizedBlowup_of_isUnitIn (hB : ChartAxioms k) (hVar : VarietyProperties k) (hN : NormalizedBlowupProperties k) {J : IdealSheaf k K} (hVv : IsNormalVariety V) (hJ : IsCoherentIdeal V J)
    (hAV : spec A ⊆ V) {Γ : Set (Fin r → ℤ)} (hGen : IsGeneratedOn A J (laurentMonomial e '' Γ)) {j : Fin r → ℤ} (hj : j ∈ Γ)
    {P : Subalgebra k K} (hPV : P ∈ V) (hAP : A ≤ P) (hu : IsUnitIn P (laurentMonomial e j)) : P ∈ normalizedBlowup V J ∧ P ∈ spec A := by
  have hPA : P ∈ spec A := hVar.chart_mem hVv hAV hPV hAP
  refine ⟨(hN.of_princ hVv hJ hPV).mpr ⟨1, ?_⟩, hPA⟩
  rw [hGen.2 P hPA, spanIn_singleton_one]
  exact Set.Subset.antisymm (spanIn_subset_self (hGen.1.trans hAP))
    (subset_spanIn_of_isUnitIn_mem (Submodule.subset_span ⟨j, hj, rfl⟩) hu)

theorem mem_of_mem_normalizedBlowup_of_isUnitIn (hB : ChartAxioms k) (hVar : VarietyProperties k) (hN : NormalizedBlowupProperties k) {J : IdealSheaf k K} (hVv : IsNormalVariety V) (hJ : IsCoherentIdeal V J)
    (hAV : spec A ⊆ V) {Γ : Set (Fin r → ℤ)} (hGen : IsGeneratedOn A J (laurentMonomial e '' Γ)) {j : Fin r → ℤ} (hj : j ∈ Γ)
    {P : Subalgebra k K} (hPN : P ∈ normalizedBlowup V J) (hAP : A ≤ P) (hu : IsUnitIn P (laurentMonomial e j)) : P ∈ V ∧ P ∈ spec A := by
  have hNv := (hN.var hVv hJ).1
  have hloc := isLocalSubalgebra_of_isNormalVariety hB hVar hNv hPN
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

theorem ne_facetFunctional_of_weighted_sum {r n : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {φ : Fin n → ((Fin r → ℤ) →+ ℤ)} {wt : Fin n → ℚ}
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

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.StarSubdivisionChart
