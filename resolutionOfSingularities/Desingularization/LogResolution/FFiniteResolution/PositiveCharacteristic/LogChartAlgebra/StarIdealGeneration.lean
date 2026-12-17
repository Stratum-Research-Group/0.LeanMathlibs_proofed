import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.LogChartDataExistence
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K}
  {V : BirationalSpace k K} {η : Subalgebra k K} {w : components V (pullback X π₀) η → ℚ} {A : Subalgebra k K}
  {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K} {W : Fin d → K}
  {a₀ : Fin r → ℤ}

theorem laurentMonomial_eq_sub_mul (e : Fin r → Kˣ) (a g : Fin r → ℤ) : laurentMonomial e a = laurentMonomial e (a - g) * laurentMonomial e g := by
  rw [← MonomialNonUnits.laurentMonomial_add, sub_add_cancel]

theorem isGeneratedOn_starIdeal (hI : IdealSheafProperties k) (hL : LocalToricProperties k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivEqUnitMulMonomial : MonomialDivisorEqUnitMulMonomial k) (hGS : IsGoodOver X π₀ V)
    (hηV : η ∈ V) (hηS : IsStratum (pullback X π₀) η) (hw : ∀ ξ, 0 < w ξ)
    (hch : IsLogChart (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V) {R : Subalgebra k K} (hRA : R ∈ spec A)
    (hRη : R ≤ η) (hU : ∀ R₁ ∈ spec A, ∀ ρ ∈ strata V (pullback X π₀), R₁ ≤ ρ → R ≤ ρ) {N : ℕ}
    {Γ : Set (Fin r → ℤ)} (hΓ : ∀ g ∈ Γ, g ∈ Q ∧ (N : ℚ) ≤ weightedOrder V (pullback X π₀) η w (laurentMonomial e g))
    (hcov : ∀ a ∈ Q, (N : ℚ) ≤ weightedOrder V (pullback X π₀) η w (laurentMonomial e a) → ∃ g ∈ Γ, a - g ∈ Q) :
    IsGeneratedOn A (starIdeal V (pullback X π₀) η w N) (laurentMonomial e '' Γ) := by
  have hΓA : laurentMonomial e '' Γ ⊆ A := by rintro x ⟨g, hg, rfl⟩; exact laurentMonomial_mem_of_isLogChart hch (hΓ g hg).1
  refine ⟨hΓA, fun R₁ hR₁ => ?_⟩
  have hAR₁ := le_of_mem_spec hR₁
  by_cases h : R₁ ≤ η
  · rw [starIdeal_eq_spanIn_weightAtLeastMonomials hL hCG hMonomialDivEqUnitMulMonomial hGS hch hR₁ h N]
    apply Set.Subset.antisymm
    · apply Submodule.span_le.mpr
      rintro x ⟨a, ha, rfl, hN⟩
      obtain ⟨g, hg, hag⟩ := hcov a ha hN
      have : laurentMonomial e a = (⟨laurentMonomial e (a - g), hAR₁ (laurentMonomial_mem_of_isLogChart hch hag)⟩ : R₁) • laurentMonomial e g := by
        rw [Subalgebra.smul_def]; exact laurentMonomial_eq_sub_mul e a g
      rw [SetLike.mem_coe, this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg, rfl⟩)
    · apply Submodule.span_mono
      rintro x ⟨g, hg, rfl⟩
      exact ⟨g, (hΓ g hg).1, rfl, (hΓ g hg).2⟩
  · rw [starIdeal_eq_self_of_not_le (pullback_subset_of_isGoodOver hGS _) h]
    apply Set.Subset.antisymm
    · obtain ⟨a, ha, hua, hpos⟩ := exists_isUnitIn_laurentMonomial_weightedOrder_pos hL hI hCG hMonomialDivEqUnitMulMonomial hGS hηV hηS hw hch hAV hRA hRη hU hR₁ h
      obtain ⟨n, hn⟩ := exists_le_weightedOrder_nsmul hL hI hGS hηV (hAV hRA) hRη (laurentMonomial_mem_monomials_of_isLogChart hch hRA (pullback_subset_of_isGoodOver hGS _) ha) hpos N
      have hna : n • a ∈ Q := AddSubmonoid.nsmul_mem _ ha n
      obtain ⟨g, hg, hng⟩ := hcov (n • a) hna hn
      have hu : IsUnitIn R₁ (laurentMonomial e (n • a)) := by rw [MonomialNonUnits.laurentMonomial_nsmul]; exact isUnitIn_pow hua n
      rw [laurentMonomial_eq_sub_mul e (n • a) g, mul_comm] at hu
      have hug := LocalSubalgebras.IsUnitIn.of_mul_left hu (hAR₁ (laurentMonomial_mem_of_isLogChart hch (hΓ g hg).1)) (hAR₁ (laurentMonomial_mem_of_isLogChart hch hng))
      exact subset_spanIn_of_isUnitIn (Submodule.subset_span ⟨g, hg, rfl⟩) hug
    · exact spanIn_subset_self (hΓA.trans hAR₁)

theorem spanIn_spanIn_of_le {R₀ R₁ : Subalgebra k K} (hle : R₀ ≤ R₁) (S : Set K) :
    spanIn R₁ (spanIn R₀ S) = spanIn R₁ S := by
  apply Set.Subset.antisymm
  · have := spanIn_subset_spanIn_of_le hle S
    unfold spanIn at this ⊢
    exact Submodule.span_le.mpr this
  · unfold spanIn
    exact Submodule.span_mono (Submodule.subset_span)

theorem radicalIn_pullback_eq_laurentMonomial (hB : SubalgebraSpecProperties k) (hI : IdealSheafProperties k) (hGS : IsGoodOver X π₀ V)
    (hch : IsLogChart (pullback X π₀) A e Q y W a₀) (hAV : spec A ⊆ V) {R₁ : Subalgebra k K} (hloc : IsLocalSubalgebra R₁)
    (hAR₁ : A ≤ R₁) : radicalIn R₁ (pullback X π₀ R₁) = radicalIn R₁ {laurentMonomial e a₀} := by
  obtain ⟨RA, ⟨hRA, hdom⟩, -⟩ := hB.centre hloc hAR₁
  have hRAV := hAV hRA
  obtain ⟨RX, hRX, hdomX⟩ := hGS.2.2.2.1 RA hRAV
  have hlocA : IsLocalSubalgebra RA := (hB.spec_iff.mp hRA).1
  have h1 := hI.pull_at (J := π₀) hGS.1 hRX hlocA hdomX
  have h2 := hI.pull_at (J := π₀) hGS.1 hRX hloc (LocalSubalgebras.dominates_trans hdom hdomX)
  have hrad := hch.2.2.2.2.2.2.2.2 RA hRA
  have ht := radicalIn_spanIn_eq_of_le hdom.1 (pullback_subset_of_isGoodOver hGS RA) (le_of_mem_spec hRA (laurentMonomial_mem_of_isLogChart hch hch.2.2.2.2.2.2.1)) hrad
  rw [h1, spanIn_spanIn_of_le hdom.1] at ht
  rw [h2]
  exact ht
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.StarBlowupCharts
