import Desingularization.SemistableReduction.LogChartAlgebra.HighWeightChartMonomials
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K}
  {V : Desingularization.LogRegularModels.Model k K} {η : Subalgebra k K} {w : components V (Desingularization.LogRegularModels.pullback X π₀) η → ℚ}
  {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}
  {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem exists_chart_monomial_isUnitIn_of_not_le (hL : LocalToricStructure k) (hI : CoherentIdealProperties k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorUnit : MonomialDivisorUnitTimesMonomial k)
    (hGS : IsGoodModelOver X π₀ V) (hηV : η ∈ V) (hηS : IsStratumPoint (Desingularization.LogRegularModels.pullback X π₀) η) (hw : ∀ ξ, 0 < w ξ)
    (hAch : IsEtaleLogChart (Desingularization.LogRegularModels.pullback X π₀) A e Q y W a₀) (hAV : Desingularization.LogRegularModels.spec A ⊆ V)
    {R : Subalgebra k K} (hRA : R ∈ Desingularization.LogRegularModels.spec A) (hRη : R ≤ η)
    (hU : ∀ R₁ ∈ Desingularization.LogRegularModels.spec A, ∀ ρ ∈ strata V (Desingularization.LogRegularModels.pullback X π₀), R₁ ≤ ρ → R ≤ ρ)
    {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ Desingularization.LogRegularModels.spec A) (hn : ¬ R₁ ≤ η) :
    ∃ a ∈ Q, Desingularization.LogRegularModels.IsUnitIn R₁ (laurentMonomial e a) ∧ 0 < weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w (laurentMonomial e a) := by
  have hRV := hAV hRA
  have hR₁V := hAV hR₁
  have hVv := hGS.2.2.1
  have hsub := pullback_subset_of_isGoodModelOver hGS
  have h1 : (1 : K) ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R₁ := one_mem_mono (hsub _)
  obtain ⟨ρ₁, hρ₁V, hR₁ρ₁, hρ₁S, -, hρ₁c⟩ := hL.face K X π₀ V hGS R₁ hR₁V 1 h1
  have hord1 : ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R₁, ord (Desingularization.LogRegularModels.pullback X π₀) ξ 1 = 0 := fun ξ hξ =>
    (ord_eq_zero_iff_isUnitIn hL (isPoint_of_mem hVv hξ.1) hξ.2.2 (one_mem_mono (hsub _))).2 (Localizations.isUnitIn_one ξ)
  have hcR₁ : ∀ ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R₁, ρ₁ ≤ ξ := fun ξ hξ => (hρ₁c ξ hξ).2 (hord1 ξ hξ)
  have hRρ₁ : R ≤ ρ₁ := hU R₁ hR₁ ρ₁ ⟨hρ₁V, hρ₁S⟩ hR₁ρ₁
  obtain ⟨⟨m, hm, hmu, hmc⟩, -⟩ := hL.gen K X π₀ V hGS R hRV ρ₁ hρ₁V hRρ₁
  have hclaim : ∃ ξ₀ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) η, ¬ ρ₁ ≤ ξ₀ := by
    by_contra hcon
    push_neg at hcon
    obtain ⟨⟨mη, hmη, -, hmηc⟩, -⟩ := hL.gen K X π₀ V hGS R hRV η hηV hRη
    have hmηρ : mη ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) ρ₁ := monomials_subset_of_le hI hGS hRV hρ₁V hRρ₁ hmη
    obtain ⟨η'', hη''V, hρη'', hη''S, -, hη''c⟩ := hL.face K X π₀ V hGS ρ₁ hρ₁V mη hmηρ
    have hceq : components V (Desingularization.LogRegularModels.pullback X π₀) η'' = components V (Desingularization.LogRegularModels.pullback X π₀) η := by
      ext ξ
      constructor
      · rintro ⟨hξV, hη''ξ, hξc⟩
        have hξρ : ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) ρ₁ := ⟨hξV, hρη''.trans hη''ξ, hξc⟩
        have h0 := (hη''c ξ hξρ).1 hη''ξ
        have hξR : ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R := ⟨hξV, hRρ₁.trans (hρη''.trans hη''ξ), hξc⟩
        exact ⟨hξV, (hmηc ξ hξR).2 h0, hξc⟩
      · rintro ⟨hξV, hηξ, hξc⟩
        have hξρ : ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) ρ₁ := ⟨hξV, hcon ξ ⟨hξV, hηξ, hξc⟩, hξc⟩
        have hξR : ξ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R := ⟨hξV, hRη.trans hηξ, hξc⟩
        exact ⟨hξV, (hη''c ξ hξρ).2 ((hmηc ξ hξR).1 hηξ), hξc⟩
    have heq := hL.uniq K X π₀ V hGS R hRV η'' hη''V η hηV (hRρ₁.trans hρη'') hRη hη''S hηS hceq
    exact hn (hR₁ρ₁.trans (heq ▸ hρη''))
  obtain ⟨ξ₀, hξ₀, hnle⟩ := hclaim
  have hξ₀R : ξ₀ ∈ components V (Desingularization.LogRegularModels.pullback X π₀) R := ⟨hξ₀.1, hRη.trans hξ₀.2.1, hξ₀.2.2⟩
  have hord : ord (Desingularization.LogRegularModels.pullback X π₀) ξ₀ m ≠ 0 := fun h0 => hnle ((hmc ξ₀ hξ₀R).2 h0)
  obtain ⟨a, ha, hu⟩ := exists_isU_div_laurentMonomial hCG hMonomialDivisorUnit hAch hRA hm
  have hsplit : laurentMonomial e a = (m / laurentMonomial e a)⁻¹ * m := by
    field_simp [ConeMonomials.laurentMonomial_ne_zero e a, hm.2.1]
  have hwe : weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w (laurentMonomial e a) = weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w m := by
    rw [hsplit]; exact weightedOrderSum_unit_mul hL hGS hRη (Localizations.IsUnitIn.inv hu) m
  have hpos : 0 < weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w (laurentMonomial e a) := by
    rw [hwe]; exact weightedOrderSum_pos_of_ord_ne_zero hL hI hGS hηV hw hRV hRη hm ⟨⟨ξ₀, hξ₀⟩, hord⟩
  have huρ : Desingularization.LogRegularModels.IsUnitIn ρ₁ (laurentMonomial e a) := by
    rw [hsplit]; exact Localizations.IsUnitIn.mul (Localizations.IsUnitIn.mono hRρ₁ (Localizations.IsUnitIn.inv hu)) hmu
  have hmaR₁ := laurentMonomial_mem_monomials_of_isEtaleLogChart hAch hR₁ (hsub _) ha
  have hmaρ₁ := monomials_subset_of_le hI hGS hR₁V hρ₁V hR₁ρ₁ hmaR₁
  have hdivρ := (hL.div K X π₀ V hGS ρ₁ hρ₁V (laurentMonomial e a) hmaρ₁ 1 (one_mem_mono (hsub _))).1
    (by rw [one_div]; exact huρ.2.2)
  have hdivR₁ := (hL.div K X π₀ V hGS R₁ hR₁V (laurentMonomial e a) hmaR₁ 1 h1).2
    (fun ξ hξ => hdivρ ξ ⟨hξ.1, hcR₁ ξ hξ, hξ.2.2⟩)
  refine ⟨a, ha, ⟨hmaR₁.1, ConeMonomials.laurentMonomial_ne_zero e a, ?_⟩, hpos⟩
  rw [← one_div]; exact hdivR₁
end

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals
