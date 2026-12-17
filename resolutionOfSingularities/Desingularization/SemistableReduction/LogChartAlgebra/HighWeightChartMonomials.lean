import Desingularization.SemistableReduction.LogChartAlgebra.StarIdealPullback
namespace Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution Desingularization.CommutativeAlgebraAndCones.RationalCones Desingularization.SemistableReduction.BirationalAlgebra.LogCharts
universe u

def highWeightChartMonomials {k K : Type u} [Field k] [Field K] [Algebra k K] (V : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (η : Subalgebra k K)
    (w : components V π η → ℚ) (N : ℕ) {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) : Set K :=
  {x | ∃ a ∈ Q, x = laurentMonomial e a ∧ (N : ℚ) ≤ weightedOrderSum V π η w (laurentMonomial e a)}

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : Desingularization.LogRegularModels.Model k K} {π₀ : Desingularization.LogRegularModels.IdealSheaf k K}
  {V : Desingularization.LogRegularModels.Model k K} {η : Subalgebra k K} {w : components V (Desingularization.LogRegularModels.pullback X π₀) η → ℚ}

theorem mem_monomials_components_of_le (hI : CoherentIdealProperties k) (hGS : IsGoodModelOver X π₀ V) {R : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η)
    {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R) (ξ : components V (Desingularization.LogRegularModels.pullback X π₀) η) : m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) ξ.1 :=
  monomials_subset_of_le hI hGS hR ξ.2.1 (hRη.trans ξ.2.2.1) hm

theorem weightedOrderSum_unit_mul (hL : LocalToricStructure k) (hGS : IsGoodModelOver X π₀ V) {R : Subalgebra k K} (hRη : R ≤ η) {u : K}
    (hu : Desingularization.LogRegularModels.IsUnitIn R u) (x : K) : weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w (u * x) = weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w x :=
  weightedOrderSum_congr fun ξ => ord_unit_mul hL (isPoint_of_mem hGS.2.2.1 ξ.2.1) ξ.2.2.2 (Localizations.IsUnitIn.mono (hRη.trans ξ.2.2.1) hu) x

theorem weightedOrderSum_pow_of_mem_monomials (hL : LocalToricStructure k) (hI : CoherentIdealProperties k) (hGS : IsGoodModelOver X π₀ V) (hηV : η ∈ V) {R : Subalgebra k K}
    (hR : R ∈ V) (hRη : R ≤ η) {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R) (n : ℕ) :
    weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w (m ^ n) = n * weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w m :=
  weightedOrderSum_pow (hL.fin K X π₀ V hGS η hηV) n fun ξ =>
    ord_pow hL (isPoint_of_mem hGS.2.2.1 ξ.2.1) ξ.2.2.2 (pullback_subset_of_isGoodModelOver hGS _) (mem_monomials_components_of_le hI hGS hR hRη hm ξ) n

theorem weightedOrderSum_pos_of_ord_ne_zero (hL : LocalToricStructure k) (hI : CoherentIdealProperties k) (hGS : IsGoodModelOver X π₀ V) (hηV : η ∈ V) (hw : ∀ ξ, 0 < w ξ)
    {R : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η) {m : K} (hm : m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R)
    (hpos : ∃ ξ : components V (Desingularization.LogRegularModels.pullback X π₀) η, ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 m ≠ 0) : 0 < weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w m := by
  have hnn : ∀ ξ : components V (Desingularization.LogRegularModels.pullback X π₀) η, 0 ≤ ord (Desingularization.LogRegularModels.pullback X π₀) ξ.1 m := fun ξ =>
    ord_nonneg hL (isPoint_of_mem hGS.2.2.1 ξ.2.1) ξ.2.2.2 (mem_monomials_components_of_le hI hGS hR hRη hm ξ)
  obtain ⟨ξ, hξ⟩ := hpos
  exact weightedOrderSum_pos (hL.fin K X π₀ V hGS η hηV) hw hnn ⟨ξ, lt_of_le_of_ne (hnn ξ) (Ne.symm hξ)⟩

variable {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}
  {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem starIdeal_eq_spanIn_highWeightChartMonomials (hL : LocalToricStructure k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorUnit : MonomialDivisorUnitTimesMonomial k) (hGS : IsGoodModelOver X π₀ V)
    (hAch : IsEtaleLogChart (Desingularization.LogRegularModels.pullback X π₀) A e Q y W a₀) {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ Desingularization.LogRegularModels.spec A) (hle : R₁ ≤ η) (N : ℕ) :
    starIdeal V (Desingularization.LogRegularModels.pullback X π₀) η w N R₁ = Desingularization.LogRegularModels.spanIn R₁ (highWeightChartMonomials V (Desingularization.LogRegularModels.pullback X π₀) η w N e Q) := by
  unfold starIdeal
  apply Set.Subset.antisymm
  · have : {m | m ∈ Desingularization.LogRegularModels.monomials (Desingularization.LogRegularModels.pullback X π₀) R₁ ∧ (R₁ ≤ η → (N : ℚ) ≤ weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w m)} ⊆
        (Submodule.span R₁ (highWeightChartMonomials V (Desingularization.LogRegularModels.pullback X π₀) η w N e Q) : Set K) := by
      rintro m ⟨hm, hcond⟩
      obtain ⟨a, ha, hu⟩ := exists_isU_div_laurentMonomial hCG hMonomialDivisorUnit hAch hR₁ hm
      have hsplit : m = (m / laurentMonomial e a) * laurentMonomial e a := by
        field_simp [ConeMonomials.laurentMonomial_ne_zero e a]
      have hw' : weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w m = weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w (laurentMonomial e a) := by
        conv_lhs => rw [hsplit]
        exact weightedOrderSum_unit_mul hL hGS hle hu _
      have hE : laurentMonomial e a ∈ highWeightChartMonomials V (Desingularization.LogRegularModels.pullback X π₀) η w N e Q := ⟨a, ha, rfl, hw' ▸ hcond hle⟩
      have : m = (⟨m / laurentMonomial e a, hu.1⟩ : R₁) • laurentMonomial e a := by
        rw [Subalgebra.smul_def]; exact hsplit
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hE)
    exact Submodule.span_le.mpr this
  · apply Submodule.span_mono
    rintro x ⟨a, ha, rfl, hN⟩
    exact ⟨laurentMonomial_mem_monomials_of_isEtaleLogChart hAch hR₁ (pullback_subset_of_isGoodModelOver hGS _) ha, fun _ => hN⟩

theorem exists_chart_monomial_weightedOrderSum_pos (hB : SubalgebraSpectrumProperties k) (hVar : NormalVarietyProperties k) (hL : LocalToricStructure k) (hI : CoherentIdealProperties k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorUnit : MonomialDivisorUnitTimesMonomial k)
    (hGS : IsGoodModelOver X π₀ V) (hηV : η ∈ V) (hw : ∀ ξ, 0 < w ξ) (hAch : IsEtaleLogChart (Desingularization.LogRegularModels.pullback X π₀) A e Q y W a₀)
    {R : Subalgebra k K} (hRA : R ∈ Desingularization.LogRegularModels.spec A) (hR : R ∈ V) (hRη : R ≤ η)
    (hne : (components V (Desingularization.LogRegularModels.pullback X π₀) η).Nonempty) : ∃ a ∈ Q, 0 < weightedOrderSum V (Desingularization.LogRegularModels.pullback X π₀) η w (laurentMonomial e a) := by
  obtain ⟨ξ₀, hξ₀⟩ := hne
  have hξ₀' := hξ₀
  obtain ⟨hξ₀V, hηξ₀, hcomp⟩ := hξ₀'
  have hξ₀A : ξ₀ ∈ Desingularization.LogRegularModels.spec A := mem_spec_of_le_of_mem_spec hB hVar hGS.2.2.1 hRA hR hξ₀V (hRη.trans hηξ₀)
  obtain ⟨g, hg, hgnu, -⟩ := hcomp.2
  obtain ⟨a, ha, hu⟩ := exists_isU_div_laurentMonomial hCG hMonomialDivisorUnit hAch hξ₀A hg
  have hma := laurentMonomial_mem_monomials_of_isEtaleLogChart hAch hRA (pullback_subset_of_isGoodModelOver hGS _) ha
  refine ⟨a, ha, weightedOrderSum_pos_of_ord_ne_zero hL hI hGS hηV hw hR hRη hma ⟨⟨ξ₀, hξ₀⟩, fun h0 => hgnu ?_⟩⟩
  have hua : Desingularization.LogRegularModels.IsUnitIn ξ₀ (laurentMonomial e a) := (ord_eq_zero_iff_isUnitIn hL (isPoint_of_mem hGS.2.2.1 hξ₀V) hcomp
    (mem_monomials_components_of_le hI hGS hR hRη hma ⟨ξ₀, hξ₀⟩)).1 h0
  have : g = (g / laurentMonomial e a) * laurentMonomial e a := by field_simp [ConeMonomials.laurentMonomial_ne_zero e a]
  rw [this]; exact Localizations.IsUnitIn.mul hu hua
end

end Desingularization.SemistableReduction.BirationalAlgebra.ToricResolution.MonomialIdeals
