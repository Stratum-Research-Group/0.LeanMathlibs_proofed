import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.StarIdealPullback
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.LogCharts
universe u

def weightAtLeastMonomials {k K : Type u} [Field k] [Field K] [Algebra k K] (V : BirationalSpace k K) (π : IdealSheaf k K) (η : Subalgebra k K)
    (w : components V π η → ℚ) (N : ℕ) {r : ℕ} (e : Fin r → Kˣ) (Q : AddSubmonoid (Fin r → ℤ)) : Set K :=
  {x | ∃ a ∈ Q, x = laurentMonomial e a ∧ (N : ℚ) ≤ weightedOrder V π η w (laurentMonomial e a)}

section
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {X : BirationalSpace k K} {π₀ : IdealSheaf k K}
  {V : BirationalSpace k K} {η : Subalgebra k K} {w : components V (pullback X π₀) η → ℚ}

theorem mem_monomials_components (hI : IdealSheafProperties k) (hGS : IsGoodOver X π₀ V) {R : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η)
    {m : K} (hm : m ∈ monomials (pullback X π₀) R) (ξ : components V (pullback X π₀) η) : m ∈ monomials (pullback X π₀) ξ.1 :=
  monomials_pullback_subset_of_le hI hGS hR ξ.2.1 (hRη.trans ξ.2.2.1) hm

theorem weightedOrder_unit_mul (hL : LocalToricProperties k) (hGS : IsGoodOver X π₀ V) {R : Subalgebra k K} (hRη : R ≤ η) {u : K}
    (hu : IsUnitIn R u) (x : K) : weightedOrder V (pullback X π₀) η w (u * x) = weightedOrder V (pullback X π₀) η w x :=
  weightedOrder_congr fun ξ => ord_unit_mul hL (isPoint_of_mem hGS.2.2.1 ξ.2.1) ξ.2.2.2 (LocalSubalgebras.IsUnitIn.mono (hRη.trans ξ.2.2.1) hu) x

theorem weightedOrder_pow_of_le (hL : LocalToricProperties k) (hI : IdealSheafProperties k) (hGS : IsGoodOver X π₀ V) (hηV : η ∈ V) {R : Subalgebra k K}
    (hR : R ∈ V) (hRη : R ≤ η) {m : K} (hm : m ∈ monomials (pullback X π₀) R) (n : ℕ) :
    weightedOrder V (pullback X π₀) η w (m ^ n) = n * weightedOrder V (pullback X π₀) η w m :=
  weightedOrder_pow (hL.fin K X π₀ V hGS η hηV) n fun ξ =>
    ord_pow hL (isPoint_of_mem hGS.2.2.1 ξ.2.1) ξ.2.2.2 (pullback_subset_of_isGoodOver hGS _) (mem_monomials_components hI hGS hR hRη hm ξ) n

theorem weightedOrder_pos_of_ord_ne_zero (hL : LocalToricProperties k) (hI : IdealSheafProperties k) (hGS : IsGoodOver X π₀ V) (hηV : η ∈ V) (hw : ∀ ξ, 0 < w ξ)
    {R : Subalgebra k K} (hR : R ∈ V) (hRη : R ≤ η) {m : K} (hm : m ∈ monomials (pullback X π₀) R)
    (hpos : ∃ ξ : components V (pullback X π₀) η, ord (pullback X π₀) ξ.1 m ≠ 0) : 0 < weightedOrder V (pullback X π₀) η w m := by
  have hnn : ∀ ξ : components V (pullback X π₀) η, 0 ≤ ord (pullback X π₀) ξ.1 m := fun ξ =>
    ord_nonneg hL (isPoint_of_mem hGS.2.2.1 ξ.2.1) ξ.2.2.2 (mem_monomials_components hI hGS hR hRη hm ξ)
  obtain ⟨ξ, hξ⟩ := hpos
  exact weightedOrder_pos (hL.fin K X π₀ V hGS η hηV) hw hnn ⟨ξ, lt_of_le_of_ne (hnn ξ) (Ne.symm hξ)⟩

variable {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}
  {W : Fin d → K} {a₀ : Fin r → ℤ}

theorem starIdeal_eq_spanIn_weightAtLeastMonomials (hL : LocalToricProperties k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorUnitMul : MonomialDivisorEqUnitMulMonomial k) (hGS : IsGoodOver X π₀ V)
    (hAch : IsLogChart (pullback X π₀) A e Q y W a₀) {R₁ : Subalgebra k K} (hR₁ : R₁ ∈ spec A) (hle : R₁ ≤ η) (N : ℕ) :
    starIdeal V (pullback X π₀) η w N R₁ = spanIn R₁ (weightAtLeastMonomials V (pullback X π₀) η w N e Q) := by
  unfold starIdeal
  apply Set.Subset.antisymm
  · have : {m | m ∈ monomials (pullback X π₀) R₁ ∧ (R₁ ≤ η → (N : ℚ) ≤ weightedOrder V (pullback X π₀) η w m)} ⊆
        (Submodule.span R₁ (weightAtLeastMonomials V (pullback X π₀) η w N e Q) : Set K) := by
      rintro m ⟨hm, hcond⟩
      obtain ⟨a, ha, hu⟩ := exists_mem_isUnitIn_div_laurentMonomial hCG hMonomialDivisorUnitMul hAch hR₁ hm
      have hsplit : m = (m / laurentMonomial e a) * laurentMonomial e a := by
        field_simp [MonomialNonUnits.laurentMonomial_ne_zero e a]
      have hw' : weightedOrder V (pullback X π₀) η w m = weightedOrder V (pullback X π₀) η w (laurentMonomial e a) := by
        conv_lhs => rw [hsplit]
        exact weightedOrder_unit_mul hL hGS hle hu _
      have hE : laurentMonomial e a ∈ weightAtLeastMonomials V (pullback X π₀) η w N e Q := ⟨a, ha, rfl, hw' ▸ hcond hle⟩
      have : m = (⟨m / laurentMonomial e a, hu.1⟩ : R₁) • laurentMonomial e a := by
        rw [Subalgebra.smul_def]; exact hsplit
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span hE)
    exact Submodule.span_le.mpr this
  · apply Submodule.span_mono
    rintro x ⟨a, ha, rfl, hN⟩
    exact ⟨laurentMonomial_mem_monomials_of_isLogChart hAch hR₁ (pullback_subset_of_isGoodOver hGS _) ha, fun _ => hN⟩

theorem exists_weightedOrder_laurentMonomial_pos (hB : SubalgebraSpecProperties k) (hVar : VarietyProperties k) (hL : LocalToricProperties k) (hI : IdealSheafProperties k) (hCG : LogChartPointHasLogCoord k) (hMonomialDivisorUnitMul : MonomialDivisorEqUnitMulMonomial k)
    (hGS : IsGoodOver X π₀ V) (hηV : η ∈ V) (hw : ∀ ξ, 0 < w ξ) (hAch : IsLogChart (pullback X π₀) A e Q y W a₀)
    {R : Subalgebra k K} (hRA : R ∈ spec A) (hR : R ∈ V) (hRη : R ≤ η)
    (hne : (components V (pullback X π₀) η).Nonempty) : ∃ a ∈ Q, 0 < weightedOrder V (pullback X π₀) η w (laurentMonomial e a) := by
  obtain ⟨ξ₀, hξ₀⟩ := hne
  have hξ₀' := hξ₀
  obtain ⟨hξ₀V, hηξ₀, hcomp⟩ := hξ₀'
  have hξ₀A : ξ₀ ∈ spec A := mem_spec_of_le_of_mem hB hVar hGS.2.2.1 hRA hR hξ₀V (hRη.trans hηξ₀)
  obtain ⟨g, hg, hgnu, -⟩ := hcomp.2
  obtain ⟨a, ha, hu⟩ := exists_mem_isUnitIn_div_laurentMonomial hCG hMonomialDivisorUnitMul hAch hξ₀A hg
  have hma := laurentMonomial_mem_monomials_of_isLogChart hAch hRA (pullback_subset_of_isGoodOver hGS _) ha
  refine ⟨a, ha, weightedOrder_pos_of_ord_ne_zero hL hI hGS hηV hw hR hRη hma ⟨⟨ξ₀, hξ₀⟩, fun h0 => hgnu ?_⟩⟩
  have hua : IsUnitIn ξ₀ (laurentMonomial e a) := (ord_eq_zero_iff_isUnitIn hL (isPoint_of_mem hGS.2.2.1 hξ₀V) hcomp
    (mem_monomials_components hI hGS hR hRη hma ⟨ξ₀, hξ₀⟩)).1 h0
  have : g = (g / laurentMonomial e a) * laurentMonomial e a := by field_simp [MonomialNonUnits.laurentMonomial_ne_zero e a]
  rw [this]; exact LocalSubalgebras.IsUnitIn.mul hu hua
end

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ToricModels.MonomialIdeals
