import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartImage
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.BaseChangeChartRing
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.DenominatorIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.IntegralElementValuation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentLocalizationSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentMonomialEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialAdjoinNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.MonomialLocalizationAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.UnitMonomialValuation
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChartSupplement
namespace Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.DenominatorIdealSupplement
open scoped BigOperators
section
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.mem_of_isIntegral_of_exists_unitMonomial_mul_mem {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] [FaithfulSMul k K'] {p : ℕ}
    {B : Subalgebra k K'} {n : ℕ} {Q' : AddSubmonoid (Fin n → ℤ)} {e₁ : Fin n → K'ˣ} {α₁ : Fin n → ℤ}
    (T' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p B Q' e₁ α₁) (hTD : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.ToricFaceDuality) (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChartMonomialStructure k) (hp : p.Prime) (hpu : ¬ IsUnit (p : k))
    (hpm : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast k p) (hsh : ∀ x : K', IsIntegral B x → ∃ N : ℕ, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₁ (N • α₁) * x ∈ B) :
    ∀ x : K', IsIntegral B x → x ∈ B := by
  intro x hx
  have hQ'T := T'.toric
  have hα' := T'.αint
  have hQB : ∀ a ∈ Q', _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₁ a ∈ B := fun a ha => by
    have h : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₁ a ∈ Set.range T'.σ := ⟨_, T'.σmono ⟨a, ha⟩⟩
    rw [T'.range] at h; exact h
  obtain ⟨N, hN⟩ := hsh x hx
  set E := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₁ (N • α₁) with hEdef
  have EB : E ∈ B := hQB _ (Q'.nsmul_mem hα'.1 N)
  have hE0 : E ≠ 0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_ne_zero _ _
  by_contra hxB
  have hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.denominatorIdeal B x ≠ ⊤ := by
    intro h
    have h1 : (1 : B) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.denominatorIdeal B x := h ▸ Submodule.mem_top
    have h2 : ((1 : B) : K') * x ∈ B := h1
    rw [OneMemClass.coe_one, one_mul] at h2
    exact hxB h2
  obtain ⟨P, hPmax, hJP⟩ := Ideal.exists_le_maximal _ hJ
  have hPp := hPmax.isPrime
  set R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt B P with hRdef
  have hBR : B ≤ R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.le_localizationAt B P
  suffices hxR : x ∈ R by
    obtain ⟨a, b, hb, hab⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.mem_localizationAt_iff hPp).1 hxR
    apply hb; apply hJP
    show (b : K') * x ∈ B
    rw [hab, mul_div_cancel₀ _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.coe_ne_zero_of_notMem hb)]; exact a.2
  have hRs : R ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec B := ⟨P, hPp, rfl⟩
  have hMR := hM K' B p Q' e₁ α₁ hp hpu hpm T' R hRs
  have heR : ∀ a ∈ Q', _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₁ a ∈ R := fun a ha => hBR (hQB a ha)
  by_cases hf0 : E * x = 0
  · rw [(mul_eq_zero.mp hf0).resolve_left hE0]; exact R.zero_mem
  obtain ⟨s, h, hexp, hfs⟩ := hMR.1 (E * x) (hBR hN) hf0
  have key : ∀ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₁ q / E ∈ R := by
    intro q hq
    have hqQ : q ∈ Q' := hexp.1 hq
    set F : Set (Fin n → ℤ) := {a | a ∈ Q' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₁ a)} with hF
    have hface : ∀ a ∈ Q', ∀ b ∈ Q', a + b ∈ F ↔ a ∈ F ∧ b ∈ F := by
      intro a ha b hb
      constructor
      · rintro ⟨-, hu⟩
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_add] at hu
        have ha0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_ne_zero e₁ a
        have hb0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_ne_zero e₁ b
        refine ⟨⟨ha, heR a ha, ha0, ?_⟩, ⟨hb, heR b hb, hb0, ?_⟩⟩
        · have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₁ a)⁻¹ = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₁ b * (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₁ a * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₁ b)⁻¹ := by field_simp
          rw [this]; exact R.mul_mem (heR b hb) hu.2.2
        · have : (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₁ b)⁻¹ = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₁ a * (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₁ a * _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₁ b)⁻¹ := by field_simp
          rw [this]; exact R.mul_mem (heR a ha) hu.2.2
      · rintro ⟨⟨-, hua⟩, ⟨-, hub⟩⟩
        refine ⟨Q'.add_mem ha hb, ?_⟩
        rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_add]
        exact ⟨R.mul_mem hua.1 hub.1, mul_ne_zero hua.2.1 hub.2.1, by rw [mul_inv]; exact R.mul_mem hua.2.2 hub.2.2⟩
    have h0F : (0 : Fin n → ℤ) ∈ F := ⟨Q'.zero_mem, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.isUnitIn_one⟩
    obtain ⟨b, hb, f0, hf0F, hbf⟩ := hTD Q' F hQ'T (fun a ha => ha.1) h0F hface (q - N • α₁) (by
      intro lam hl0 hlF hlpos
      obtain ⟨v, hvmul, hvtop, hvexp⟩ := hMR.2.1 lam hl0 (fun a ha hu => hlF a ⟨ha, hu⟩)
        (fun a ha hnu => hlpos a ha (fun hF' => hnu.2 hF'.2))
      have hnn : ∀ y ∈ R, 0 ≤ v y := by
        intro y hy
        by_cases hy0 : y = 0
        · rw [(hvtop y hy).2 hy0]; exact le_top
        obtain ⟨s', h', hexp', hys⟩ := hMR.1 y hy hy0
        rw [hys, hvexp s' h' hexp']
        refine Finset.le_inf (fun a ha => ?_)
        exact_mod_cast hl0 a (hexp'.1 ha)
      have h1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.v_le_v_mul_of_isIntegral R v hvmul hvtop hnn (hBR EB) (hBR hN) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.isIntegral_of_le hBR hx)
      rw [hfs, hvexp s h hexp, hEdef,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.v_unitMonomial_eq heR (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.one_notMem_nonunitMonomialIdeal_localizationAt hPp e₁ Q') lam (fun a ha hu => hlF a ⟨ha, hu⟩) v hvmul hvtop hnn hvexp
          (Q'.nsmul_mem hα'.1 N)] at h1
      have h2 := le_trans h1 (Finset.inf_le hq)
      have h3 : lam (N • α₁) ≤ lam q := by exact_mod_cast h2
      rw [map_sub]; linarith)
    have e2 : q - N • α₁ = b - f0 := by rw [← hbf]; abel
    rw [hEdef, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_sub, e2, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_sub, div_eq_mul_inv]
    exact R.mul_mem (heR b hb) hf0F.2.2.2
  have hx' : x = (∑ q ∈ s, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.unitMonomial e₁ q * h q) / E := by rw [← hfs, mul_div_cancel_left₀ _ hE0]
  rw [hx', Finset.sum_div]
  refine Subalgebra.sum_mem R (fun q hq => ?_)
  rw [← div_mul_eq_mul_div]
  exact R.mul_mem (key q hq) (hexp.2.2 q hq).1

section
variable {k : Type u} [CommRing k] {K K' : Type u} [Field K] [Algebra k K] [Field K'] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K'] [FaithfulSMul k K'] {p : ℕ} {A : Subalgebra k K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)}
  {e : Fin r → Kˣ} {α : Fin r → ℤ} (T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p A Q e α) (t : Fin l → K'ˣ) {Q' : AddSubmonoid (Fin (r + l) → ℤ)}

include T in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.mem_adjoinMonomials_of_isIntegral (hAn : ∀ x : K, IsIntegral A x → x ∈ A)
    (hAf : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (hLN : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.LaurentLocalizationIntegrallyClosed k) (hTD : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.ToricFaceDuality)
    (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChartMonomialStructure k) (hp : p.Prime) (hpu : ¬ IsUnit (p : k)) (hpm : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsMaximalSpanNatCast k p) (hQ'T : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsToric Q')
    (hα' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsInterior Q' (Fin.append α 0)) (ht : AlgebraicIndependent K (fun i => (t i : K')))
    (hadj : IntermediateField.adjoin K (Set.range fun i => (t i : K')) = ⊤)
    (T' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToroidalChart p (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.adjoinMonomials A Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendUnits e t)) Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendUnits e t) (Fin.append α 0)) :
    ∀ x : K', IsIntegral (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.adjoinMonomials A Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendUnits e t)) x → x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.adjoinMonomials A Q' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.appendUnits e t) :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.mem_of_isIntegral_of_exists_unitMonomial_mul_mem T' hTD hM hp hpu hpm (fun _ hx => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.exists_unitMonomial_mul_mem_of_isIntegral T t hAn hAf hLN hQ'T hα' ht hadj hx)
end

end

end Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.DenominatorIdealSupplement
