import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.AdjoinMonomialsChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartBaseChange
universe u
open scoped TensorProduct BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
namespace MonomialBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

theorem mem_of_isIntegral_of_exists_unitMonomial_mul_mem {Λ K' : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
    (hM : ChartMonomialProperties Λ) {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {ee mm : ℕ}
    {sb : Fin ee → Λ} {t : Fin mm → Λ} {ph : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red sb t ph) (hpu : ¬ IsUnit (p : Λ))
    {B : Subalgebra Λ K'} {n : ℕ} {Q' : AddSubmonoid (Fin n → ℤ)} {e₁ : Fin n → K'ˣ} {α₁ β₁ : Fin n → ℤ}
    (T' : ToricAdicChart p B Q' e₁ α₁ β₁) (hToricFaceDuality : ToricFaceDuality)
    (hsh : ∀ x : K', IsIntegral B x → ∃ N : ℕ, unitMonomial e₁ (N • α₁) * x ∈ B) :
    ∀ x : K', IsIntegral B x → x ∈ B := by
  intro x hx
  have hQ'T := T'.toric
  have hQB : ∀ a ∈ Q', unitMonomial e₁ a ∈ B := fun a ha => T'.emem a ha
  obtain ⟨N, hN⟩ := hsh x hx
  set E := unitMonomial e₁ (N • α₁) with hEdef
  have EB : E ∈ B := hQB _ (Q'.nsmul_mem T'.αmem N)
  have hE0 : E ≠ 0 := unitMonomial_ne_zero _ _
  by_contra hxB
  have hJ : denominatorIdeal B x ≠ ⊤ := by
    intro h
    have h1 : (1 : B) ∈ denominatorIdeal B x := h ▸ Submodule.mem_top
    have h2 : ((1 : B) : K') * x ∈ B := h1
    rw [OneMemClass.coe_one, one_mul] at h2
    exact hxB h2
  obtain ⟨P, hPmax, hJP⟩ := Ideal.exists_le_maximal _ hJ
  have hPp := hPmax.isPrime
  set R := localizationAt B P with hRdef
  have hBR : B ≤ R := LaurentLocalization.le_localizationAt B P
  suffices hxR : x ∈ R by
    obtain ⟨a, b, hb, hab⟩ := (LaurentLocalization.mem_localizationAt_iff hPp).1 hxR
    apply hb; apply hJP
    show (b : K') * x ∈ B
    rw [hab, mul_div_cancel₀ _ (LaurentLocalization.coe_ne_zero_of_notMem hb)]; exact a.2
  have hRs : R ∈ spec B := ⟨P, hPp, rfl⟩
  have heR : ∀ a ∈ Q', unitMonomial e₁ a ∈ R := fun a ha => hBR (hQB a ha)
  by_cases hαN : unitMonomial e₁ α₁ ∈ nonUnitsIn R
  swap
  · have hu : IsUnitIn R (unitMonomial e₁ α₁) := by
      by_contra hnu; exact hαN ⟨heR α₁ T'.αmem, hnu⟩
    have hEu : E⁻¹ ∈ R := by rw [hEdef, unitMonomial_nsmul, ← inv_pow]; exact R.pow_mem hu.2.2 N
    have hx' : x = E⁻¹ * (E * x) := by rw [← mul_assoc, inv_mul_cancel₀ hE0, one_mul]
    rw [hx']; exact R.mul_mem hEu (hBR hN)
  have hMR := hM p κ red ee mm sb t ph hB K' B Q' e₁ α₁ β₁ hpu T' R hRs hαN
  by_cases hf0 : E * x = 0
  · rw [(mul_eq_zero.mp hf0).resolve_left hE0]; exact R.zero_mem
  obtain ⟨s, h, hexp, hfs⟩ := hMR.1 (E * x) (hBR hN) hf0
  have key : ∀ q ∈ s, unitMonomial e₁ q / E ∈ R := by
    intro q hq
    have hqQ : q ∈ Q' := hexp.1 hq
    set F : Set (Fin n → ℤ) := {a | a ∈ Q' ∧ IsUnitIn R (unitMonomial e₁ a)} with hF
    have hface : ∀ a ∈ Q', ∀ b ∈ Q', a + b ∈ F ↔ a ∈ F ∧ b ∈ F := by
      intro a ha b hb
      constructor
      · rintro ⟨-, hu⟩
        rw [unitMonomial_add] at hu
        have ha0 := unitMonomial_ne_zero e₁ a
        have hb0 := unitMonomial_ne_zero e₁ b
        refine ⟨⟨ha, heR a ha, ha0, ?_⟩, ⟨hb, heR b hb, hb0, ?_⟩⟩
        · have : (unitMonomial e₁ a)⁻¹ = unitMonomial e₁ b * (unitMonomial e₁ a * unitMonomial e₁ b)⁻¹ := by field_simp
          rw [this]; exact R.mul_mem (heR b hb) hu.2.2
        · have : (unitMonomial e₁ b)⁻¹ = unitMonomial e₁ a * (unitMonomial e₁ a * unitMonomial e₁ b)⁻¹ := by field_simp
          rw [this]; exact R.mul_mem (heR a ha) hu.2.2
      · rintro ⟨⟨-, hua⟩, ⟨-, hub⟩⟩
        refine ⟨Q'.add_mem ha hb, ?_⟩
        rw [unitMonomial_add]
        exact ⟨R.mul_mem hua.1 hub.1, mul_ne_zero hua.2.1 hub.2.1, by rw [mul_inv]; exact R.mul_mem hua.2.2 hub.2.2⟩
    have h0F : (0 : Fin n → ℤ) ∈ F := ⟨Q'.zero_mem, by rw [unitMonomial_zero]; exact isUnitIn_one⟩
    obtain ⟨b, hb, f0, hf0F, hbf⟩ := hToricFaceDuality Q' F hQ'T (fun a ha => ha.1) h0F hface (q - N • α₁) (by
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
      have h1 := v_le_v_mul_of_isIntegral R v hvmul hvtop hnn (hBR EB) (hBR hN) (isIntegral_of_le hBR hx)
      rw [hfs, hvexp s h hexp, hEdef,
        v_unitMonomial_eq heR (one_notMem_nonunitMonomialIdeal_localizationAt hPp e₁ Q') lam (fun a ha hu => hlF a ⟨ha, hu⟩) v hvmul hvtop hnn hvexp
          (Q'.nsmul_mem T'.αmem N)] at h1
      have h2 := le_trans h1 (Finset.inf_le hq)
      have h3 : lam (N • α₁) ≤ lam q := by exact_mod_cast h2
      rw [map_sub]; linarith)
    have e2 : q - N • α₁ = b - f0 := by rw [← hbf]; abel
    rw [hEdef, ← unitMonomial_sub, e2, unitMonomial_sub, div_eq_mul_inv]
    exact R.mul_mem (heR b hb) hf0F.2.2.2
  have hx' : x = (∑ q ∈ s, unitMonomial e₁ q * h q) / E := by rw [← hfs, mul_div_cancel_left₀ _ hE0]
  rw [hx', Finset.sum_div]
  refine Subalgebra.sum_mem R (fun q hq => ?_)
  rw [← div_mul_eq_mul_div]
  exact R.mul_mem (key q hq) (hexp.2.2 q hq).1

end MonomialBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
