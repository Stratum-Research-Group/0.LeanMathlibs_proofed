import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.DenominatorIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.AdjoinInverseIntegral
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartMonomialProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartNormality
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialIntegrality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization

universe u

theorem mem_of_isIntegral_of_unitMonomial_mul_mem {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ]
    [CharP κ p] {red : Λ →+* κ} {ee mm : ℕ} {sb : Fin ee → Λ} {tt : Fin mm → Λ} {ph : Λ →+* Λ}
    {K' : Type u} [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
    {B : Subalgebra Λ K'} {n : ℕ} {Q' : AddSubmonoid (Fin n → ℤ)} {e₁ : Fin n → K'ˣ} {α₁ : Fin n → ℤ}
    (T' : SubalgebraToricChart p B Q' e₁ α₁) (hToricFaceDuality : ToricFaceDuality) (hM : ToricChartMonomialProperties Λ) (hB : FrobeniusLiftBase Λ p κ red sb tt ph)
    (hpu : ¬ IsUnit (p : Λ)) (hsh : ∀ x : K', IsIntegral B x → ∃ N : ℕ, unitMonomial e₁ (N • α₁) * x ∈ B) :
    ∀ x : K', IsIntegral B x → x ∈ B := by
  intro x hx
  have hQ'T := T'.toric
  have hα' := T'.αint
  have hQB : ∀ a ∈ Q', unitMonomial e₁ a ∈ B := fun a ha => T'.emem a ha
  obtain ⟨N, hN⟩ := hsh x hx
  set E := unitMonomial e₁ (N • α₁) with hEdef
  have EB : E ∈ B := hQB _ (Q'.nsmul_mem hα'.1 N)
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
    rw [hab, mul_div_cancel₀ _ (coe_ne_zero_of_notMem hb)]; exact a.2
  have hRs : R ∈ spec B := ⟨P, hPp, rfl⟩
  have hMR := hM p κ red ee mm sb tt ph hB K' B Q' e₁ α₁ hpu T' R hRs
  have heR : ∀ a ∈ Q', unitMonomial e₁ a ∈ R := fun a ha => hBR (hQB a ha)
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
          (Q'.nsmul_mem hα'.1 N)] at h1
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

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.MonomialIntegrality

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization

universe u

theorem toricChartIsNormalOfAway_of_monomialProperties (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hM : ToricChartMonomialProperties Λ) : ToricChartIsNormalOfAway Λ := by
  intro p _ κ _ _ red ee mm sb tt ph hB K _ _ _ A r Q e α hpu T hN
  have hToricFaceDuality : ToricFaceDuality := toricFaceDuality
  refine MonomialIntegrality.mem_of_isIntegral_of_unitMonomial_mul_mem T hToricFaceDuality hM hB hpu (fun x hx => ?_)
  have hg : unitMonomial e α ∈ A := T.emem α T.αint.1
  have hle : A ≤ away A (unitMonomial e α) := fun a ha => Algebra.subset_adjoin (Or.inl ha)
  have hx' : x ∈ adjoinInv A (unitMonomial e α) := hN x (isIntegral_of_le hle hx)
  obtain ⟨N, hN'⟩ := exists_pow_mul_mem_of_mem_adjoinInv A hg (unitMonomial_ne_zero _ _) x hx'
  exact ⟨N, by rw [unitMonomial_nsmul]; exact hN'⟩

theorem toricChartIsNormalOfAway_of_flatCriterion_of_formallyEtale (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hL : FlatOfFlatModRegularElement.{u})
    (hE : RegularOfFlatFormallyEtaleOverRegular.{0, u}) : ToricChartIsNormalOfAway Λ :=
  toricChartIsNormalOfAway_of_monomialProperties Λ (toricChartMonomialProperties_of_flatCriterion_of_formallyEtale Λ hL hE)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
