import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.AdjoinMonomials
universe u
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
namespace MonomialBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]
  {A : Subalgebra Λ K} {r : ℕ} {Q Q' : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α q₀ : Fin r → ℤ}
  (hαQ : α ∈ Q) (hq₀ : q₀ ∈ Q) (hQA : ∀ q ∈ Q, unitMonomial e q ∈ A) (hQQ' : Q ≤ Q')
  (hD1 : ∀ a ∈ Q', ∃ b ∈ Q, ∃ s t : ℤ, a = b + s • α + t • q₀) (hD2 : ∃ a ∈ Q', ∃ s : ℤ, -q₀ = a + s • α)

theorem not_mem_of_inv_mem_localizationAt {B : Subalgebra Λ K} {P' : Ideal B} (hP' : P'.IsPrime) (y : B) (hy : (y : K)⁻¹ ∈ localizationAt B P')
    (hy0 : (y : K) ≠ 0) : y ∉ P' := by
  intro hyP
  obtain ⟨a, b, hb, hab⟩ := (mem_localizationAt_iff hP').1 hy
  apply hb
  have hb0 : (b : K) ≠ 0 := coe_ne_zero_of_notMem hb
  have h1 : (y : K)⁻¹ * b = a := by rw [hab, div_mul_cancel₀ _ hb0]
  have h2 : b = y * a := by
    apply Subtype.ext
    rw [Subalgebra.coe_mul, ← h1, ← mul_assoc, mul_inv_cancel₀ hy0, one_mul]
  rw [h2]; exact P'.mul_mem_right a hyP

include hαQ hq₀ hQA hQQ' hD1 hD2 in
theorem isRegularLocalRing_adjoinMonomials_of_isUnitIn (hU : ∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → IsRegularLocalRing R) :
    ∀ R' ∈ spec (adjoinMonomials A Q' e), IsUnitIn R' (unitMonomial e α) → IsRegularLocalRing R' := by
  rintro _ ⟨P', hP', rfl⟩ hu
  have hAA' : A ≤ (adjoinMonomials A Q' e) := le_adjoinMonomials A Q' e
  let ι : A →+* (adjoinMonomials A Q' e) := (Subalgebra.inclusion hAA').toRingHom
  set P := P'.comap ι with hP
  haveI : P'.IsPrime := hP'
  haveI hPp : P.IsPrime := Ideal.comap_isPrime ι P'
  have hαA' : unitMonomial e α ∈ (adjoinMonomials A Q' e) := unitMonomial_mem_adjoinMonomials A e (hQQ' hαQ)
  have hq₀A' : unitMonomial e q₀ ∈ (adjoinMonomials A Q' e) := unitMonomial_mem_adjoinMonomials A e (hQQ' hq₀)
  have hαP' : (⟨unitMonomial e α, hαA'⟩ : (adjoinMonomials A Q' e)) ∉ P' := not_mem_of_inv_mem_localizationAt hP' _ hu.2.2 hu.2.1
  have hq0P' : (⟨unitMonomial e q₀, hq₀A'⟩ : (adjoinMonomials A Q' e)) ∉ P' := by
    intro h
    obtain ⟨a₁, ha₁, j, k, hjk⟩ := exists_mem_unitMonomial_mul_pow_eq_pow (e := e) hD2
    have h2 : (⟨unitMonomial e α, hαA'⟩ : (adjoinMonomials A Q' e)) ^ k ∈ P' := by
      have e1 : (⟨unitMonomial e α, hαA'⟩ : (adjoinMonomials A Q' e)) ^ k =
          ⟨unitMonomial e q₀, hq₀A'⟩ * ⟨unitMonomial e a₁, unitMonomial_mem_adjoinMonomials A e ha₁⟩ * (⟨unitMonomial e α, hαA'⟩ : (adjoinMonomials A Q' e)) ^ j :=
        Subtype.ext (by simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow]; exact hjk.symm)
      rw [e1]; exact P'.mul_mem_right _ (P'.mul_mem_right _ h)
    exact hαP' (hP'.mem_of_pow_mem k h2)
  have hE : unitMonomial e (α + q₀) ∈ A := hQA _ (Q.add_mem hαQ hq₀)
  have hEP : ι ⟨unitMonomial e (α + q₀), hE⟩ ∉ P' := by
    intro h
    have e1 : ι ⟨unitMonomial e (α + q₀), hE⟩ = ⟨unitMonomial e α, hαA'⟩ * ⟨unitMonomial e q₀, hq₀A'⟩ :=
      Subtype.ext (by rw [Subalgebra.coe_mul]; exact unitMonomial_add _ _ _)
    rw [e1] at h
    rcases hP'.mem_or_mem h with h | h
    · exact hαP' h
    · exact hq0P' h
  have hEN : ∀ N : ℕ, unitMonomial e (α + q₀) ^ N ≠ 0 := fun N => pow_ne_zero _ (unitMonomial_ne_zero _ _)
  have heq : localizationAt (adjoinMonomials A Q' e) P' = localizationAt A P := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro x (hx | ⟨c, hc, rfl⟩)
      · obtain ⟨N, hN⟩ := exists_pow_mul_mem_of_mem_adjoinMonomials hαQ hq₀ hQA hD1 x hx
        refine (mem_localizationAt_iff hPp).2 ⟨⟨_, hN⟩, ⟨unitMonomial e (α + q₀), hE⟩ ^ N, fun h => hEP (hP'.mem_of_pow_mem N ?_), ?_⟩
        · rw [← map_pow]; exact h
        · rw [SubmonoidClass.coe_pow]
          exact (mul_div_cancel_left₀ x (hEN N)).symm
      · obtain ⟨N, hN⟩ := exists_pow_mul_mem_of_mem_adjoinMonomials hαQ hq₀ hQA hD1 (c : K) c.2
        refine (mem_localizationAt_iff hPp).2 ⟨⟨unitMonomial e (α + q₀), hE⟩ ^ N, ⟨_, hN⟩, fun h => ?_, ?_⟩
        · have e1 : ι ⟨_, hN⟩ = (ι ⟨unitMonomial e (α + q₀), hE⟩) ^ N * c :=
            Subtype.ext (by simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow]; rfl)
          have h' : ι ⟨_, hN⟩ ∈ P' := h
          rw [e1] at h'
          rcases hP'.mem_or_mem h' with h3 | h3
          · exact hEP (hP'.mem_of_pow_mem N h3)
          · exact hc h3
        · rw [SubmonoidClass.coe_pow]
          exact (div_mul_cancel_left₀ (hEN N) (c : K)).symm
    · apply Algebra.adjoin_le
      rintro x (hx | ⟨b, hb, rfl⟩)
      · exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.le_localizationAt (adjoinMonomials A Q' e) P' (hAA' hx)
      · exact inv_mem_localizationAt (ι b) hb
  rw [heq]
  exact hU _ ⟨P, hPp, rfl⟩ (by rw [← heq]; exact hu)

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem isNormalAffineChart_adjoinMonomials {A : Subalgebra Λ K} {r : ℕ} {Q' : AddSubmonoid (Fin r → ℤ)} (e : Fin r → Kˣ) (hAc : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A)
    (hQ'fg : Q'.FG) (hN : ∀ x : K, IsIntegral (adjoinMonomials A Q' e) x → x ∈ adjoinMonomials A Q' e) : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart (adjoinMonomials A Q' e) := by
  refine ⟨?_, fun x => ?_, hN⟩
  · rw [← adjoinMonomials_self_field_eq]; exact adjoinMonomials_fg (K' := K) A hAc.1 Q' hQ'fg e
  · obtain ⟨a, ha, b, hb, hb0, h⟩ := hAc.2.1 x
    exact ⟨a, le_adjoinMonomials A Q' e ha, b, le_adjoinMonomials A Q' e hb, hb0, h⟩

end
end MonomialBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
