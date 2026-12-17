import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.AdjoinMonomialsRegular
universe u
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
namespace InteriorMonomialDenominator
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {A : Subalgebra Λ K} {r : ℕ}
  {Q Q' : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ} {α j : Fin r → ℤ}
  (hαQ : α ∈ Q) (hj : j ∈ Q) (hQA : ∀ q ∈ Q, unitMonomial e q ∈ A) (hQQ' : Q ≤ Q')
  (hjc : ∀ q' ∈ Q', ∃ c : ℕ, q' + c • j ∈ Q)

include hQA hjc in
theorem unitMonomial_mem_adjoinInv : ∀ a ∈ Q', unitMonomial e a ∈ adjoinInv A (unitMonomial e j) := by
  intro a ha
  obtain ⟨c, hc⟩ := hjc a ha
  have e1 : unitMonomial e a = unitMonomial e (a + c • j) * ((unitMonomial e j)⁻¹) ^ c := by
    rw [unitMonomial_add, unitMonomial_nsmul, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (unitMonomial_ne_zero _ _)), mul_one]
  rw [e1]
  have h1 : unitMonomial e (a + c • j) ∈ adjoinInv A (unitMonomial e j) := Algebra.subset_adjoin (Or.inl (hQA _ hc))
  have h2 : (unitMonomial e j)⁻¹ ∈ adjoinInv A (unitMonomial e j) := Algebra.subset_adjoin (Or.inr (Set.mem_singleton _))
  exact (adjoinInv A _).mul_mem h1 ((adjoinInv A _).pow_mem h2 c)

include hQA hjc in
theorem adjoinMonomials_le_adjoinInv : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e ≤ adjoinInv A (unitMonomial e j) := by
  apply Algebra.adjoin_le
  rintro x (hx | ⟨q, hq, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl hx)
  · exact unitMonomial_mem_adjoinInv hQA hjc q hq

include hαQ hj hQA hQQ' hjc in
theorem exists_unitMonomial_mul_mem_adjoinMonomials_of_isIntegral (hAn : ∀ x : K, IsIntegral A x → x ∈ A)
    (hcos : ∀ R ∈ spec A, IsUnitIn R (unitMonomial e α) → ∃ γ ∈ Q, γ - j ∈ Q' ∧ IsUnitIn R (unitMonomial e γ))
    {x : K} (hx : IsIntegral (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e) x) : ∃ N : ℕ, unitMonomial e (N • α) * x ∈ Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e := by
  have hgA : unitMonomial e j ∈ A := hQA j hj
  have h1 := mem_adjoinInv_of_isIntegral A hAn hgA (unitMonomial_ne_zero _ _) x (isIntegral_of_le (adjoinMonomials_le_adjoinInv hQA hjc) hx)
  obtain ⟨N₀, hN₀⟩ := exists_pow_mul_mem_of_mem_adjoinInv A hgA (unitMonomial_ne_zero _ _) x h1
  have hAA' : A ≤ Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e := le_adjoinMonomials A Q' e
  by_contra hne
  push_neg at hne
  have heα : unitMonomial e α ∈ Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.unitMonomial_mem_adjoinMonomials A e (hQQ' hαQ)
  let I : Ideal (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e) :=
    { carrier := {b | (b : K) * x ∈ Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e}
      add_mem' := fun {a b} ha hb => by
        show ((a : K) + b) * x ∈ Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e
        rw [add_mul]; exact add_mem ha hb
      zero_mem' := by
        show ((0 : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e) : K) * x ∈ Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e
        simp
      smul_mem' := fun c b hb => by
        show ((c : K) * b) * x ∈ Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e
        rw [mul_assoc]; exact mul_mem c.2 hb }
  have hdisj : Disjoint (I : Set (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e)) (Submonoid.powers (⟨_, heα⟩ : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e)) := by
    rw [Set.disjoint_left]
    rintro b hbI ⟨N, rfl⟩
    apply hne N
    have hb : (((⟨_, heα⟩ : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e) ^ N : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e) : K) * x ∈ Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e := hbI
    have he : unitMonomial e (N • α) = (((⟨_, heα⟩ : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e) ^ N : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e) : K) := by
      rw [SubmonoidClass.coe_pow, unitMonomial_nsmul]
    rw [he]; exact hb
  obtain ⟨P', hP', hIP', hdisjP'⟩ := Ideal.exists_le_prime_disjoint (I := I) _ hdisj
  have hαP' : (⟨_, heα⟩ : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e) ∉ P' :=
    fun hin => Set.disjoint_left.mp hdisjP' hin (Submonoid.mem_powers _)
  set P := P'.comap (Subalgebra.inclusion hAA') with hPdef
  have hPPrime : P.IsPrime := Ideal.comap_isPrime _ _
  have heA : unitMonomial e α ∈ A := hQA α hαQ
  have hαP : (⟨_, heA⟩ : A) ∉ P := hαP'
  have hαU : IsUnitIn (localizationAt A P) (unitMonomial e α) :=
    ⟨Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.le_localizationAt A P heA, unitMonomial_ne_zero _ _, inv_mem_localizationAt (⟨_, heA⟩ : A) hαP⟩
  obtain ⟨γ, hγ, hγj, hγU⟩ := hcos _ ⟨P, hPPrime, rfl⟩ hαU
  have hγP : (⟨_, hQA γ hγ⟩ : A) ∉ P := by
    intro hcP
    obtain ⟨a, b, hb, e3⟩ := (mem_localizationAt_iff hPPrime).1 hγU.2.2
    apply hb
    have hb0 : (b : K) ≠ 0 := fun h0 => hb (by rw [show b = 0 from Subtype.ext h0]; exact P.zero_mem)
    have e4 : (unitMonomial e γ)⁻¹ * b = a := by rw [e3, div_mul_cancel₀ _ hb0]
    have e5 : (b : K) = unitMonomial e γ * a := by rw [← e4, mul_inv_cancel_left₀ (unitMonomial_ne_zero _ _)]
    have hbeq : b = ⟨_, hQA γ hγ⟩ * a := Subtype.ext e5
    rw [hbeq]; exact Ideal.mul_mem_right _ _ hcP
  have hgA' : unitMonomial e j ∈ Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e := hAA' hgA
  have hgP : (⟨unitMonomial e j, hgA'⟩ : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e) ∉ P' := by
    intro h
    apply hγP
    show (⟨unitMonomial e γ, hAA' (hQA γ hγ)⟩ : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e) ∈ P'
    have e2 : (⟨unitMonomial e γ, hAA' (hQA γ hγ)⟩ : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e) =
        ⟨unitMonomial e (γ - j), Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.unitMonomial_mem_adjoinMonomials A e hγj⟩ * ⟨unitMonomial e j, hgA'⟩ := by
      apply Subtype.ext
      show unitMonomial e γ = unitMonomial e (γ - j) * unitMonomial e j
      rw [← unitMonomial_add, sub_add_cancel]
    rw [e2]; exact Ideal.mul_mem_left _ _ h
  have hgI : (⟨unitMonomial e j, hgA'⟩ : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e) ^ N₀ ∈ I := by
    show (((⟨unitMonomial e j, hgA'⟩ : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e) ^ N₀ : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e) : K) * x ∈ Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.MonomialBaseChange.adjoinMonomials A Q' e
    rw [SubmonoidClass.coe_pow]
    exact hAA' hN₀
  exact hgP (hP'.mem_of_pow_mem N₀ (hIP' hgI))

end
end InteriorMonomialDenominator
end Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts
