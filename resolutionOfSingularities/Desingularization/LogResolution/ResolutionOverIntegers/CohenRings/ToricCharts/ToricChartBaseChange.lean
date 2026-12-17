import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.AdjoinToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.DenominatorIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.LaurentIntegrallyClosed
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricFaceDuality
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartMonomialProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
universe u
open scoped TensorProduct BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization

section
variable {Λ : Type u} [CommRing Λ] {K K' : Type u} [Field K] [Algebra Λ K] [Field K'] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {A : Subalgebra Λ K} {r l : ℕ} {Q : AddSubmonoid (Fin r → ℤ)} {e : Fin r → Kˣ}
  {α : Fin r → ℤ} (hQToric : IsToric Q) (hα : IsInterior Q α) (hQA : ∀ q ∈ Q, unitMonomial e q ∈ A) (tt : Fin l → K'ˣ)
  {Q' : AddSubmonoid (Fin (r + l) → ℤ)}

include hQToric hα hQA in
theorem unitMonomial_mem_laurentLocalization (a : Fin r → ℤ) : algebraMap K K' (unitMonomial e a) ∈ laurentLocalization A (unitMonomial e α) tt := by
  obtain ⟨M, hM⟩ := exists_add_nsmul_mem_of_isInterior hQToric hα a
  have e1 : unitMonomial e a = unitMonomial e (a + M • α) * (unitMonomial e α)⁻¹ ^ M := by
    rw [unitMonomial_add, unitMonomial_nsmul, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ (unitMonomial_ne_zero _ _)), mul_one]
  rw [e1, map_mul, map_pow, map_inv₀]
  refine Subalgebra.mul_mem _ ?_ (Subalgebra.pow_mem _ ?_ M)
  · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl (algebraMap_mem_mapToExtensionField (hQA _ hM)))))
  · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr rfl)))

include hQToric hα hQA in
theorem adjoinMonomials_le_laurentLocalization : adjoinMonomials A Q' (appendUnits e tt) ≤ laurentLocalization A (unitMonomial e α) tt := by
  apply Algebra.adjoin_le
  rintro _ (ha | ⟨q, _, rfl⟩)
  · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ha)))
  · rw [← append_castAdd_natAdd q, appendUnits, unitMonomial_append]
    exact Subalgebra.mul_mem _ (unitMonomial_mem_laurentLocalization hQToric hα hQA tt _) (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization.unitMonomial_mem_laurentLocalization tt _ _)

include hQToric hα hQA in
theorem exists_unitMonomial_mul_mem_adjoinMonomials (hAn : ∀ x : K, IsIntegral A x → x ∈ A)
    (hAf : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (hQ'T : IsToric Q')
    (hα' : IsInterior Q' (Fin.append α 0)) (ht : AlgebraicIndependent K (fun i => (tt i : K')))
    (hadj : IntermediateField.adjoin K (Set.range fun i => (tt i : K')) = ⊤) {x : K'}
    (hx : IsIntegral (adjoinMonomials A Q' (appendUnits e tt)) x) :
    ∃ N : ℕ, unitMonomial (appendUnits e tt) (N • Fin.append α 0) * x ∈ adjoinMonomials A Q' (appendUnits e tt) := by
  have h1 := laurentLocalizationIntegrallyClosed Λ K K' tt ht hadj A hAn hAf (unitMonomial e α) (hQA α hα.1) (unitMonomial_ne_zero _ _) x
    (isIntegral_of_le (adjoinMonomials_le_laurentLocalization hQToric hα hQA tt) hx)
  exact exists_shift_mem_adjoinMonomials_of_mem_laurentLocalization tt hQ'T hα' h1

end

theorem mem_of_isIntegral_of_exists_unitMonomial_mul_mem {Λ K' : Type u} [CommRing Λ] [IsLocalRing Λ] [Field K'] [Algebra Λ K'] [FaithfulSMul Λ K']
    (hM : ToricChartMonomialProperties Λ) {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p] {red : Λ →+* κ} {ee mm : ℕ}
    {sb : Fin ee → Λ} {t : Fin mm → Λ} {ph : Λ →+* Λ} (hB : FrobeniusLiftBase Λ p κ red sb t ph) (hpu : ¬ IsUnit (p : Λ))
    {B : Subalgebra Λ K'} {n : ℕ} {Q' : AddSubmonoid (Fin n → ℤ)} {e₁ : Fin n → K'ˣ} {α₁ : Fin n → ℤ}
    (T' : SubalgebraToricChart p B Q' e₁ α₁) (hToricFaceDuality : ToricFaceDuality)
    (hsh : ∀ x : K', IsIntegral B x → ∃ N : ℕ, unitMonomial e₁ (N • α₁) * x ∈ B) :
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
    rw [hab, mul_div_cancel₀ _ (LaurentLocalization.coe_ne_zero_of_notMem hb)]; exact a.2
  have hRs : R ∈ spec B := ⟨P, hPp, rfl⟩
  have hMR := hM p κ red ee mm sb t ph hB K' B Q' e₁ α₁ hpu T' R hRs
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

end ToricBaseChange

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricBaseChange Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization in
theorem toricChartBaseChange (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hL : FlatOfFlatModRegularElement.{u}) (hER : RegularOfFlatFormallyEtaleOverRegular.{0, u})
    (hRP : ∀ (p : ℕ) [Fact p.Prime], FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : ∀ (p : ℕ) [Fact p.Prime], AdicCompletionIsRelativelyPerfect.{u} p)
    (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u}) : ToricChartBaseChange Λ := by
  intro p _ κ _ _ red ee mm sb t ph hB K _ _ _ A r Q e α hpu hAc T l K' _ _ _ _ tt ht hadj Q' hQ'T hQ hα' e₂ he₂ A₂ hA₂
  subst he₂ hA₂
  haveI : FaithfulSMul Λ K' := (faithfulSMul_iff_algebraMap_injective Λ K').mpr (by
    rw [IsScalarTower.algebraMap_eq Λ K K']
    exact (algebraMap K K').injective.comp (FaithfulSMul.algebraMap_injective Λ K))
  have T' := adjoinToricChart T hQ hQ'T hα' tt (toricFPairFlatOverMonoidAlgebra hL) adicCompletionNoetherian (hRP p) (hCR p) hFL ht hB.noeth hAc.1
  have hN : ∀ x : K', IsIntegral (adjoinMonomials A Q' (appendUnits e tt)) x → x ∈ adjoinMonomials A Q' (appendUnits e tt) :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricBaseChange.mem_of_isIntegral_of_exists_unitMonomial_mul_mem (toricChartMonomialProperties_of_flatCriterion_of_formallyEtale Λ hL hER) hB hpu T' toricFaceDuality
      (fun x hx => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricBaseChange.exists_unitMonomial_mul_mem_adjoinMonomials T.toric T.αint T.emem tt hAc.2.2 hAc.2.1 hQ'T hα' ht hadj hx)
  exact ⟨⟨adjoinMonomials_fg A hAc.1 Q' hQ'T.1 (appendUnits e tt), exists_eq_div_adjoinMonomials A e tt hAc.2.1 hQ'T hα' hadj, hN⟩, ⟨T'⟩,
    fun Q'' hle hsat => adjoinMonomials_eq_normalization A Q' Q'' (appendUnits e tt) hN hle hsat⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
