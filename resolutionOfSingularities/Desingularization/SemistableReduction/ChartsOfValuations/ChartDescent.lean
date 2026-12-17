import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.ChartsOfValuations.LocalUniformizationReductions
import Desingularization.SemistableReduction.ChartsOfValuations.NewtonIteration
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.Charts
open Desingularization.SemistableReduction.LocalMonomialization

namespace DescentOfAdjoinedRoot
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isIntegral_iff_exists_monic_coeff_mem {S : Subalgebra k Ω} {x : Ω} :
    IsIntegral S x ↔ ∃ p : Polynomial Ω, p.Monic ∧ (∀ i, p.coeff i ∈ S) ∧ p.eval x = 0 := by
  constructor
  · rintro ⟨q, hq, hev⟩
    refine ⟨q.map (algebraMap S Ω), hq.map _, fun i => ?_, ?_⟩
    · rw [coeff_map]; exact (q.coeff i).2
    · rw [eval_map]; exact hev
  · rintro ⟨p, hp, hc, hev⟩
    have hl : p ∈ lifts (algebraMap S Ω) := by
      rw [lifts_iff_coeff_lifts]
      intro n; exact ⟨⟨_, hc n⟩, rfl⟩
    obtain ⟨q, hq, -, hqm⟩ := lifts_and_natDegree_eq_and_monic hl hp
    exact ⟨q, hqm, by rw [← eval_map, hq]; exact hev⟩

theorem IsIntegral.of_le_subalgebra {S S' : Subalgebra k Ω} (h : S ≤ S') {x : Ω} (hx : IsIntegral S x) :
    IsIntegral S' x := by
  obtain ⟨p, hp, hc, hev⟩ := isIntegral_iff_exists_monic_coeff_mem.1 hx
  exact isIntegral_iff_exists_monic_coeff_mem.2 ⟨p, hp, fun i => h (hc i), hev⟩

theorem hasMonomialDenominator_sup_adjoin {K : IntermediateField k Ω} (C : MonomialChart w K) {A B : Subalgebra k Ω} {s : Set Ω}
    (hA : ∀ x ∈ A, C.HasMonomialDenominator B x) (hs : ∀ x ∈ s, C.HasMonomialDenominator B x) : ∀ g ∈ A ⊔ Algebra.adjoin k s, C.HasMonomialDenominator B g := by
  obtain ⟨D, -, hD⟩ := MonomialChart.exists_subalgebra_hasMonomialDenominator_iff C B
  have : A ⊔ Algebra.adjoin k s ≤ D :=
    sup_le (fun x hx => (hD x).2 (hA x hx)) (Algebra.adjoin_le fun x hx => (hD x).2 (hs x hx))
  exact fun g hg => (hD g).1 (this hg)

end DescentOfAdjoinedRoot

open Desingularization.SemistableReduction.Charts.DescentOfAdjoinedRoot

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem descendChart_of_descendChartOfMinDegree [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (_hw : ∀ c : k, c ≠ 0 → w (algebraMap k Ω c) = 1)
    (hD : DescendChartOfMinDegree k Ω w) (hN : ChartsIntegrallyClosed k Ω w) : DescendChart k Ω w := by
  intro K K' A G θ₀ θ hKK' hAK hG C' hC' hF hmin
  rcases hmin with hmin | hnorm
  · exact hD K K' A G θ₀ θ hKK' hAK hG hmin C' hC' hF
  set g := minpoly K θ with hg
  set A' : Subalgebra k Ω := A ⊔ Algebra.adjoin k (Set.range fun i => (g.coeff i : Ω)) with hA'
  have hAR : A ≤ C'.R := le_sup_left.trans hC'.1
  have hθR : θ ∈ C'.R := hC'.1 (le_sup_right (a := A) (Algebra.subset_adjoin rfl))
  have hcInt : ∀ i, IsIntegral A (g.coeff i : Ω) := fun i => hG.isIntegral_minpoly_coeff hAK i
  have hcR : ∀ i, (g.coeff i : Ω) ∈ C'.R := fun i =>
    hN K' C' _ (hKK' (g.coeff i).2) (IsIntegral.of_le_subalgebra hAR (hcInt i))
  have hA'R : A' ≤ C'.R := sup_le hAR (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact hcR i))
  have hA'K : A' ≤ K.toSubalgebra :=
    sup_le hAK (Algebra.adjoin_le (by rintro _ ⟨i, rfl⟩; exact (g.coeff i).2))
  have hc : ∀ i, (g.coeff i : Ω) ∈ A' := fun i =>
    (le_sup_right : Algebra.adjoin k _ ≤ A') (Algebra.subset_adjoin ⟨i, rfl⟩)
  obtain ⟨hH, e, heA, he1, hGe⟩ :=
    hG.isHenselianRoot_minpoly hAK le_sup_left (fun f hf => C'.valuation_le_one (hA'R hf)) hc
  have hdeg : (g.map (algebraMap K Ω)).natDegree ≤ (minpoly K θ).natDegree := by
    rw [natDegree_map]
  have hden : C'.HasMonomialDenominatorsOver (A' ⊔ Algebra.adjoin k {θ}) :=
    hC'.mono (sup_le_sup_right le_sup_left _)
      (sup_le hA'R (Algebra.adjoin_le (by rintro _ rfl; exact hθR)))
  have hfull : C'.IsMultipleOfFullMonomial ((g.map (algebraMap K Ω)).eval θ₀) := by
    have he0 : e ≠ 0 := by rintro rfl; simp at he1
    have : (g.map (algebraMap K Ω)).eval θ₀ = e⁻¹ * G.eval θ₀ := by
      rw [hGe, ← mul_assoc, inv_mul_cancel₀ he0, one_mul]
    rw [this]
    exact MonomialChart.IsMultipleOfFullMonomial.mul_left (C'.inv_mem (hA'R heA) he1) hF
  obtain ⟨C, hC⟩ := hD K K' A' _ θ₀ θ hKK' hA'K hH hdeg C' hden hfull
  refine ⟨C, MonomialChart.HasMonomialDenominatorsOver.of_hasMonomialDenominator hC.1 (le_sup_left.trans hC.1.1) ?_, hC.2⟩
  · refine hasMonomialDenominator_sup_adjoin C (fun x hx => MonomialChart.HasMonomialDenominator.of_mem hx) fun x hx => ?_
    obtain ⟨i, rfl⟩ := hx
    obtain ⟨b, hb, hbm, hcb⟩ := hnorm _ (g.coeff i).2 (hcInt i)
    exact ⟨b, hb, ((hC.2.1 b (hAK hb)).2.1).2 hbm, hcb⟩

end Desingularization.SemistableReduction.Charts
