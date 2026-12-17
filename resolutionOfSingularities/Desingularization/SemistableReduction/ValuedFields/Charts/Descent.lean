import Desingularization.SemistableReduction.ValuedFields.SemistableModel.InfinitePerfectField
import Desingularization.SemistableReduction.ValuedFields.Charts.ChartDescent
import Desingularization.SemistableReduction.ValuedFields.Charts.NewtonApproximation
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.ValuationCharts
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

namespace SeparableDescent
variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem isIntegral_iff {S : Subalgebra (valuationRing k w) Ω} {x : Ω} :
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

theorem IsIntegral.mono {S S' : Subalgebra (valuationRing k w) Ω} (h : S ≤ S') {x : Ω} (hx : IsIntegral S x) :
    IsIntegral S' x := by
  obtain ⟨p, hp, hc, hev⟩ := isIntegral_iff.1 hx
  exact isIntegral_iff.2 ⟨p, hp, fun i => h (hc i), hev⟩

theorem denominator_mem_sup {K : IntermediateField k Ω} (C : MonomialChart w K) {A B : Subalgebra (valuationRing k w) Ω} {s : Set Ω}
    (hA : ∀ x ∈ A, C.HasDenominatorsIn B x) (hs : ∀ x ∈ s, C.HasDenominatorsIn B x) : ∀ g ∈ A ⊔ Algebra.adjoin (valuationRing k w) s, C.HasDenominatorsIn B g := by
  obtain ⟨D, -, hD⟩ := MonomialChart.exists_denominatorAlgebra C B
  have : A ⊔ Algebra.adjoin (valuationRing k w) s ≤ D :=
    sup_le (fun x hx => (hD x).2 (hA x hx)) (Algebra.adjoin_le fun x hx => (hD x).2 (hs x hx))
  exact fun g hg => (hD g).1 (this hg)

end SeparableDescent

open Desingularization.SemistableReduction.RegularModels.ValuationCharts.SeparableDescent

variable {k Ω : Type u} [Field k] [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

theorem exists_descent (hD : DescentToMinimalChart k Ω w) (hN : IsNormalChart k Ω w) : ChartDescent k Ω w := by
  classical
  intro K K' A G θ₀ θ hKK' hAK hEss hG C' hC' hF hmin
  rcases hmin with hmin | hnorm
  · exact hD K K' A G θ₀ θ hKK' hAK hEss hG hmin C' hC' hF
  set g := minpoly K θ with hg
  set T : Finset Ω := (Finset.range (g.natDegree + 1)).image fun i => (g.coeff i : Ω) with hT
  set A' : Subalgebra (valuationRing k w) Ω := A ⊔ Algebra.adjoin (valuationRing k w) (T : Set Ω) with hA'
  have hTg : ∀ x ∈ (T : Set Ω), ∃ i, x = (g.coeff i : Ω) := fun x hx => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx); exact ⟨i, rfl⟩
  have hAR : A ≤ C'.R := le_sup_left.trans hC'.1
  have hθR : θ ∈ C'.R := hC'.1 (le_sup_right (a := A) (Algebra.subset_adjoin rfl))
  have hcInt : ∀ i, IsIntegral A (g.coeff i : Ω) := fun i => hG.minpoly_coeff_isIntegral hAK i
  have hcR : ∀ i, (g.coeff i : Ω) ∈ C'.R := fun i =>
    hN K' C' _ (hKK' (g.coeff i).2) (IsIntegral.mono hAR (hcInt i))
  have hA'R : A' ≤ C'.R := sup_le hAR (Algebra.adjoin_le fun x hx => by
    obtain ⟨i, rfl⟩ := hTg x hx; exact hcR i)
  have hA'K' : A' ≤ K.toSubalgebra.restrictScalars (valuationRing k w) :=
    sup_le (fun x hx => hAK x hx) (Algebra.adjoin_le fun x hx => by
      obtain ⟨i, rfl⟩ := hTg x hx; exact (g.coeff i).2)
  have hA'K : ∀ f ∈ A', f ∈ K := fun f hf => hA'K' hf
  have hc : ∀ i, (g.coeff i : Ω) ∈ A' := fun i => by
    by_cases hi : i ≤ g.natDegree
    · exact (le_sup_right : Algebra.adjoin (valuationRing k w) _ ≤ A') (Algebra.subset_adjoin
        (Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), rfl⟩)))
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi)]; exact zero_mem _
  have hEss' : IsEssentiallyFiniteType w A' := by
    obtain ⟨B₀, hB₀, hB₀A, hAB₀⟩ := hEss
    refine ⟨B₀ ⊔ Algebra.adjoin (valuationRing k w) (T : Set Ω), hB₀.sup (Subalgebra.fg_adjoin_finset T),
      sup_le_sup_right hB₀A _, sup_le (hAB₀.trans (center_mono le_sup_left)) (le_sup_right.trans (le_center _))⟩
  obtain ⟨hH, e, heA, he1, hGe⟩ :=
    hG.minpoly_eq hAK le_sup_left (fun f hf => C'.le_one (hA'R hf)) hc
  have hdeg : (g.map (algebraMap K Ω)).natDegree ≤ (minpoly K θ).natDegree := by
    rw [natDegree_map]
  have hden : C'.HasDenominatorsOver (A' ⊔ Algebra.adjoin (valuationRing k w) {θ}) :=
    hC'.mono (sup_le_sup_right le_sup_left _)
      (sup_le hA'R (Algebra.adjoin_le (by rintro _ rfl; exact hθR)))
  have hfull : C'.IsContainedInFull ((g.map (algebraMap K Ω)).eval θ₀) := by
    have he0 : e ≠ 0 := by rintro rfl; simp at he1
    have : (g.map (algebraMap K Ω)).eval θ₀ = e⁻¹ * G.eval θ₀ := by
      rw [hGe, ← mul_assoc, inv_mul_cancel₀ he0, one_mul]
    rw [this]
    exact MonomialChart.IsContainedInFull.mul_left (C'.inv_mem (hA'R heA) he1) hF
  obtain ⟨C, hC⟩ := hD K K' A' _ θ₀ θ hKK' hA'K hEss' hH hdeg C' hden hfull
  refine ⟨C, MonomialChart.HasDenominatorsOver.of_hasDenominatorIn hC.1 (le_sup_left.trans hC.1.1) ?_, hC.2⟩
  · refine denominator_mem_sup C (fun x hx => MonomialChart.HasDenominatorsIn.of_mem hx) fun x hx => ?_
    obtain ⟨i, rfl⟩ := hTg x hx
    obtain ⟨b, hb, hbm, hcb⟩ := hnorm _ (g.coeff i).2 (hcInt i)
    exact ⟨b, hb, ((hC.2.1 b (hAK _ hb)).2.1).2 hbm, hcb⟩

end Desingularization.SemistableReduction.RegularModels.ValuationCharts
