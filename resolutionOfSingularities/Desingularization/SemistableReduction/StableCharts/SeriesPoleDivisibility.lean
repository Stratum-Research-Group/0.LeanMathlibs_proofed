import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.SeriesPoleMonomialCoordinateUpdate
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.Charts.ChartPolynomialRoot

namespace CoordinateIdealExtension
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω}

theorem mul_mem_localHenselization [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k]
    (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) (C : MonomialChart (normValuation Ω) L) {N : ℕ} {a : Fin N → Ω}
    (hGa : IsGaussTuple (normValuation Ω) L.val a 1) {y r : Ω} (hy : y ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)))
    (hr : r ∈ C.R) : y * r ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)) := by
  obtain ⟨C', hC', -⟩ := existsProductChart hw L C N a hGa
  obtain ⟨⟨S, hS', hCS, -, -⟩, -⟩ := chartHenselizationClosed_of_chartsIntegrallyClosed hw (Charts.TrivialOnBase.chartsIntegrallyClosed_of_isTrivialOnBase hw) (adjoinTuple L a) C'
  have hSe : (S : Set Ω) = localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)) := by
    rw [hS', hC']; exact StableToricRefinement.localHenselization_centerSubalgebra _ _
  have hRC : C.R ≤ C'.R := by rw [hC']; exact MonomialElements.localRing_le_productChartRing C a
  rw [← hSe] at hy ⊢
  exact S.mul_mem hy (hCS (hRC hr))

noncomputable def monomial (C : MonomialChart (normValuation Ω) L) (β : Fin C.r → ℕ) : Ω := ∏ l, C.x l ^ β l

theorem monomial_mem (C : MonomialChart (normValuation Ω) L) (β : Fin C.r → ℕ) : monomial C β ∈ C.R :=
  Subalgebra.prod_mem _ fun l _ => Subalgebra.pow_mem _ (C.x_mem l).1 _

theorem monomial_ne_zero (C : MonomialChart (normValuation Ω) L) (β : Fin C.r → ℕ) : monomial C β ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun l _ => pow_ne_zero _ (MonomialElements.monomialCoordinates_ne_zero C l)

theorem algHom_monomial_ne_zero (C : MonomialChart (normValuation Ω) L) (β : Fin C.r → ℕ) (Q : C.R →ₐ[k] Ω)
    (hQ : ∀ l, Q (coordsInChart C (Sum.inl l)) ≠ 0) : Q ⟨monomial C β, monomial_mem C β⟩ ≠ 0 := by
  have e : (⟨monomial C β, monomial_mem C β⟩ : C.R) = ∏ l, coordsInChart C (Sum.inl l) ^ β l := by
    apply Subtype.ext
    simp only [monomial, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow]
    rfl
  rw [e, map_prod]
  exact Finset.prod_ne_zero_iff.2 fun l _ => by rw [map_pow]; exact pow_ne_zero _ (hQ l)

theorem monomial_add (C : MonomialChart (normValuation Ω) L) (β γ : Fin C.r → ℕ) : monomial C (β + γ) = monomial C β * monomial C γ := by
  simp only [monomial, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

theorem monomial_single (C : MonomialChart (normValuation Ω) L) (i : Fin C.r) : monomial C (Pi.single i 1) = C.x i := by
  classical
  unfold monomial
  rw [Fintype.prod_eq_single i (fun l hl => by rw [Pi.single_eq_of_ne hl, pow_zero])]
  simp

theorem monomial_zero (C : MonomialChart (normValuation Ω) L) : monomial C 0 = 1 := by simp [monomial]

end CoordinateIdealExtension

open Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension in
theorem seriesPoleDivisibility (k Ω : Type u) [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] :
    SeriesPoleDivisibility k Ω := by
  intro _ _ _ hB L C N a j hGa z hz hz1 d s μ hd hμ hμR hsum htail hsμ
  classical
  have hw := normValuation_algebraMap_eq_one_of_largeField hB
  obtain ⟨u, hu, hu1, α, hμe⟩ := hμ
  have hu0 : u ≠ 0 := by rintro rfl; simp at hu1
  have huinv : u⁻¹ ∈ C.R := C.inv_mem hu hu1
  have hmon : (∏ l, C.x l ^ α l) ∈ C.R := by
    have : (∏ l, C.x l ^ α l) = μ * u⁻¹ := by rw [hμe]; field_simp
    rw [this]; exact mul_mem hμR huinv
  have hα : ∀ l, 0 ≤ α l := ((Charts.TrivialOnBase.chartMonomialProperties_of_isTrivialOnBase hw) L C).1 α hmon
  set β0 : Fin C.r → ℕ := fun l => (α l).toNat with hβ0
  have hμ0 : μ = u * Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension.monomial C β0 := by
    rw [hμe, Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension.monomial]
    congr 1
    refine Finset.prod_congr rfl fun l _ => ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (hα l)]
  have hsub : ∀ β : Fin C.r → ℕ, β ≤ β0 → s / Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension.monomial C β ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)) := by
    intro β hβ
    have hd' : β0 = β + (β0 - β) := by
      funext l; simp only [Pi.add_apply, Pi.sub_apply]; exact (Nat.add_sub_cancel' (hβ l)).symm
    have e : s / Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension.monomial C β = s / μ * (u * Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension.monomial C (β0 - β)) := by
      rw [hμ0, hd', monomial_add, ← hd']
      have h1 := monomial_ne_zero C β
      have h2 := monomial_ne_zero C (β0 - β)
      field_simp
    rw [e]
    exact mul_mem_localHenselization hw C hGa hsμ (mul_mem hu (monomial_mem C _))
  have claim : ∀ n : ℕ, ∀ β : Fin C.r → ℕ, ∑ l, β l = n → β ≤ β0 → ∀ e, z ^ e * d e / Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension.monomial C β ∈ C.R := by
    intro n
    induction n with
    | zero =>
      intro β hs _ e
      have hβ : β = 0 := by
        funext l
        exact (Finset.sum_eq_zero_iff.1 hs) l (Finset.mem_univ l)
      rw [hβ, Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension.monomial_zero, div_one]
      exact mul_mem (pow_mem hz e) (hd e)
    | succ n ih =>
      intro β hs hβ e
      obtain ⟨i, hi⟩ : ∃ i, β i ≠ 0 := by
        by_contra hno
        push_neg at hno
        have : ∑ l, β l = 0 := Finset.sum_eq_zero fun l _ => hno l
        omega
      set β' := Function.update β i (β i - 1) with hβ'def
      have hsplit : β = β' + Pi.single i 1 := by
        funext l
        by_cases hl : l = i
        · subst hl; simp [β']; omega
        · simp [β', Function.update_of_ne hl, Pi.single_eq_of_ne hl]
      have hs' : ∑ l, β' l = n := by
        have := hs
        rw [hsplit] at this
        simp only [Pi.add_apply] at this
        rw [Finset.sum_add_distrib] at this
        simp at this
        omega
      have hβ'le : β' ≤ β0 := fun l => le_trans (by rw [hsplit]; simp) (hβ l)
      have hg := ih β' hs' hβ'le
      have hν : Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension.monomial C β = Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension.monomial C β' * C.x i := by rw [hsplit, monomial_add, monomial_single]
      have hF : s / (Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension.monomial C β' * C.x i) ∈ localHenselization (normValuation Ω) (C.R ⊔ Algebra.adjoin k (Set.range a)) := by
        rw [← hν]; exact hsub β hβ
      rw [hν]
      exact scaledCoeff_div_monomialCoordinate_mem hB C j hGa hz hz1 hd hsum htail i (monomial_mem C β') (fun Q hQ => algHom_monomial_ne_zero C β' Q hQ) hF hg e
  intro e
  have h := claim _ β0 rfl le_rfl e
  have e2 : z ^ e * d e / μ = z ^ e * d e / Desingularization.SemistableReduction.FormalFlows.CoordinateIdealExtension.monomial C β0 * u⁻¹ := by
    rw [hμ0]; field_simp
  rw [e2]
  exact mul_mem h huinv

end Desingularization.SemistableReduction.FormalFlows
