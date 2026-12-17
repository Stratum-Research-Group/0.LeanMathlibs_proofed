import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.StableIdeals.Strata.UniformizerSncProduct
import Desingularization.SemistableReduction.LogChartAlgebra.MonoidOrthantEquiv
import Desingularization.SemistableReduction.SncBlowups.CutOutByBoundary
open scoped BigOperators
namespace Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.FamilyLocalUniformization.BirationalAlgebra Desingularization.CommutativeAlgebraAndCones
universe u

theorem map_const_one_of_leftInverse_nonneg {r s : ℕ} (g : (Fin r → ℤ) →+ (Fin s → ℤ)) (h : (Fin s → ℤ) →+ (Fin r → ℤ))
    (hgh : ∀ c, h (g c) = c) (hhg : ∀ b, g (h b) = b)
    (hg : ∀ a, (∀ i, 0 ≤ a i) → ∀ j, 0 ≤ g a j) (hh : ∀ b, (∀ j, 0 ≤ b j) → ∀ i, 0 ≤ h b i) :
    g (fun _ => 1) = fun _ => 1 := by
  funext j
  have hu0 : 0 ≤ g (fun _ => 1) j := hg _ (fun _ => zero_le_one) j
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    have hpos : ∀ j', 0 ≤ (g (fun _ => 1) - 2 • (Pi.single j 1 : Fin s → ℤ)) j' := by
      intro j'
      by_cases hj : j' = j
      · subst hj
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same]
        simp only [nsmul_eq_mul, Nat.cast_ofNat]
        omega
      · simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, sub_zero]
        exact hg _ (fun _ => zero_le_one) j'
    have h1 := hh _ hpos
    rw [map_sub, map_nsmul, hgh] at h1
    have h2 := hh (Pi.single j 1) (fun j' => by
      by_cases hj : j' = j
      · subst hj; simp
      · simp [Pi.single_eq_of_ne hj])
    have hz : h (Pi.single j 1) = 0 := by
      funext i
      have a1 := h1 i
      have a2 := h2 i
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply] at a1 a2 ⊢
      simp only [nsmul_eq_mul, Nat.cast_ofNat] at a1 a2 ⊢
      omega
    have hs : (Pi.single j 1 : Fin s → ℤ) = 0 := by
      rw [← hhg (Pi.single j 1), hz, map_zero]
    have := congrFun hs j
    simp at this
  · have hw0 := hh _ (fun _ => zero_le_one)
    have hpos : ∀ i, 0 ≤ (((∑ i', (h (fun _ => 1) i').toNat) • (fun _ => (1 : ℤ)) - h (fun _ => 1) : Fin r → ℤ) i) := by
      intro i
      have hle : (h (fun _ => 1) i).toNat ≤ ∑ i', (h (fun _ => 1) i').toNat :=
        Finset.single_le_sum (f := fun i' => (h (fun _ => 1) i').toNat) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have ht := Int.toNat_of_nonneg (hw0 i)
      simp only [Pi.sub_apply, Pi.smul_apply]
      simp only [nsmul_eq_mul, mul_one]
      omega
    have h1 := hg _ hpos j
    rw [map_sub, map_nsmul, hhg] at h1
    simp only [Pi.sub_apply, Pi.smul_apply] at h1
    simp only [nsmul_eq_mul] at h1
    by_contra hc
    push Not at hc
    have h0 : g (fun _ => 1) j = 0 := by omega
    rw [h0, mul_zero] at h1
    simp at h1

theorem laurentMonomial_one {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (fun _ => 1) = ∏ i, (e i : K) := by
  simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial, Units.coe_prod]

theorem uniformizerUnitMulSncProduct_of_isAlgClosed (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] : Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.UniformizerUnitMulSncProductOfIsSemistableAt kk := by
  have hE := Desingularization.SemistableReduction.strong_embedded_local_uniformization kk p 0
  have hV := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.varietyProperties kk p 0 hE
  have hI := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.idealSheaf_properties kk p 0 hE
  have hMonomialDivisorUnitMul := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.monomialDivisorUnitTimesMonomial kk p 0 hE
  have hMonoidMonomialsAreMonomial := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.monoidMonomialsAreMonomial kk p 0 hE
  have hMonomialUnitExponentZero := Desingularization.SemistableReduction.FamilyLocalUniformization.LocalRefinement.LogRegularChartPropositions.monomialUnitExponentZero kk p 0 hE
  intro B R hR hss
  obtain ⟨C', hQ', hu'⟩ := hss
  have hTR : B.F.π R ⊆ R := Desingularization.SemistableReduction.SingularLocusIdeals.ExistsStableIdealSncNearClosure.subset_of_isCoherentIdeal hV hI B.F.var B.F.idl hR
  have he : B.F.π R = Desingularization.LogRegularModels.spanIn R {B.ϖ} := by rw [B.hπ]; rfl
  rw [he] at hTR ⊢
  intro C hsnc
  have hPt : Desingularization.SemistableReduction.BirationalAlgebra.IsPoint R := by
    obtain ⟨A, a, -, b, -⟩ := B.F.inv R hR
    exact ⟨A, a, b⟩
  obtain ⟨g, hg⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnits.exists_addMonoidHom_isUnit_div_laurentMonomial hMonomialDivisorUnitMul hMonoidMonomialsAreMonomial hMonomialUnitExponentZero hPt hTR C C'
  obtain ⟨h, hh⟩ := Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnits.exists_addMonoidHom_isUnit_div_laurentMonomial hMonomialDivisorUnitMul hMonoidMonomialsAreMonomial hMonomialUnitExponentZero hPt hTR C' C
  have hgh : ∀ c, h (g c) = c := fun c =>
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnits.eq_of_isUnit_div_laurentMonomial hMonomialUnitExponentZero hPt C (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnits.isUnit_div_trans (Units.ne_zero _) (hg c) (hh (g c)))).symm
  have hhg : ∀ b, g (h b) = b := fun b =>
    (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnits.eq_of_isUnit_div_laurentMonomial hMonomialUnitExponentZero hPt C' (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnits.isUnit_div_trans (Units.ne_zero _) (hh b) (hg (h b)))).symm
  have hgp : ∀ a, (∀ i, 0 ≤ a i) → ∀ j, 0 ≤ g a j := fun a ha =>
    (hQ' _).1 (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnits.map_mem_monoid_of_isUnit_div hMonomialDivisorUnitMul hMonoidMonomialsAreMonomial hMonomialUnitExponentZero hPt hTR C C' g hg ((hsnc a).2 ha))
  have hhp : ∀ b, (∀ j, 0 ≤ b j) → ∀ i, 0 ≤ h b i := fun b hb =>
    (hsnc _).1 (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnits.map_mem_monoid_of_isUnit_div hMonomialDivisorUnitMul hMonoidMonomialsAreMonomial hMonomialUnitExponentZero hPt hTR C' C h hh ((hQ' b).2 hb))
  have h1 := Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.map_const_one_of_leftInverse_nonneg g h hgh hhg hgp hhp
  have hc := hg (fun _ => 1)
  rw [h1, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_one, Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.laurentMonomial_one] at hc
  have hne : (∏ i, (C'.e i : B.K)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Units.ne_zero _
  have hne2 : (∏ i, (C.e i : B.K)) ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => Units.ne_zero _
  have hEq : B.ϖ * (∏ i, (C.e i : B.K))⁻¹ =
      (B.ϖ * (∏ i, (C'.e i : B.K))⁻¹) * ((∏ i, (C.e i : B.K)) / ∏ i, (C'.e i : B.K))⁻¹ := by
    field_simp
  rw [hEq]
  exact Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnits.isUnit_mul hu' (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.MonomialUnits.isUnit_inv hc)

theorem stratumClosureCut_of_isAlgClosed (p : ℕ) [Fact p.Prime] (kk : Type u) [Field kk] [IsAlgClosed kk] [CharP kk p] :
    Desingularization.SemistableReduction.LevelSubrings.StratumClosureCut kk :=
  Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.stratumClosureCut_of_uniformizerUnitMulSncProduct p kk (Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings.uniformizerUnitMulSncProduct_of_isAlgClosed p kk)

end Desingularization.SemistableReduction.FamilyLocalUniformization.LevelSubrings
