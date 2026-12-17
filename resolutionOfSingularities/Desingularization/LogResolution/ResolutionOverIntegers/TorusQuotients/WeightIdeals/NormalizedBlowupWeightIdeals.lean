import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.WeightIdeals.RegularLocalRingLogRegular
open scoped BigOperators Pointwise
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogRegularityOfRegularLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K' K'' : Type u} [CommRing k] [Field K'] [Algebra k K'] [Field K''] [Algebra k K''] [Algebra K' K'']
  [IsScalarTower k K' K''] [FaithfulSMul k K'']

theorem weightIdeal_subset {T : K''} {R : Subalgebra k K''} (l : ℤ) : weightIdeal (K' := K') T l R ⊆ R :=
  WeightIdealProduct.spanIn_subset_of_le le_rfl (fun _ hf => hf.1)

theorem weightIdealProduct_subset {T : K''} {R : Subalgebra k K''} : ∀ L : List ℕ, WeightIdealProduct.weightIdealProduct (K' := K') T L R ⊆ R
  | [] => WeightIdealProduct.spanIn_subset_of_le le_rfl (Set.singleton_subset_iff.2 R.one_mem)
  | l :: L => by
      intro x hx
      rw [WeightIdealProduct.weightIdealProduct_cons] at hx
      refine WeightIdealProduct.spanIn_subset_of_le le_rfl ?_ hx
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact R.mul_mem (weightIdeal_subset (K' := K') _ ha) (weightIdealProduct_subset L hb)

theorem pow_mem_weightIdeal {T : K''} {R : Subalgebra k K''} (hT : T ∈ R) (l : ℕ) :
    T ^ l ∈ weightIdeal (K' := K') T (l : ℤ) R :=
  Submodule.subset_span ⟨pow_mem hT l, 1, by rw [map_one, one_mul, zpow_natCast]⟩

theorem isUnitIn_prod_pow {R : Subalgebra k K''} {T : K''} (hT : IsUnitIn R T) :
    ∀ L : List ℕ, IsUnitIn R ((L.map (fun l => T ^ l)).prod)
  | [] => by simp only [List.map_nil, List.prod_nil]; exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isUnitIn_one R
  | l :: L => by
      rw [List.map_cons, List.prod_cons]
      refine Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.IsUnitIn.mul ?_ (isUnitIn_prod_pow hT L)
      exact ⟨pow_mem hT.1 l, pow_ne_zero _ hT.2.1, by rw [← inv_pow]; exact pow_mem hT.2.2 l⟩

theorem one_mem_weightIdealProduct {T : K''} {R : Subalgebra k K''} (hT : IsUnitIn R T) :
    ∀ L : List ℕ, (1 : K'') ∈ WeightIdealProduct.weightIdealProduct (K' := K') T L R
  | [] => Submodule.subset_span rfl
  | l :: L => by
      have hp := WeightIdealProduct.prod_mem_weightIdealProduct (K' := K') (T := T) (R := R) (fun l => T ^ l) (l :: L)
        (fun l' _ => pow_mem_weightIdeal (K' := K') hT.1 l')
      have hu := isUnitIn_prod_pow hT (l :: L)
      rw [WeightIdealProduct.weightIdealProduct_cons] at hp ⊢
      have := Submodule.smul_mem (Submodule.span R _) (⟨_, hu.2.2⟩ : R) hp
      rwa [Subalgebra.smul_def, smul_eq_mul, inv_mul_cancel₀ hu.2.1] at this

theorem eq_of_mem_normalizedBlowup_of_isUnitIn (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {E R R'' : Subalgebra k K''} (hch : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart E) (hR : R ∈ spec E)
    {T : K''} {r : ℕ} (hR'' : R'' ∈ normalizedBlowup {R} (weightIdealRangeProduct (K' := K') T r)) (hT : IsUnitIn R T) : R'' = R := by
  obtain ⟨R₀, hR₀, j, hjI, hj0, N, hN, hRN, hdom⟩ := hR''
  rw [show R₀ = R from hR₀] at hjI hN hdom
  have hRR : R ≤ R'' := hdom.1
  have hWeightProdSubsetRing : weightIdealRangeProduct (K' := K') T r R ⊆ R := weightIdealProduct_subset (K' := K') (List.range r)
  have hjR : j ∈ R := hWeightProdSubsetRing hjI
  have h1 : (1 : K'') ∈ weightIdealRangeProduct (K' := K') T r R := one_mem_weightIdealProduct (K' := K') hT (List.range r)
  have hNR : N ≤ R'' := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hRN
  have hXN : Algebra.adjoin k ((R : Set K'') ∪ (fun x => x / j) '' weightIdealRangeProduct (K' := K') T r R) ≤ N :=
    hN ▸ Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormalizedBlowupModels.NormalizedBlowupEqNormalizationBlowup.le_normalization _
  have hjinv : j⁻¹ ∈ R'' := by
    have := hNR (hXN (Algebra.subset_adjoin (Or.inr ⟨1, h1, rfl⟩)))
    simpa only [one_div] using this
  have hjU : IsUnitIn R j := WeightIdealProduct.isUnitIn_of_dominates hdom hjR ⟨hRR hjR, hj0, hjinv⟩
  have hptR := hB.pt ⟨E, hch, hR⟩
  have hXR : Algebra.adjoin k ((R : Set K'') ∪ (fun x => x / j) '' weightIdealRangeProduct (K' := K') T r R) ≤ R := by
    apply Algebra.adjoin_le
    rintro _ (hx | ⟨x, hx, rfl⟩)
    · exact hx
    · show x / j ∈ R
      rw [div_eq_mul_inv]; exact R.mul_mem (hWeightProdSubsetRing hx) hjU.2.2
  have hNle : N ≤ R := hN ▸ WeightIdealProduct.normalization_le hXR hptR.2.1
  have hR''R : R'' ∈ spec R := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_of_le_of_le hRN hNle hRR
  obtain ⟨-, -, hloc⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hR''R
  apply le_antisymm
  · intro x hx
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hloc x hx
    rw [div_eq_mul_inv]
    exact R.mul_mem ha (WeightIdealProduct.isUnitIn_of_dominates hdom hb hbU).2.2
  · exact hRR

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.WeightedBlowupChart.LogRegularityOfRegularLocalRing
