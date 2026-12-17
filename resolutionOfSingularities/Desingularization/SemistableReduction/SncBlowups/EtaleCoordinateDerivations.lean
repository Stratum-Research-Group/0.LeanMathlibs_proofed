import Desingularization.SemistableReduction.SncBlowups.FreeChartCoordinates
open scoped BigOperators
namespace Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals
universe u

open MvPowerSeries
section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem map_one_eq_zero_of_leibniz {M : Type u} [CommRing M] [Algebra k M] (σ : K →ₐ[k] M) (δ : K →ₗ[k] M)
    (hδ : ∀ f g, δ (f * g) = σ f * δ g + σ g * δ f) : δ 1 = 0 := by
  have h11 := hδ 1 1
  simp only [mul_one, map_one, one_mul] at h11
  have h2 : δ 1 + δ 1 - δ 1 = δ 1 := by abel
  rw [← h11, sub_self] at h2
  exact h2.symm

theorem exists_derivations_isEtaleCoordinates (hGC : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.ExistsLogChartNearPoint k) (hLogChartTaylorExistsUnique : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartTaylorExistsUnique k) {R : Subalgebra k K} {πR : Set K}
    (C : Desingularization.LogRegularModels.LogCoordinates R πR) (hR : IsPoint R) (hC : IsSncLogCoord C) :
    ∃ D : Fin (C.r + C.c + C.d) → Derivation k K K, IsEtaleCoordinates R (coordinates C) D := by
  classical
  have hB := subalgebraSpectrumProperties k
  obtain ⟨A, hA, hRA⟩ := hR
  let π' : Desingularization.LogRegularModels.IdealSheaf k K := fun R' => Desingularization.LogRegularModels.spanIn R' {1}
  obtain ⟨s, hsA, hsU, a₀, hLC⟩ := hGC K π' A R hA hRA
    ⟨{1}, Set.finite_singleton 1, Set.singleton_subset_iff.2 A.one_mem, fun _ _ => rfl⟩ (forgetBoundary C hC)
  have hs0 : s ≠ 0 := hsU.2.1
  have hRA' : R ∈ Desingularization.LogRegularModels.spec (away A s) := by
    rw [(hB.away_chart hA hsA hs0).2]; exact ⟨hRA, hsU⟩
  obtain ⟨-, hA'R, hfracR⟩ := hB.spec_iff.1 hRA'
  obtain ⟨hτex, -⟩ := hLogChartTaylorExistsUnique K π' (away A s) _ _ _ _ _ _ _ _ hLC
  obtain ⟨τ₀, hT₀, hcoef⟩ := hτex 1
  let τ : K →ₐ[k] MvPowerSeries (Fin 0 ⊕ Fin (C.r + C.c) ⊕ Fin C.d) K := τ₀
  have hT : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsTaylorMap (k := k) (forgetBoundary C hC).e (forgetBoundary C hC).y (forgetBoundary C hC).W 1 τ := hT₀
  have h0 : ∀ f, constantCoeff (τ f) = f := hT.1
  have hcA : ∀ f ∈ away A s, ∀ d, coeff d (τ f) ∈ away A s :=
    fun f hf d => hcoef (Subalgebra.one_mem _) f hf d
  let D : Fin (C.r + C.c + C.d) → Derivation k K K := fun m => derivationOfTaylor τ h0 (freeChartIndex C m)
  have hDt : ∀ l m, D l (coordinates C m) = if l = m then 1 else 0 := by
    intro l m
    show coeff (Finsupp.single (freeChartIndex C l) 1) (τ (coordinates C m)) = _
    rw [taylor_tOf_eq C hC τ hT m, map_add, coeff_C, coeff_X, if_neg (Finsupp.single_ne_zero.2 one_ne_zero)]
    simp only [zero_add, Finsupp.single_left_inj (one_ne_zero' ℕ), (idx_injective C).eq_iff]
  refine ⟨D, tOf_mem C hC, ?_, hDt, ?_⟩
  · intro m g hg
    obtain ⟨a, ha, b, hb, hbU, rfl⟩ := hfracR g hg
    have hb0 : b ≠ 0 := hbU.2.1
    have hDa : D m a ∈ R := hA'R (hcA a ha _)
    have hDb : D m b ∈ R := hA'R (hcA b hb _)
    have e1 := (D m).leibniz (a / b) b
    rw [div_mul_cancel₀ a hb0, smul_eq_mul, smul_eq_mul] at e1
    have hq : D m (a / b) = (D m a - a / b * D m b) * b⁻¹ := by
      rw [e1]; field_simp; ring
    rw [hq]
    exact R.mul_mem (R.sub_mem hDa (R.mul_mem hg hDb)) hbU.2.2
  · intro M _ _ σ δ hδ f
    let δ' : K → M := fun g => δ g - ∑ m, σ (D m g) * δ (coordinates C m)
    suffices hz : ∀ g, δ' g = 0 by exact sub_eq_zero.1 (hz f)
    have hadd : ∀ f g, δ' (f + g) = δ' f + δ' g := by
      intro f g
      simp only [δ', map_add, add_mul, Finset.sum_add_distrib]; abel
    have hmul : ∀ f g, δ' (f * g) = σ f * δ' g + σ g * δ' f := by
      intro f g
      have e1 : ∑ m, σ (D m (f * g)) * δ (coordinates C m) =
          σ f * ∑ m, σ (D m g) * δ (coordinates C m) + σ g * ∑ m, σ (D m f) * δ (coordinates C m) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]; ring
      simp only [δ']
      rw [hδ, e1]; ring
    have hd1 := map_one_eq_zero_of_leibniz σ δ hδ
    have hdt : ∀ m, δ' (coordinates C m) = 0 := by
      intro m
      simp only [δ', hDt]
      simp [Finset.sum_ite_eq']
    have hdk : ∀ c : k, δ' (algebraMap k K c) = 0 := by
      intro c
      simp only [δ', Derivation.map_algebraMap, map_zero, zero_mul, Finset.sum_const_zero, sub_zero]
      rw [Algebra.algebraMap_eq_smul_one, map_smul, hd1, smul_zero]
    let S : Subalgebra k K :=
      { carrier := {g | δ' g = 0}
        mul_mem' := fun {f g} hf hg => by
          show δ' (f * g) = 0
          rw [hmul, show δ' f = 0 from hf, show δ' g = 0 from hg]; ring
        add_mem' := fun {f g} hf hg => by
          show δ' (f + g) = 0
          rw [hadd, show δ' f = 0 from hf, show δ' g = 0 from hg, add_zero]
        algebraMap_mem' := hdk
        one_mem' := by simpa using hdk 1
        zero_mem' := by simpa using hdk 0 }
    obtain ⟨hle, hE⟩ := hLC.2.2.2.2.1
    refine derivation_eq_zero_of_etaleOver _ (away A s) hle hE hLC.1.2.1 σ δ' hadd hmul ?_
    intro p hp
    have hy' : ∀ j : Fin (C.r + C.c), δ' (Fin.append (fun i => (C.e i : K)) C.y j) = 0 := fun j => by
      have h := hdt (Fin.castAdd C.d j)
      rwa [coordinates, Fin.append_left] at h
    have hW' : ∀ l : Fin C.d, δ' (C.W l) = 0 := fun l => by
      have h := hdt (Fin.natAdd (C.r + C.c) l)
      rwa [coordinates, Fin.append_right] at h
    have hPS : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra (k := k) (forgetBoundary C hC).e (forgetBoundary C hC).Q (forgetBoundary C hC).y (forgetBoundary C hC).W ≤ S := by
      refine Algebra.adjoin_le ?_
      rintro g ((⟨a, -, rfl⟩ | ⟨j, rfl⟩) | ⟨l, rfl⟩)
      · show δ' _ = 0
        haveI : IsEmpty (Fin (forgetBoundary C hC).r) := by rw [free_r]; infer_instance
        have hm : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (forgetBoundary C hC).e a = 1 := by simp [Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial]
        rw [hm]; simpa using hdk 1
      · show δ' _ = 0
        exact hy' j
      · show δ' _ = 0
        exact hW' l
    exact hPS hp

end
end Desingularization.SemistableReduction.SingularLocusIdeals.SncLogCoordProperties
