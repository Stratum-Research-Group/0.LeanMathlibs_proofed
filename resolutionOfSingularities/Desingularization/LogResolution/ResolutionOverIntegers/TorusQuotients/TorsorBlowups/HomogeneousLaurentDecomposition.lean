import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.GaussNormCoefficients
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussPoint Polynomial
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']

theorem add_neg_smul_snoc_eq_snoc_init_zero {j : ℕ} (l : Fin (j + 1) → ℤ) (n : ℤ) (h : l (Fin.last j) = n) :
    l + (-n) • (Fin.snoc (0 : Fin j → ℤ) 1 : Fin (j + 1) → ℤ) = Fin.snoc (Fin.init l) 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [h]
  · simp [Fin.init]

theorem exists_laurent_decomposition_of_isHomogeneous (hGrad : GradingProperties k) {j : ℕ} {Gk : TorusGrading k K j} {G' : TorusGrading k K' (j + 1)} {T : K'}
    (hTt : Transcendental K T) (hTa : IntermediateField.adjoin K {T} = ⊤)
    (hup : ∀ l f, f ∈ Gk.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0)) (hTd : T ∈ G'.pc (Fin.snoc 0 1))
    [FaithfulSMul k K'] {C : Subalgebra k K'} (hC : G'.IsHomogeneous C) {b : K'} (hb : b ∈ C) :
    ∃ (S : Finset ℤ) (F : ℤ → K), b = ∑ n ∈ S, algebraMap K K' (F n) * T ^ n ∧
      ∀ n ∈ S, algebraMap K K' (F n) * T ^ n ∈ C := by
  classical
  have hT0 : T ≠ 0 := ne_zero_of_transcendental hTt
  obtain ⟨s, c, hc, rfl⟩ := hGrad.decomp hC hb
  set last : (Fin (j + 1) → ℤ) → ℤ := fun l => l (Fin.last j) with hlast
  set B : ℤ → K' := fun n => ∑ l ∈ s.filter (fun l => last l = n), c l with hB
  have hBK : ∀ n, ∃ f : K, algebraMap K K' f = B n * T ^ (-n) := by
    intro n
    have : B n * T ^ (-n) ∈ (algebraMap K K').range := by
      rw [hB, Finset.sum_mul]
      refine Subring.sum_mem _ (fun l hl => ?_)
      have hl' : l (Fin.last j) = n := (Finset.mem_filter.1 hl).2
      have hmem : c l * T ^ (-n) ∈ G'.pc (Fin.snoc (Fin.init l) 0) := by
        have h1 := G'.mul _ _ _ _ (hc l).1 (ExtendedGrading.zpow_mem_piece hTd (-n))
        rwa [add_neg_smul_snoc_eq_snoc_init_zero l n hl'] at h1
      obtain ⟨f, hf⟩ := gradingWeightZeroMemRange k K K' j Gk G' T hTt hTa hup hTd _ _ hmem
      exact ⟨f, hf⟩
    obtain ⟨f, hf⟩ := this
    exact ⟨f, hf⟩
  choose F hF using hBK
  have hFMulPowEqB : ∀ n, algebraMap K K' (F n) * T ^ n = B n := by
    intro n
    rw [hF n, mul_assoc, ← zpow_add₀ hT0, neg_add_cancel, zpow_zero, mul_one]
  refine ⟨s.image last, F, ?_, fun n _ => ?_⟩
  · simp_rw [hFMulPowEqB]
    rw [hB]
    exact (Finset.sum_fiberwise_of_maps_to (g := last) (fun l hl => Finset.mem_image_of_mem _ hl) c).symm
  · rw [hFMulPowEqB, hB]
    exact Subalgebra.sum_mem _ (fun l _ => (hc l).2)

end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.GaussValuationDescent
