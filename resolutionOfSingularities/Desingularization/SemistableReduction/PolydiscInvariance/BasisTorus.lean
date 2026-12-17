import Desingularization.SemistableReduction.PolydiscInvariance.HomogeneousTranscendenceBasis
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.WeightLattice
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : Desingularization.LogRegularModels.TorusGrading k K j)

abbrev adjoinDegreeZero : IntermediateField k K := IntermediateField.adjoin k (G.pc 0 : Set K)

lemma exists_deformation_scaling_basisHomogeneousElement (hB : DeformationExtensionProperties k) (a : Fin (weightLatticeRank G)) : ∃ τ : SeriesAlgHom k K (Fin 1), IsDeformation τ ∧ (∀ f : adjoinDegreeZero G, τ ((adjoinDegreeZero G).val f) = C (f : K)) ∧
    ∀ a', τ (basisHomogeneousElement G a') = if a' = a then C (basisHomogeneousElement G a') * (1 + X 0) else C (basisHomogeneousElement G a') := by
  have hV := isPureTranscendentalExtension_basisHomogeneousElement G
  obtain ⟨τ, h1, h2, h3⟩ := hB.ext (adjoinDegreeZero G).val (basisHomogeneousElement G) ((constAlgHom k K (Fin 1)).comp (adjoinDegreeZero G).val)
    (fun a' => if a' = a then C (basisHomogeneousElement G a') * (1 + X 0) else C (basisHomogeneousElement G a')) hV.1 hV.2
    (fun f => by simp [constAlgHom_apply]) (fun a' => by split_ifs <;> simp)
  exact ⟨τ, h1, fun f => by rw [h2]; rfl, h3⟩

noncomputable def basisTorus (hB : DeformationExtensionProperties k) (a : Fin (weightLatticeRank G)) : SeriesAlgHom k K (Fin 1) := (exists_deformation_scaling_basisHomogeneousElement G hB a).choose

lemma isMove_basisDeformation (hB : DeformationExtensionProperties k) (a : Fin (weightLatticeRank G)) : IsDeformation (basisTorus G hB a) := (exists_deformation_scaling_basisHomogeneousElement G hB a).choose_spec.1

lemma basisDeformation_apply_of_mem_degreeZeroField (hB : DeformationExtensionProperties k) (a : Fin (weightLatticeRank G)) : ∀ f ∈ adjoinDegreeZero G, basisTorus G hB a f = C f :=
  fun f hf => (exists_deformation_scaling_basisHomogeneousElement G hB a).choose_spec.2.1 ⟨f, hf⟩

lemma basisDeformation_basisHomogeneousElement (hB : DeformationExtensionProperties k) (a a' : Fin (weightLatticeRank G)) :
    basisTorus G hB a (basisHomogeneousElement G a') = if a' = a then C (basisHomogeneousElement G a') * (1 + X 0) else C (basisHomogeneousElement G a') :=
  (exists_deformation_scaling_basisHomogeneousElement G hB a).choose_spec.2.2 a'

noncomputable def basisTorusPresentation (hB : DeformationExtensionProperties k) (a : Fin (weightLatticeRank G)) : LocalPresentation k K where
  N := 1
  τ := basisTorus G hB a
  id0 := isMove_basisDeformation G hB a
  T := 1
  ε := fun _ => true
  expand_radius := by rw [map_one, map_one]

lemma mem_degreeZeroField_of_mem_component_zero {f : K} (hf : f ∈ G.pc 0) : f ∈ adjoinDegreeZero G := IntermediateField.subset_adjoin _ _ hf

lemma basisDeformation_eq_C_mul_oneAddXUnit_zpow (hB : DeformationExtensionProperties k) (a : Fin (weightLatticeRank G)) {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) (hf0 : f ≠ 0) :
    ∃ n : Fin (weightLatticeRank G) → ℤ, weightOfExponent G n = l ∧
      basisTorus G hB a f = C f * ((oneAddXUnit 0 ^ n a : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K) := by
  obtain ⟨n, hn, hg⟩ := exists_mul_inv_basisMonomial_mem_component_zero G hf hf0
  refine ⟨n, hn, ?_⟩
  set τ := basisTorus G hB a
  let φ : Kˣ →* (MvPowerSeries (Fin 1) K)ˣ := Units.map (τ : K →* MvPowerSeries (Fin 1) K)
  let ψ : Kˣ →* (MvPowerSeries (Fin 1) K)ˣ := Units.map ((C : K →+* MvPowerSeries (Fin 1) K) : K →* MvPowerSeries (Fin 1) K)
  have hφ : ∀ b, φ (Units.mk0 (basisHomogeneousElement G b) (basisHomogeneousElement_ne_zero G b)) =
      ψ (Units.mk0 (basisHomogeneousElement G b) (basisHomogeneousElement_ne_zero G b)) * oneAddXUnit 0 ^ (if b = a then (1 : ℤ) else 0) := by
    intro b
    ext1
    simp only [φ, ψ, Units.coe_map, MonoidHom.coe_coe, Units.val_mk0, Units.val_mul]
    rw [basisDeformation_basisHomogeneousElement]
    split_ifs <;> simp [oneAddXUnit]
  let u : Kˣ := ∏ b, Units.mk0 (basisHomogeneousElement G b) (basisHomogeneousElement_ne_zero G b) ^ n b
  have hu : (u : K) = basisMonomial G n := by simp [u, basisMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  have hφu : φ u = ψ u * oneAddXUnit 0 ^ n a := by
    simp only [u, map_prod, map_zpow, hφ, mul_zpow, Finset.prod_mul_distrib]
    congr 1
    simp_rw [← zpow_mul]
    rw [Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have hτu : τ (basisMonomial G n) = C (basisMonomial G n) * ((oneAddXUnit 0 ^ n a : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K) := by
    have := congrArg Units.val hφu
    simpa [φ, ψ, hu] using this
  have hfd : f = f * (basisMonomial G n)⁻¹ * basisMonomial G n := by field_simp [basisMonomial_ne_zero G n]
  rw [hfd, map_mul, basisDeformation_apply_of_mem_degreeZeroField G hB a _ (mem_degreeZeroField_of_mem_component_zero G hg), hτu, ← mul_assoc, ← map_mul]
end

end Desingularization.SemistableReduction.CubeTranslations.WeightLattice
