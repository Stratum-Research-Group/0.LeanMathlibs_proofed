import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.WeightBasisTranscendence
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightLattice
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading vk K j)

abbrev adjoinDegreeZero : IntermediateField k K := IntermediateField.adjoin k (G.pc 0 : Set K)

lemma exists_isDeformationMap_scaling_basisWeightElement (hB : PowerSeriesExtensionProperties vk) (a : Fin (weightLatticeRank G)) : ∃ τ : PowerSeriesHom vk K (Fin 1), IsDeformationMap τ ∧ (∀ f : adjoinDegreeZero G, τ ((adjoinDegreeZero G).val f) = C (f : K)) ∧
    ∀ a', τ (basisWeightElement G a') = if a' = a then C (basisWeightElement G a') * (1 + X 0) else C (basisWeightElement G a') := by
  have hV := isPurelyTranscendentalBy_basisWeightElement G
  obtain ⟨τ, h1, h2, h3⟩ := hB.ext (adjoinDegreeZero G).val (basisWeightElement G) ((constantAlgHom k K (Fin 1)).comp (adjoinDegreeZero G).val)
    (fun a' => if a' = a then C (basisWeightElement G a') * (1 + X 0) else C (basisWeightElement G a')) hV.1 hV.2
    (fun f => by simp [constAlgHom_apply]) (fun a' => by split_ifs <;> simp)
  refine ⟨τ, h1, ?_, h3⟩
  intro f
  rw [h2]
  rfl

noncomputable def basisTorus (hB : PowerSeriesExtensionProperties vk) (a : Fin (weightLatticeRank G)) : PowerSeriesHom vk K (Fin 1) := (exists_isDeformationMap_scaling_basisWeightElement G hB a).choose

lemma isDeformationMap_basisTorus (hB : PowerSeriesExtensionProperties vk) (a : Fin (weightLatticeRank G)) : IsDeformationMap (basisTorus G hB a) :=
  (exists_isDeformationMap_scaling_basisWeightElement G hB a).choose_spec.1

lemma basisTorus_apply_of_mem_adjoinDegreeZero (hB : PowerSeriesExtensionProperties vk) (a : Fin (weightLatticeRank G)) : ∀ f ∈ adjoinDegreeZero G, basisTorus G hB a f = C f := by
  intro f hf
  exact (exists_isDeformationMap_scaling_basisWeightElement G hB a).choose_spec.2.1 ⟨f, hf⟩

lemma basisTorus_basisWeightElement (hB : PowerSeriesExtensionProperties vk) (a a' : Fin (weightLatticeRank G)) :
    basisTorus G hB a (basisWeightElement G a') = if a' = a then C (basisWeightElement G a') * (1 + X 0) else C (basisWeightElement G a') :=
  (exists_isDeformationMap_scaling_basisWeightElement G hB a).choose_spec.2.2 a'

noncomputable def basisTorusPresentation (hB : PowerSeriesExtensionProperties vk) (a : Fin (weightLatticeRank G)) (hL : MapsFieldOfDefinitionToPowerSeries vk (basisTorus G hB a)) : LocalPresentation vk K where
  N := 1
  τ := basisTorus G hB a
  id0 := isDeformationMap_basisTorus G hB a
  T := 1
  ε := fun _ => true
  expansion_radius := by rw [map_one, map_one]
  lev := hL

lemma mem_adjoinDegreeZero_of_mem_component_zero {f : K} (hf : f ∈ G.pc 0) : f ∈ adjoinDegreeZero G :=
  IntermediateField.subset_adjoin _ _ hf

lemma exists_exponent_basisTorus_apply_eq_C_mul_zpow (hB : PowerSeriesExtensionProperties vk) (a : Fin (weightLatticeRank G)) {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) (hf0 : f ≠ 0) :
    ∃ n : Fin (weightLatticeRank G) → ℤ, weightOfExponent G n = l ∧
      basisTorus G hB a f = C f * ((oneAddXUnit 0 ^ n a : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K) := by
  obtain ⟨n, hn, hg⟩ := exists_mul_monomial_inv_mem_component_zero G hf hf0
  refine ⟨n, hn, ?_⟩
  set τ := basisTorus G hB a
  let φ : Kˣ →* (MvPowerSeries (Fin 1) K)ˣ := Units.map (τ : K →* MvPowerSeries (Fin 1) K)
  let ψ : Kˣ →* (MvPowerSeries (Fin 1) K)ˣ :=
    Units.map ((C : K →+* MvPowerSeries (Fin 1) K) : K →* MvPowerSeries (Fin 1) K)
  have hφ : ∀ b, φ (Units.mk0 (basisWeightElement G b) (basisWeightElement_ne_zero G b)) =
      ψ (Units.mk0 (basisWeightElement G b) (basisWeightElement_ne_zero G b)) * oneAddXUnit 0 ^ (if b = a then (1 : ℤ) else 0) := by
    intro b
    ext1
    simp only [φ, ψ, Units.coe_map, MonoidHom.coe_coe, Units.val_mk0, Units.val_mul]
    rw [basisTorus_basisWeightElement]
    split_ifs <;> simp [oneAddXUnit]
  let u : Kˣ := ∏ b, Units.mk0 (basisWeightElement G b) (basisWeightElement_ne_zero G b) ^ n b
  have hu : (u : K) = monomial G n := by
    simp [u, monomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  have hφu : φ u = ψ u * oneAddXUnit 0 ^ n a := by
    simp only [u, map_prod, map_zpow, hφ, mul_zpow, Finset.prod_mul_distrib]
    congr 1
    simp_rw [← zpow_mul]
    rw [Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have hτu : τ (monomial G n) =
      C (monomial G n) * ((oneAddXUnit 0 ^ n a : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K) := by
    have := congrArg Units.val hφu
    simpa [φ, ψ, hu] using this
  have hfd : f = f * (monomial G n)⁻¹ * monomial G n := by
    field_simp [monomial_ne_zero G n]
  rw [hfd, map_mul, basisTorus_apply_of_mem_adjoinDegreeZero G hB a _ (mem_adjoinDegreeZero_of_mem_component_zero G hg), hτu, ← mul_assoc, ← map_mul]
end

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.WeightLattice
