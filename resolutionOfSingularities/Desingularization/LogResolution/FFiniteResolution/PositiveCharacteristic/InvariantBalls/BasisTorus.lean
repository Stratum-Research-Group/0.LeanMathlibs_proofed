import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.InvariantBalls.BasisCharacterIndependence
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.FFiniteRings.PDegree.BallAppending
universe u
variable {k : Type u} [Field k]

section
variable {K : Type u} [Field K] [Algebra k K] {j : ℕ} (G : TorusGrading k K j)

abbrev degreeZeroAdjoin : IntermediateField k K := IntermediateField.adjoin k (G.pc 0 : Set K)

lemma exists_powerSeriesHom_translating_basisCharacter (hB : PowerSeriesHomExtensionLaws k) (a : Fin (weightRank G)) : ∃ τ : PowerSeriesHom k K (Fin 1), IsConstantCoeffSection τ ∧ (∀ f : degreeZeroAdjoin G, τ ((degreeZeroAdjoin G).val f) = C (f : K)) ∧
    ∀ a', τ (basisCharacter G a') = if a' = a then C (basisCharacter G a') * (1 + X 0) else C (basisCharacter G a') := by
  have hV := isPureTranscendentalBy_basisCharacter G
  obtain ⟨τ, h1, h2, h3⟩ := hB.ext (degreeZeroAdjoin G).val (basisCharacter G) ((constantAlgHom k K (Fin 1)).comp ((degreeZeroAdjoin G).val.restrictScalars (⊥ : Subfield k)))
    (fun a' => if a' = a then C (basisCharacter G a') * (1 + X 0) else C (basisCharacter G a')) hV.1 hV.2
    (fun f => by simp [constantAlgHom_apply]) (fun a' => by split_ifs <;> simp)
  exact ⟨τ, h1, fun f => by rw [h2]; rfl, h3⟩

noncomputable def basisTorus (hB : PowerSeriesHomExtensionLaws k) (a : Fin (weightRank G)) : PowerSeriesHom k K (Fin 1) := (exists_powerSeriesHom_translating_basisCharacter G hB a).choose

lemma isConstantCoeffSection_basisTorus (hB : PowerSeriesHomExtensionLaws k) (a : Fin (weightRank G)) : IsConstantCoeffSection (basisTorus G hB a) := (exists_powerSeriesHom_translating_basisCharacter G hB a).choose_spec.1

lemma basisTorus_apply_of_mem_degreeZeroAdjoin (hB : PowerSeriesHomExtensionLaws k) (a : Fin (weightRank G)) : ∀ f ∈ degreeZeroAdjoin G, basisTorus G hB a f = C f :=
  fun f hf => (exists_powerSeriesHom_translating_basisCharacter G hB a).choose_spec.2.1 ⟨f, hf⟩

lemma basisTorus_basisCharacter (hB : PowerSeriesHomExtensionLaws k) (a a' : Fin (weightRank G)) :
    basisTorus G hB a (basisCharacter G a') = if a' = a then C (basisCharacter G a') * (1 + X 0) else C (basisCharacter G a') :=
  (exists_powerSeriesHom_translating_basisCharacter G hB a).choose_spec.2.2 a'

noncomputable def basisTorusPres (hB : PowerSeriesHomExtensionLaws k) (a : Fin (weightRank G)) : LocalPresentation k K where
  N := 1
  τ := basisTorus G hB a
  id0 := isConstantCoeffSection_basisTorus G hB a
  T := 1
  ε := fun _ => true
  apply_radius := by rw [map_one, map_one]

lemma mem_degreeZeroAdjoin_of_mem_component_zero {f : K} (hf : f ∈ G.pc 0) : f ∈ degreeZeroAdjoin G := IntermediateField.subset_adjoin _ _ hf

lemma basisTorus_apply_of_mem_component (hB : PowerSeriesHomExtensionLaws k) (a : Fin (weightRank G)) {l : Fin j → ℤ} {f : K} (hf : f ∈ G.pc l) (hf0 : f ≠ 0) :
    ∃ n : Fin (weightRank G) → ℤ, weightOfExponents G n = l ∧
      basisTorus G hB a f = C f * ((oneAddX 0 ^ n a : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K) := by
  obtain ⟨n, hn, hg⟩ := exists_mul_characterMonomial_inv_mem_component_zero G hf hf0
  refine ⟨n, hn, ?_⟩
  set τ := basisTorus G hB a
  let φ : Kˣ →* (MvPowerSeries (Fin 1) K)ˣ := Units.map (τ : K →* MvPowerSeries (Fin 1) K)
  let ψ : Kˣ →* (MvPowerSeries (Fin 1) K)ˣ := Units.map ((C : K →+* MvPowerSeries (Fin 1) K) : K →* MvPowerSeries (Fin 1) K)
  have hφ : ∀ b, φ (Units.mk0 (basisCharacter G b) (basisCharacter_ne_zero G b)) =
      ψ (Units.mk0 (basisCharacter G b) (basisCharacter_ne_zero G b)) * oneAddX 0 ^ (if b = a then (1 : ℤ) else 0) := by
    intro b
    ext1
    simp only [φ, ψ, Units.coe_map, MonoidHom.coe_coe, Units.val_mk0, Units.val_mul]
    rw [basisTorus_basisCharacter]
    split_ifs <;> simp [oneAddX]
  let u : Kˣ := ∏ b, Units.mk0 (basisCharacter G b) (basisCharacter_ne_zero G b) ^ n b
  have hu : (u : K) = characterMonomial G n := by simp [u, characterMonomial, Units.coe_prod, Units.val_zpow_eq_zpow_val]
  have hφu : φ u = ψ u * oneAddX 0 ^ n a := by
    simp only [u, map_prod, map_zpow, hφ, mul_zpow, Finset.prod_mul_distrib]
    congr 1
    simp_rw [← zpow_mul]
    rw [Finset.prod_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp
  have hτu : τ (characterMonomial G n) = C (characterMonomial G n) * ((oneAddX 0 ^ n a : (MvPowerSeries (Fin 1) K)ˣ) : MvPowerSeries (Fin 1) K) := by
    have := congrArg Units.val hφu
    simpa [φ, ψ, hu] using this
  have hfd : f = f * (characterMonomial G n)⁻¹ * characterMonomial G n := by field_simp [characterMonomial_ne_zero G n]
  rw [hfd, map_mul, basisTorus_apply_of_mem_degreeZeroAdjoin G hB a _ (mem_degreeZeroAdjoin_of_mem_component_zero G hg), hτu, ← mul_assoc, ← map_mul]
end

end Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts.TorusCharacters
