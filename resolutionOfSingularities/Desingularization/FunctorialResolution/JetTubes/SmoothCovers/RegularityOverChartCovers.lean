import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.ImagesOfNormBoundIdeals
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.IteratedLocalizations
import Desingularization.FunctorialResolution.JetTubes.SmoothCovers.BaseChangeOfCharts
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.FunctionFieldModels.CotangentRankSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.JetTubes.SmoothCovers

open Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution

noncomputable section

variable {k KY : Type u} [Field k] [Field KY] [Algebra k KY] {ι V : Type} {Ach : ι → Subalgebra k KY}
  {co : V → KY} {hco : ∀ i v, co v ∈ Ach i} {vT : V} {B : Type u} [CommRing B] [Algebra k B] {T : B}
  [IsDomain B] [IsIntegrallyClosed B]

theorem map_normBoundIdeal_eq (C : AwayChartCover Ach co hco vT B T) (hT0 : T ≠ 0) (hft : ∀ i, Algebra.FiniteType k (Ach i))
    (I : ∀ i, Ideal (Ach i)) (d k₀ : ℕ) (hTk : ∀ i, (⟨co vT, hco i vT⟩ : Ach i) ^ k₀ ∈ I i)
    (hCoh : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (i i' : ι) (y : Ach i →ₐ[k] HahnRing κ)
      (y' : Ach i' →ₐ[k] HahnRing κ), (∀ v, y ⟨_, hco i v⟩ = y' ⟨_, hco i' v⟩) → 0 < hahnNorm (y ⟨_, hco i vT⟩) →
      hahnNorm (y ⟨_, hco i vT⟩) < 1 → setNorm y (I i : Set (Ach i)) = setNorm y' (I i' : Set (Ach i')))
    (m : Fin C.size) :
    (normBoundIdeal C I d).map (algebraMap B (Localization.Away (C.denominator m))) = (integralClosurePowIdeal I d (C.chartIndex m)).map (C.chartMap m) := by
  exact le_antisymm (map_normBoundIdeal_le C hT0 hft I d k₀ hTk m) (le_map_normBoundIdeal C hT0 hft I d k₀ hTk hCoh m)

theorem regularOver_of_chartCover [PerfectField k] (C : AwayChartCover Ach co hco vT B T) (hT0 : T ≠ 0)
    (hft : ∀ i, Algebra.FiniteType k (Ach i)) (I : ∀ i, Ideal (Ach i)) (d k₀ : ℕ)
    (hTk : ∀ i, (⟨co vT, hco i vT⟩ : Ach i) ^ k₀ ∈ I i)
    (hPow : ∀ i, RegularOverParameter (integralClosurePowIdeal I d i) (⟨co vT, hco i vT⟩ : Ach i))
    (hCoh : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (i i' : ι) (y : Ach i →ₐ[k] HahnRing κ)
      (y' : Ach i' →ₐ[k] HahnRing κ), (∀ v, y ⟨_, hco i v⟩ = y' ⟨_, hco i' v⟩) → 0 < hahnNorm (y ⟨_, hco i vT⟩) →
      hahnNorm (y ⟨_, hco i vT⟩) < 1 → setNorm y (I i : Set (Ach i)) = setNorm y' (I i' : Set (Ach i'))) :
    ∃ J' : Ideal B, T ^ (k₀ * d) ∈ J' ∧ RegularOverParameter J' T ∧
      ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ ξ : B →ₐ[k] HahnRing κ, 0 < hahnNorm (ξ T) →
        hahnNorm (ξ T) < 1 → ∃ (m : Fin C.size) (hm : IsUnit (ξ (C.denominator m))),
          setNorm ξ (J' : Set B) = setNorm ((awayPointExtension ξ hm).comp (C.chartMap m)) (I (C.chartIndex m) : Set (Ach (C.chartIndex m))) ^ d := by
  refine ⟨normBoundIdeal C I d, pow_mem_normBoundIdeal C I d k₀ hTk, ?_, ?_⟩
  · refine regularOver_of_cover _ T C.denominator C.span_eq_top (fun m => ?_)
    rw [map_normBoundIdeal_eq C hT0 hft I d k₀ hTk hCoh m, ← C.chartMap_parameter m]
    let _ : Algebra (Ach (C.chartIndex m)) (Localization.Away (C.denominator m)) := (C.chartMap m).toRingHom.toAlgebra
    have _ : Algebra.Smooth (Ach (C.chartIndex m)) (Localization.Away (C.denominator m)) := C.smooth m
    have _ : IsScalarTower k (Ach (C.chartIndex m)) (Localization.Away (C.denominator m)) :=
      IsScalarTower.of_algebraMap_eq (fun c => ((C.chartMap m).commutes c).symm)
    have _ : Algebra.FiniteType k (Ach (C.chartIndex m)) := hft _
    exact regularOver_of_smooth (k := k) _ _ (hPow (C.chartIndex m))
  · intro κ _ _ hκ ξ h0 h1
    obtain ⟨m, hm⟩ := exists_isUnit_of_cover C.denominator T C.span_eq_top ξ h1
    refine ⟨m, hm, ?_⟩
    conv_lhs => rw [← awayExtension_comp_algebraMap ξ hm]
    rw [← supNorm_map]
    have hmap : (normBoundIdeal C I d).map (IsScalarTower.toAlgHom k B (Localization.Away (C.denominator m))) =
        (normBoundIdeal C I d).map (algebraMap B (Localization.Away (C.denominator m))) := rfl
    rw [hmap, map_normBoundIdeal_eq C hT0 hft I d k₀ hTk hCoh m, supNorm_map, integralClosurePowIdeal,
      supNorm_integralClosure, supNorm_pow]

theorem regularOver_of_chartCover' [PerfectField k] {B' : Type u} [CommRing B'] {instB : Algebra k B'} {T' : B'} (hD : IsDomain B')
    (hIC : IsIntegrallyClosed B') (C : @AwayChartCover k KY _ _ _ ι V Ach co hco vT B' _ instB T') (hT0 : T' ≠ 0)
    (hft : ∀ i, Algebra.FiniteType k (Ach i)) (I : ∀ i, Ideal (Ach i)) (d k₀ : ℕ)
    (hTk : ∀ i, (⟨co vT, hco i vT⟩ : Ach i) ^ k₀ ∈ I i)
    (hPow : ∀ i, RegularOverParameter (integralClosurePowIdeal I d i) (⟨co vT, hco i vT⟩ : Ach i))
    (hCoh : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ (i i' : ι) (y : Ach i →ₐ[k] HahnRing κ)
      (y' : Ach i' →ₐ[k] HahnRing κ), (∀ v, y ⟨_, hco i v⟩ = y' ⟨_, hco i' v⟩) → 0 < hahnNorm (y ⟨_, hco i vT⟩) →
      hahnNorm (y ⟨_, hco i vT⟩) < 1 → setNorm y (I i : Set (Ach i)) = setNorm y' (I i' : Set (Ach i'))) :
    letI := instB
    ∃ J' : Ideal B', T' ^ (k₀ * d) ∈ J' ∧ RegularOverParameter J' T' ∧
      ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ ξ : B' →ₐ[k] HahnRing κ, 0 < hahnNorm (ξ T') →
        hahnNorm (ξ T') < 1 → ∃ (m : Fin C.size) (hm : IsUnit (ξ (C.denominator m))),
          setNorm ξ (J' : Set B') = setNorm ((awayPointExtension ξ hm).comp (C.chartMap m)) (I (C.chartIndex m) : Set (Ach (C.chartIndex m))) ^ d := by
  let _ := instB
  exact regularOver_of_chartCover C hT0 hft I d k₀ hTk hPow hCoh

end

end Desingularization.FunctorialResolution.JetTubes.SmoothCovers
