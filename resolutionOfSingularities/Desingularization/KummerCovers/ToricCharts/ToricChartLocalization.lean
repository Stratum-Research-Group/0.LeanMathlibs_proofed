import Desingularization.KummerCovers.ToricCharts.BoxGenerators

open TensorProduct

universe u

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts

set_option synthInstance.maxHeartbeats 80000 in
set_option maxHeartbeats 600000 in
theorem toricChartLocalization : IntegralClosureFiniteAndEtaleOverToric.{u} := by
  intro O _ _ _ _ O' _ _ _ _ ϖ ϖ' m hm _ hϖ' he _ A _ _ r s d a' u x y v hCD
  obtain ⟨hr, hd, ha, ⟨c, hc⟩, hx, hv, hφ, het⟩ := hCD
  have key : ∀ i, ∃ t, m = d * a' i * t := fun i => (ha i).2
  let M := m / d
  let Mi : Fin r → ℕ := fun i => m / (d * a' i)
  have hMi_eq : ∀ i, ∃ t, Mi i = t ∧ M = a' i * t ∧ m = d * a' i * t := by
    intro i
    obtain ⟨t, ht⟩ := key i
    refine ⟨t, ?_, ?_, ht⟩
    · change m / (d * a' i) = t
      rw [ht, Nat.mul_div_cancel_left _ (Nat.mul_pos hd (ha i).1)]
    · change m / d = a' i * t
      rw [ht, mul_assoc, Nat.mul_div_cancel_left _ hd]
  have hM : ∀ i, a' i * Mi i = M := by
    intro i
    obtain ⟨t, h1, h2, -⟩ := hMi_eq i
    rw [h1, h2]
  have hMi : ∀ i, 0 < Mi i := by
    intro i
    obtain ⟨t, h1, -, h3⟩ := hMi_eq i
    rw [h1]
    rcases Nat.eq_zero_or_pos t with h | h
    · rw [h, mul_zero] at h3; omega
    · exact h
  have hdM : d * M = m := by
    obtain ⟨t, -, h2, h3⟩ := hMi_eq ⟨0, hr⟩
    rw [h2, h3, mul_assoc]
  have H : BezoutChartData ϖ ϖ' m a' u x y v Mi M c :=
    ⟨hM, hMi, fun i => (ha i).1, hc, hd, hdM, he, hx, hv, hφ, het⟩
  haveI := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.moduleFinite H
  letI : Algebra (Cs H) (Localization.Away ((1 : A) ⊗ₜ[O] ϖ')) := (β H).toAlgebra
  haveI hST : IsScalarTower (A ⊗[O] O') (Cs H) (Localization.Away ((1 : A) ⊗ₜ[O] ϖ')) :=
    IsScalarTower.of_algebraMap_eq (fun z => (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.locLift_baseMap H z).symm)
  refine ⟨Cs H, inferInstance, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.instAlgebraTensorProductCs H, (β H).toAlgebra, hST, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.moduleFinite H, ?_, ?_⟩
  · exact isIntegralClosure_of_etale (R := A ⊗[O] O') (T := Ts H) (C := Cs H) ((1 : A) ⊗ₜ[O] ϖ')
      (algebraMap O' (Ts H) ϖ') (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.algebraMap_mem_nonZeroDivisors_toricModel (nr Mi a' c) (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.coordinate_oneGen Mi a' c H.hc) s hϖ'.ne_zero)
      (exists_algebraMap_eq_of_isIntegral_toricModel (nr Mi a' c) (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.coordinate_oneGen Mi a' c H.hc) s hϖ'.prime) (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.baseMap_one_tmul H ϖ') (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.admissible H)
  · refine ⟨latticeRank Mi a' c, r, s, nr Mi a' c, q₀ Mi a' c H.hc, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.coordinate_oneGen Mi a' c H.hc, ιT H, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.eq_zero_of_coordinate_eq_zero Mi a' c,
      RingHom.etale_algebraMap.2 inferInstance, ?_⟩
    ext o
    exact (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts.baseMap_one_tmul H o).symm

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ToricCharts
