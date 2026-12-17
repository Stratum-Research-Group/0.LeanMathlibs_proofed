import Desingularization.WeakFactorization.WallCharts.UniformGeneratorBounds
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.WeakFactorization
universe u

theorem generator_bound (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : OrbitWeightBound k := by
  unfold OrbitWeightBound
  intro K L _ _ _ _ F Y I Wd
  obtain ⟨N, hN⟩ := exists_generator_bound F Wd
  refine ⟨N, fun R0 o => ?_⟩
  have hb : SubalgebraSpectrumProperties k := subalgebraSpectrumProperties k
  have hAR : o.chartAlgebra ≤ o.localAlgebra := Localizations.le_of_mem_spec o.localAlgebra_mem_spec
  have hloc : IsLocalSubalgebra o.localAlgebra :=
    IdealSheaves.isLocalSubalgebra_of_mem_spec hb o.localAlgebra_mem_spec
  obtain ⟨T, hT, hTw⟩ := hN o.chartAlgebra o.chartAlgebra_mem_charts
  have ht := F.transcendental
  have hinv := o.chartAlgebra_invariant
  have hThom : ∀ t ∈ T, IsMuHomogeneous F.embedding F.gradingElement t := by
    intro t htT
    obtain ⟨w, -, hw⟩ := hTw t htT
    unfold IsMuHomogeneous
    exact ⟨w, hw⟩
  have huniq : ∀ (x : o.chartAlgebra) (m n : ℤ), HasMuWeight F.embedding F.gradingElement m (x : L) →
      HasMuWeight F.embedding F.gradingElement n (x : L) → m ≠ n → (x : L) = 0 := by
    intro x m n hm hn hmn
    rw [← weightProjection_of_weight_eq F.embedding ht o.chartAlgebra hinv hm,
      weightProjection_of_weight_ne F.embedding ht o.chartAlgebra hinv hn hmn]
  have hTA : ∀ t ∈ T, t ∈ o.chartAlgebra := fun t htT => hT ▸ Algebra.subset_adjoin htT
  have hgR : ∀ g : K, LogRegularModels.IsUnitIn R0 g → F.embedding g ∈ o.localAlgebra := by
    intro g hg
    have : g ∈ Subalgebra.comap F.embedding o.localAlgebra := by rw [o.comap_localAlgebra]; exact hg.1
    exact this
  have hunit : ∀ (x : L) (w : ℤ), LogRegularModels.IsUnitIn o.localAlgebra x →
      HasMuWeight F.embedding F.gradingElement w x →
      ∃ a ∈ o.chartAlgebra, HasMuWeight F.embedding F.gradingElement w a ∧
        LogRegularModels.IsUnitIn o.localAlgebra a := by
    intro x w hxu hxw
    obtain ⟨g, hg, a, haA, haw, rfl⟩ := o.exists_eq_unit_mul_of_hasWeight hxu.1 hxw
    refine ⟨a, haA, haw, hAR haA, ?_, ?_⟩
    · rintro rfl
      exact hxu.2.1 (mul_zero _)
    · have h1 : a⁻¹ = (F.embedding g * a)⁻¹ * F.embedding g := by
        have hg0 : F.embedding g ≠ 0 := by
          rw [map_ne_zero]
          exact hg.2.1
        field_simp
      rw [h1]
      exact o.localAlgebra.mul_mem hxu.2.2 (hgR g hg)
  constructor
  · intro x w hxu hxw hw0
    by_contra hcon
    obtain ⟨a, haA, haw, hau⟩ := hunit x w hxu hxw
    have hgen : ∀ t ∈ T, ∀ v : ℤ, v ≠ 0 → HasMuWeight F.embedding F.gradingElement v t →
        t ∈ Submodule.span o.localAlgebra (LogRegularModels.nonUnits o.localAlgebra) := by
      intro t htT v hv0 htv
      obtain ⟨v0, hv0N, htv0⟩ := hTw t htT
      by_cases ht0 : t = 0
      · rw [ht0]
        exact Submodule.zero_mem _
      have hvv : v = v0 := by
        by_contra hne
        exact ht0 (huniq ⟨t, hTA t htT⟩ v v0 htv htv0 hne)
      subst hvv
      apply Submodule.subset_span
      refine ⟨hAR (hTA t htT), fun htu => hcon ⟨t, v, htu, htv, hv0, hv0N⟩⟩
    have hmul : ∀ u v : ℤ, u + v ≠ 0 → ¬ u ≠ 0 → ¬ v ≠ 0 → ∀ a b : L, a ∈ o.chartAlgebra →
        b ∈ o.chartAlgebra → HasMuWeight F.embedding F.gradingElement u a →
        HasMuWeight F.embedding F.gradingElement v b →
        a * b ∈ Submodule.span o.localAlgebra (LogRegularModels.nonUnits o.localAlgebra) := by
      intro u v huv hu hv
      simp only [ne_eq, not_not] at hu hv
      subst hu hv
      simp at huv
    have hmem := weightProjection_mem_of_adjoin F.embedding ht o.chartAlgebra hinv T hT hThom
      o.localAlgebra hAR (Submodule.span o.localAlgebra (LogRegularModels.nonUnits o.localAlgebra))
      (fun v => v ≠ 0) (by simp) hgen hmul ⟨a, haA⟩ w hw0
    rw [weightProjection_of_weight_eq F.embedding ht o.chartAlgebra hinv (x := ⟨a, haA⟩) haw] at hmem
    have hnu := mem_nonunits_of_mem_span hb hloc (subset_refl _) (x := a) hmem
    exact hnu.2 hau
  · intro hall
    have hnu : ∀ y : L, y ∈ o.chartAlgebra → ∀ v : ℤ, HasMuWeight F.embedding F.gradingElement v y → v ≠ 0 →
        y ∈ LogRegularModels.nonUnits o.localAlgebra :=
      fun y hy v hv hv0 => ⟨hAR hy, fun hu => hv0 (hall y v hu hv)⟩
    have hgen : ∀ t ∈ T, ∀ v : ℤ, (N : ℤ) < |v| → HasMuWeight F.embedding F.gradingElement v t →
        t ∈ maximalIdealSq o.localAlgebra := by
      intro t htT v hvN htv
      obtain ⟨v0, hv0N, htv0⟩ := hTw t htT
      have hne : v ≠ v0 := by
        rintro rfl
        omega
      have h0 : t = 0 := huniq ⟨t, hTA t htT⟩ v v0 htv htv0 hne
      rw [h0]
      exact Submodule.zero_mem _
    have hmul : ∀ u v : ℤ, (N : ℤ) < |u + v| → ¬ (N : ℤ) < |u| → ¬ (N : ℤ) < |v| → ∀ a b : L,
        a ∈ o.chartAlgebra → b ∈ o.chartAlgebra → HasMuWeight F.embedding F.gradingElement u a →
        HasMuWeight F.embedding F.gradingElement v b → a * b ∈ maximalIdealSq o.localAlgebra := by
      intro u v huv hu hv a b ha hb' hau hbv
      have hu0 : u ≠ 0 := by
        rintro rfl
        simp at huv
        exact hv huv
      have hv0 : v ≠ 0 := by
        rintro rfl
        simp at huv
        exact hu huv
      apply Submodule.subset_span
      exact ⟨a, hnu a ha u hau hu0, b, hnu b hb' v hbv hv0, rfl⟩
    have key : ∀ y : L, y ∈ o.localAlgebra → ∀ v : ℤ, HasMuWeight F.embedding F.gradingElement v y →
        (N : ℤ) < |v| → y ∈ maximalIdealSq o.localAlgebra := by
      intro y hy v hyv hvN
      obtain ⟨g, hg, a, haA, hav, rfl⟩ := o.exists_eq_unit_mul_of_hasWeight hy hyv
      have hmem := weightProjection_mem_of_adjoin F.embedding ht o.chartAlgebra hinv T hT hThom
        o.localAlgebra hAR (maximalIdealSq o.localAlgebra) (fun v => (N : ℤ) < |v|) (by simp)
        hgen hmul ⟨a, haA⟩ v hvN
      rw [weightProjection_of_weight_eq F.embedding ht o.chartAlgebra hinv (x := ⟨a, haA⟩) hav] at hmem
      have hsm := (maximalIdealSq o.localAlgebra).smul_mem ⟨F.embedding g, hgR g hg⟩ hmem
      exact hsm
    have hpt : IsPoint o.localAlgebra := by
      unfold IsPoint
      exact ⟨o.chartAlgebra, (Wd.7.2.1 o.chartAlgebra o.chartAlgebra_mem_charts).1, o.localAlgebra_mem_spec⟩
    refine ⟨fun i v hv => ?_, fun j v hv => ?_⟩
    · by_contra hlt
      rw [not_le] at hlt
      exact log_coordinate_not_mem_maximalIdealSq hpt o.logCoords o.mem_exponentCone_iff_nonneg i
        (key _ (log_coordinate_mem_nonunits o.logCoords o.mem_exponentCone_iff_nonneg i).1 v hv hlt)
    · have hyR : o.logCoords.y j ∈ o.localAlgebra := by
        have hy : o.logCoords.y j ∈ LogRegularModels.nonUnits o.localAlgebra := by
          rw [o.logCoords.11]
          exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
        exact hy.1
      by_contra hlt
      rw [not_le] at hlt
      exact regular_coordinate_not_mem_maximalIdealSq hpt o.logCoords o.mem_exponentCone_iff_nonneg j
        (key _ hyR v hv hlt)

end Desingularization.WeakFactorization.WallCharts
