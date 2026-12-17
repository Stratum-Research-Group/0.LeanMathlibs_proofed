import Desingularization.WeakFactorization.MonomialTowers.UnitTimesMonomial
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u

variable (k : Type u) [Field k] [Desingularization.PerfectBaseField k]

private theorem dominated_center_unique {K : Type u} [Field K] [Algebra k K]
    {X W : LogRegularModels.Model k K}
    (hX : LogRegularModels.IsNormalVariety X) (hW : LogRegularModels.IsNormalVariety W)
    {R' R R₁ : Subalgebra k K} (hR' : R' ∈ W) (hR : R ∈ X) (hR₁ : R₁ ∈ X)
    (hd : LogRegularModels.Dominates R' R) (hd₁ : LogRegularModels.Dominates R' R₁) : R₁ = R := by
  obtain ⟨-, hsep⟩ := hX
  by_cases htop : R' = ⊤
  · subst htop
    exact hsep R₁ hR₁ R hR ⊤ (fun _ => Or.inl Algebra.mem_top) hd₁ hd
  · obtain ⟨O, hO, -, hOd⟩ := ValuativeCriterion.exists_dvr_dominating_of_ne_top
      (NormalizedBlowupModelProperties.isPoint_of_mem_variety hW hR') htop
    exact hsep R₁ hR₁ R hR O hO (IdealSheaves.dominates_trans hOd hd₁)
      (IdealSheaves.dominates_trans hOd hd)

private theorem pullback_eq_spanIn_of_dominates {K : Type u} [Field K] [Algebra k K]
    {X W : LogRegularModels.Model k K}
    (hX : LogRegularModels.IsNormalVariety X) (hW : LogRegularModels.IsNormalVariety W)
    {R' R : Subalgebra k K} (hR' : R' ∈ W) (hR : R ∈ X) (hd : LogRegularModels.Dominates R' R)
    (J : LogRegularModels.IdealSheaf k K) :
    LogRegularModels.pullback X J R' = LogRegularModels.spanIn R' (J R) := by
  unfold LogRegularModels.pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R₁, hR₁, hd₁, hf⟩
    rwa [dominated_center_unique k hX hW hR' hR hR₁ hd hd₁] at hf
  · intro hf
    exact ⟨R, hR, hd, hf⟩

private theorem spanIn_mul_eq_of_one_mem {K : Type u} [Field K] [Algebra k K]
    {R : Subalgebra k K} {S B : Set K} (hB : B ⊆ R) (h1 : (1 : K) ∈ B) :
    LogRegularModels.spanIn R {f | ∃ a ∈ LogRegularModels.spanIn R S, ∃ b ∈ B, f = a * b} =
      LogRegularModels.spanIn R S := by
  apply Set.Subset.antisymm
  · apply IdealSheaves.spanIn_subset_spanIn_of_subset
    rintro f ⟨a, ha, b, hb, rfl⟩
    rw [mul_comm]
    exact Submodule.smul_mem _ (⟨b, hB hb⟩ : R) ha
  · intro a ha
    exact IdealSheaves.subset_spanIn _ _ ⟨a, ha, 1, h1, (mul_one a).symm⟩

theorem logMonomial_persists_of_charts (hC : CoordinateChart' k) (hP : PermissibleBlowup k) : LogMonomialPersists k := by
  intro K _ _ X π C II hX hperm _hII hlog hcen R' hR'
  obtain ⟨hWsnc, hone⟩ := hP K X π C hX hperm
  have hXn : LogRegularModels.IsNormalVariety X := hX.1
  have hWn : LogRegularModels.IsNormalVariety (LogRegularModels.normalizedBlowup X C) := hWsnc.1
  have hm := hR'
  unfold LogRegularModels.normalizedBlowup at hm
  obtain ⟨R, hR, j, hj, hj0, A, -, -, hd⟩ := hm
  by_cases h1 : (1 : K) ∈ C R
  · obtain ⟨hRW, huniq⟩ := hone R hR h1
    have hRR : R' = R := huniq R' hR' hd
    rw [hRR]
    have hpb := fun J => pullback_eq_spanIn_of_dominates k hXn hWn hRW hR
      (NormalizedBlowupModelProperties.dominates_refl R) J
    obtain ⟨⟨Cd, hsnc, c', unit, hinj, I0, Sz, hIIeq, hne⟩⟩ := hlog R hR
    obtain ⟨⟨s, -, -, hchart, hXeq⟩, -⟩ := hXn
    have hRX := hR
    rw [hXeq] at hRX
    obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.mp hRX
    obtain ⟨Sπ, -, -, -, hSπ⟩ := hX.2 A (hchart A hA)
      (by rw [hXeq]; exact Set.subset_biUnion_of_mem hA)
    have hπR := hSπ R hRA
    have hCsub : C R ⊆ R := (hperm.1.2 R hR).1
    have hD : LogRegularModels.pullback X (mulIdeal π C) R = π R := by
      rw [hpb (mulIdeal π C)]
      unfold mulIdeal
      rw [IdealSheaves.spanIn_spanIn_of_le le_rfl, hπR]
      exact spanIn_mul_eq_of_one_mem k hCsub h1
    have hrad : LogRegularModels.radical R (π R) =
        LogRegularModels.radical R (LogRegularModels.pullback X (mulIdeal π C) R) := by
      rw [hD]
    refine ⟨⟨logCoordinatesOfRadicalEq Cd hrad, hsnc, c', unit, hinj, I0, Sz, ?_, hne⟩⟩
    rw [hpb II, hIIeq, IdealSheaves.spanIn_spanIn_of_le le_rfl]
    rfl
  · have hpb := fun J => pullback_eq_spanIn_of_dominates k hXn hWn hR' hR hd J
    obtain ⟨⟨Cd, hsnc, c', unit, hinj, I0, Sz, hIIeq, hne⟩, S, T, hCR⟩ := hcen R hR h1
    dsimp only at hCR
    have hCR' : C R = LogRegularModels.spanIn R
        ((fun i => ((Cd.e i : Kˣ) : K)) '' ↑S ∪ Cd.y '' ↑(T.image unit)) := by
      rw [hCR, Finset.coe_image, Set.image_image]
    have hne' : (↑S : Set (Fin Cd.r)).Nonempty ∨ (↑(T.image unit) : Set (Fin Cd.c)).Nonempty := by
      by_contra hcon
      push Not at hcon
      apply hj0
      have hjC : j ∈ C R := hj
      rw [hCR', hcon.1, hcon.2, Set.image_empty, Set.image_empty, Set.union_empty] at hjC
      unfold LogRegularModels.spanIn at hjC
      simpa using hjC
    obtain ⟨Cd', g, i₀, ζ, fe, fy, ue, uy, hsnc', -, hζ, hg, hue, huy, he, hy, -, hfyl, -, -, -, -,
      hfyinj, -⟩ := hC K X π C R R' Cd S (T.image unit) hX hperm hR hsnc hne' hCR' hR' hd
    have hgm : IsUnitTimesMonomial Cd' g := by
      rw [hg]
      exact IsUnitTimesMonomial.mul Cd' (IsUnitTimesMonomial.of_isUnitIn Cd' hζ)
        (IsUnitTimesMonomial.coord Cd' i₀)
    have hite : ∀ (p : Prop) [Decidable p], IsUnitTimesMonomial Cd' (if p then g else 1) := by
      intro p _
      split_ifs
      · exact hgm
      · exact IsUnitTimesMonomial.one Cd'
    have he' : ∀ i, IsUnitTimesMonomial Cd' ((Cd.e i : Kˣ) : K) := by
      intro i
      rw [he i]
      refine IsUnitTimesMonomial.mul Cd'
        (IsUnitTimesMonomial.mul Cd' (hite _) (IsUnitTimesMonomial.of_isUnitIn Cd' (hue i))) ?_
      cases fe i with
      | none => exact IsUnitTimesMonomial.one Cd'
      | some i' => exact IsUnitTimesMonomial.coord Cd' i'
    have hy' : ∀ t, ((fy t).bind Sum.getRight? = none → IsUnitTimesMonomial Cd' (Cd.y t)) ∧
        ∀ t', (fy t).bind Sum.getRight? = some t' →
          ∃ x, IsUnitTimesMonomial Cd' x ∧ Cd.y t = x * Cd'.y t' := by
      intro t
      have hbase : IsUnitTimesMonomial Cd' ((if t ∈ T.image unit then g else 1) * uy t) :=
        IsUnitTimesMonomial.mul Cd' (hite _) (IsUnitTimesMonomial.of_isUnitIn Cd' (huy t))
      rcases hft : fy t with _ | (i' | t'')
      · have hyt : Cd.y t = (if t ∈ T.image unit then g else 1) * uy t * 1 := by
          rw [hy t, hft] <;> rfl
        refine ⟨fun _ => ?_, fun t' h => by simp at h⟩
        rw [hyt, mul_one]
        exact hbase
      · exact absurd hft (hfyl t i')
      · have hyt : Cd.y t = (if t ∈ T.image unit then g else 1) * uy t * Cd'.y t'' := by
          rw [hy t, hft] <;> rfl
        refine ⟨fun h => by simp at h, fun t' h => ?_⟩
        simp only [Option.bind_some, Sum.getRight?_inr, Option.some.injEq] at h
        subst h
        exact ⟨_, hbase, hyt⟩
    have hinj' : ∀ t s t', (fy t).bind Sum.getRight? = some t' →
        (fy s).bind Sum.getRight? = some t' → t = s := by
      intro t s t' ht hs
      have key : ∀ u, (fy u).bind Sum.getRight? = some t' → fy u = some (Sum.inr t') := by
        intro u hu
        rcases hfu : fy u with _ | (i' | t'')
        · rw [hfu] at hu
          simp at hu
        · rw [hfu] at hu
          simp at hu
        · rw [hfu] at hu
          simp only [Option.bind_some, Sum.getRight?_inr, Option.some.injEq] at hu
          rw [hu]
      have h1 := key t ht
      have h2 := key s hs
      exact hfyinj t s (h1.trans h2.symm) (by rw [h1]; simp)
    have heq : LogRegularModels.pullback X II R' = LogRegularModels.spanIn R'
        (monomial Cd '' I0 ∪ ⋃ j, (fun a => monomial Cd a * Cd.y (unit j)) '' Sz j) := by
      rw [hpb II, hIIeq, IdealSheaves.spanIn_spanIn_of_le hd.1]
    exact logMonomialPresentation_of_dominating ⟨Cd, hsnc, c', unit, hinj, I0, Sz, hIIeq, hne⟩ _ _
      Cd' hsnc' he' (fun t => (fy t).bind Sum.getRight?) hy' hinj' heq

end Desingularization.WeakFactorization.MonomialTowers
