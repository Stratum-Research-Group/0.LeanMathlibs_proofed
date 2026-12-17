import Desingularization.FunctorialResolution.JetTubes.SmoothRestriction.ChartSubalgebraInclusions
import Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras.IntegralClosureOfSpans
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes.SmoothRestriction

open Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallPresentations Desingularization.FunctorialResolution.FormalTubes

noncomputable section

section

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

private theorem normalization_eq_integralClosure (A : Subalgebra k L) :
    Desingularization.LogRegularModels.normalization A = (integralClosure A L).restrictScalars k :=
  Algebra.adjoin_eq ((integralClosure A L).restrictScalars k)

private theorem isNormal_normalization (A : Subalgebra k L) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsNormal (Desingularization.LogRegularModels.normalization A) := by
  rw [normalization_eq_integralClosure]
  intro x hx
  have hx' : IsIntegral (integralClosure A L) x := hx
  exact isIntegral_trans (R := A) x hx'

private theorem fg_adjoin_union {A : Subalgebra k L} (hA : A.FG) {T : Set L} (hT : T.Finite) :
    (Algebra.adjoin k ((A : Set L) ∪ T)).FG := by
  rw [Algebra.adjoin_union, Algebra.adjoin_eq]
  exact hA.sup (Subalgebra.fg_def.2 ⟨T, hT, rfl⟩)

theorem le_normalize (A : Subalgebra k L) : A ≤ Desingularization.LogRegularModels.normalization A := by
  rw [normalization_eq_integralClosure]
  intro x hx
  exact isIntegral_algebraMap (R := A) (A := L) (x := ⟨x, hx⟩)

theorem normalize_mono {A B : Subalgebra k L} (h : A ≤ B) : Desingularization.LogRegularModels.normalization A ≤ Desingularization.LogRegularModels.normalization B := by
  rw [normalization_eq_integralClosure, normalization_eq_integralClosure]
  intro x hx
  have hx' : IsIntegral A x := hx
  let _ : Algebra A B := (Subalgebra.inclusion h).toAlgebra
  have _ : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  exact hx'.tower_top

theorem normalizedBlowupChart_normalize (A : Subalgebra k L) (S : Set L) (s : L) : Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A S s = Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Desingularization.LogRegularModels.normalization A) S s := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart
  apply le_antisymm
  · exact normalize_mono (Algebra.adjoin_mono (Set.union_subset_union_left _ (le_normalize A)))
  · refine normalize_le_of_le_normal (isNormal_normalization _) (Algebra.adjoin_le (Set.union_subset ?_ ?_))
    · exact normalize_mono (fun x hx => Algebra.subset_adjoin (Or.inl hx))
    · exact fun y hy => le_normalize _ (Algebra.subset_adjoin (Or.inr hy))

private theorem div_mem_normalizedBlowupChart (A : Subalgebra k L) {T : Set L} (s : L) {y : L} (hy : y ∈ T) :
    y / s ∈ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart A T s :=
  le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨y, hy, rfl⟩))

theorem div_mem_of_supNorm_eq {P : Subalgebra k L} (hP : Desingularization.LogRegularModels.IsAffineChart P) {T' : L} (hT : T' ∈ P) (hT0 : T' ≠ 0) {G : Set L}
    (hG : G ⊆ P) {δ : L} (hδ : δ ∈ P)
    (haT : ∃ m : ℕ, (⟨T', hT⟩ : P) ^ m ∈ Ideal.span {p : P | (p : L) ∈ G})
    (hδT : ∃ m : ℕ, (⟨T', hT⟩ : P) ^ m ∈ Ideal.span {(⟨δ, hδ⟩ : P)})
    (hval : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ y : HahnArc k κ P ⟨T', hT⟩,
      supNorm y (Ideal.span {p : P | (p : L) ∈ G} : Set P) = supNorm y (Ideal.span {(⟨δ, hδ⟩ : P)} : Set P)) :
    ∀ x ∈ G, x / δ ∈ P := by
  intro x hx
  obtain ⟨hfg, -, hnorm⟩ := hP
  have : Algebra.FiniteType k P := (Subalgebra.fg_iff_finiteType P).1 hfg
  have : IsNoetherianRing P := Algebra.FiniteType.isNoetherianRing k P
  have : IsIntegrallyClosed P := Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras.isIntegrallyClosed_of_normal hnorm
  have hT0' : (⟨T', hT⟩ : P) ∈ nonZeroDivisors P :=
    mem_nonZeroDivisors_of_ne_zero (fun h => hT0 (congrArg Subtype.val h))
  have heq := Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras.eq_span_of_supNorm_eq (k := k) inferInstance _ hT0' _ _ haT hδT hval
  have hxmem : (⟨x, hG hx⟩ : P) ∈ Ideal.span {(⟨δ, hδ⟩ : P)} :=
    heq ▸ Ideal.subset_span (show ((⟨x, hG hx⟩ : P) : L) ∈ G from hx)
  have hδ0 : δ ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := hδT
    obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hm
    have h1 : (a : L) * δ = T' ^ m := by
      have := congrArg (fun z : P => (z : L)) ha
      simpa using this
    rw [h0, mul_zero] at h1
    exact hT0 (pow_eq_zero_iff'.mp h1.symm).1
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 hxmem
  have hcx : (c : L) * δ = x := by
    have := congrArg (fun z : P => (z : L)) hc
    simpa using this
  rw [← hcx, mul_div_assoc, div_self hδ0, mul_one]
  exact c.2

end

namespace ChartFamilies

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData A K} {q m : ℕ} [IsDomain (Desingularization.FunctorialResolution.GroupoidSmoothness.powerSubalgebra k Q.baseIdeal q)] {S : Desingularization.FunctorialResolution.JetTubes.JetSetup k A K Q q m}
  {L : Type u} [Field L] [Algebra k L]

theorem generator_div_mem_double_blowup (D : S.PatchAtlas) (Ψ : S.AmbientFunctionField →ₐ[k] L) (X' : Subalgebra k L) (i : D.ChartIndex) {x : S.AmbientFunctionField}
    (hx : x ∈ D.productSet i.1) :
    Ψ x / Ψ (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2) ∈
      Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart X' (Ψ '' D.centerSet i.1) (Ψ (S.tCoordinate ^ S.innerBound))) (Ψ '' D.productSet i.1) (Ψ (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2)) := by
  exact div_mem_normalizedBlowupChart _ _ ⟨x, hx, rfl⟩

theorem double_blowup_le_chartSubalgebra (D : S.PatchAtlas) (Ψ : S.AmbientFunctionField →ₐ[k] L) (X' : Subalgebra k L) (i : D.ChartIndex) :
    Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart X' (Ψ '' D.centerSet i.1) (Ψ (S.tCoordinate ^ S.innerBound))) (Ψ '' D.productSet i.1) (Ψ (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2)) ≤
      chartSubalgebra D Ψ X' i := by
  exact Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras.le_away _ _

theorem ideal_generator_div_mem (D : S.PatchAtlas) (hG : D.IsAdmissible) (Ψ : S.AmbientFunctionField →ₐ[k] L) (X' : Subalgebra k L) (i : D.ChartIndex) (j : Fin (D.numFittingGenerators i.1)) :
    Ψ (D.fittingGenerator i.1 j) / Ψ (D.fittingGenerator i.1 i.2.1) ∈ chartSubalgebra D Ψ X' i := by
  have hg : Ψ (D.mixedGenerator i.1 i.2.2) ≠ 0 := (map_ne_zero Ψ).2 (hG.selected_ne_zero i.1 i.2.2)
  have hmem : D.fittingGenerator i.1 j * D.mixedGenerator i.1 i.2.2 ∈ D.productSet i.1 :=
    Set.mul_mem_mul ⟨j, rfl⟩ (hG.selected_mem_right_factor i.1 i.2.2)
  have h := double_blowup_le_chartSubalgebra D Ψ X' i (generator_div_mem_double_blowup D Ψ X' i hmem)
  rwa [map_mul, map_mul, mul_div_mul_right _ _ hg] at h

theorem selected_div_mem (D : S.PatchAtlas) (hG : D.IsAdmissible) (Ψ : S.AmbientFunctionField →ₐ[k] L) (X' : Subalgebra k L) (i : D.ChartIndex)
    (e : Fin (D.numWeightedFittingGenerators i.1) ⊕ Fin (D.numFittingGenerators i.1)) :
    Ψ (D.mixedGenerator i.1 e) / Ψ (D.mixedGenerator i.1 i.2.2) ∈ chartSubalgebra D Ψ X' i := by
  have hf : Ψ (D.fittingGenerator i.1 i.2.1) ≠ 0 :=
    (map_ne_zero Ψ).2 (left_ne_zero_of_mul (hG.generator_product_ne_zero i))
  have hmem : D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 e ∈ D.productSet i.1 :=
    Set.mul_mem_mul ⟨i.2.1, rfl⟩ (hG.selected_mem_right_factor i.1 e)
  have h := double_blowup_le_chartSubalgebra D Ψ X' i (generator_div_mem_double_blowup D Ψ X' i hmem)
  rwa [map_mul, map_mul, mul_div_mul_left _ _ hf] at h

variable [Desingularization.PerfectBaseField k]

theorem chartSubalgebra_isChart {D : S.PatchAtlas} (hG : D.IsAdmissible) (i : D.ChartIndex) (Ψ : S.AmbientFunctionField →ₐ[k] L) {X' : Subalgebra k L}
    (hFG : X'.FG) (hX' : Desingularization.SemistableReduction.BirationalAlgebra.SpansFractionField X') : Desingularization.LogRegularModels.IsAffineChart (chartSubalgebra D Ψ X' i) := by
  have hnf : Desingularization.SemistableReduction.BirationalAlgebra.NormalizationFinite k := Desingularization.SemistableReduction.BirationalAlgebra.normalizationFinite k
  have hC1 : (Algebra.adjoin k ((X' : Set L) ∪
      (fun f => f / Ψ (S.tCoordinate ^ S.innerBound)) '' (Ψ '' D.centerSet i.1))).FG :=
    fg_adjoin_union hFG (((hG.center_finite i.1).image Ψ).image _)
  obtain ⟨hB1, -⟩ := hnf hC1 (isFrac_mono hX' (fun x hx => Algebra.subset_adjoin (Or.inl hx)))
  have hC2 : (Algebra.adjoin k ((Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart X' (Ψ '' D.centerSet i.1)
      (Ψ (S.tCoordinate ^ S.innerBound)) : Set L) ∪
      (fun f => f / Ψ (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2)) ''
        (Ψ '' D.productSet i.1))).FG :=
    fg_adjoin_union hB1.1 (((hG.product_center_finite i.1).image Ψ).image _)
  obtain ⟨hB2, -⟩ := hnf hC2 (isFrac_mono hB1.2.1 (fun x hx => Algebra.subset_adjoin (Or.inl hx)))
  have hf : Ψ (D.fittingGenerator i.1 i.2.1) ≠ 0 :=
    (map_ne_zero Ψ).2 (left_ne_zero_of_mul (hG.generator_product_ne_zero i))
  have hmem : D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 (Sum.inr i.2.1) ∈ D.productSet i.1 :=
    Set.mul_mem_mul ⟨i.2.1, rfl⟩ (hG.selected_mem_right_factor i.1 (Sum.inr i.2.1))
  have hr : Ψ (D.chartRatio i) ∈ Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart (Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart X'
      (Ψ '' D.centerSet i.1) (Ψ (S.tCoordinate ^ S.innerBound))) (Ψ '' D.productSet i.1)
      (Ψ (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2)) := by
    have h := generator_div_mem_double_blowup D Ψ X' i hmem
    have he : Ψ (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 (Sum.inr i.2.1)) /
        Ψ (D.fittingGenerator i.1 i.2.1 * D.mixedGenerator i.1 i.2.2) =
        Ψ (D.mixedGenerator i.1 (Sum.inr i.2.1)) / Ψ (D.mixedGenerator i.1 i.2.2) := by
      rw [map_mul, map_mul, mul_div_mul_left _ _ hf]
    rw [he] at h
    have hr' : D.chartRatio i = D.mixedGenerator i.1 (Sum.inr i.2.1) / D.mixedGenerator i.1 i.2.2 := rfl
    rw [hr', map_div₀]
    exact h
  have hfin : ({(Ψ (D.chartRatio i))⁻¹} : Set L).Finite := Set.finite_singleton _
  exact ⟨fg_adjoin_union hB2.1 hfin,
    isFrac_mono hB2.2.1 (Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras.le_away _ _), Desingularization.FunctorialResolution.JetTubes.ChartSubalgebras.normal_away hB2.2.2 hr⟩

end ChartFamilies

end

end Desingularization.FunctorialResolution.JetTubes.SmoothRestriction
