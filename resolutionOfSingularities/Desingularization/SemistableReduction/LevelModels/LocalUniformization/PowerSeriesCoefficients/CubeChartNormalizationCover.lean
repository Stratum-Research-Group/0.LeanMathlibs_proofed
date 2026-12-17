import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCharts
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.BallPresentation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FractionIntermediateField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTaylorMapsSubstitution
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem normalization_le_of_isNormal (hB : SpecLocalizationProperties vk) {A R : Subalgebra vk.integer K} (h : A ≤ R) (hR : CommutativeAlgebra.IsNormal R) :
    GlobalPrincipalization.normalization A ≤ R := by
  unfold GlobalPrincipalization.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  change IsIntegral A x at hx
  apply hR
  rw [hB.normal_val] at hx ⊢
  intro O hO hRO
  exact hx O hO (le_trans h hRO)

theorem le_normalization (A : Subalgebra vk.integer K) : A ≤ GlobalPrincipalization.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  exact isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A))

theorem normalization_mono (hB : SpecLocalizationProperties vk) {A A' : Subalgebra vk.integer K} (h : A ≤ A') :
    GlobalPrincipalization.normalization A ≤ GlobalPrincipalization.normalization A' := by
  unfold GlobalPrincipalization.normalization
  apply Algebra.adjoin_mono
  intro x hx
  change IsIntegral A x at hx
  change IsIntegral A' x
  rw [hB.normal_val] at hx ⊢
  intro O hO hRO
  exact hx O hO (le_trans h hRO)

theorem isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra vk.integer K} {x : K} (h : IsUnitIn R x) : IsUnitIn (R.map (i.restrictScalars vk.integer)) (i x) := by
  refine ⟨⟨x, h.1, rfl⟩, ?_, ⟨x⁻¹, h.2.2, map_inv₀ i x⟩⟩
  intro h0
  exact h.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)

theorem isUnitIn_mono {R S : Subalgebra vk.integer K'} (h : R ≤ S) {x : K'} (hx : IsUnitIn R x) : IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

def adjoinCubeCoordinates (i : K →ₐ[k] K') (A : Subalgebra vk.integer K) (g : K) (v : ι → K') (N : ι → ℕ) : Subalgebra vk.integer K' :=
  Algebra.adjoin vk.integer ((A.map (i.restrictScalars vk.integer) : Set K') ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a))

theorem cubeChartOfGenerator_eq_normalization (i : K →ₐ[k] K') (A : Subalgebra vk.integer K) (g : K) (v : ι → K') (N : ι → ℕ) :
    cubeChartOfGenerator i A g v N = GlobalPrincipalization.normalization (adjoinCubeCoordinates i A g v N) := rfl

theorem adjoinCubeCoordinates_eq_adjoin_of_adjoin_eq (i : K →ₐ[k] K') (A : Subalgebra vk.integer K) (g : K) (v : ι → K') (N : ι → ℕ) (T : Set K)
    (hT : Algebra.adjoin vk.integer T = A) :
    adjoinCubeCoordinates i A g v N = Algebra.adjoin vk.integer (i '' T ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) := by
  unfold adjoinCubeCoordinates
  rw [← hT, AlgHom.map_adjoin]
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro x ((hx | hx) | hx)
    · exact Algebra.adjoin_mono (fun y hy => Or.inl (Or.inl hy)) hx
    · exact Algebra.subset_adjoin (Or.inl (Or.inr hx))
    · exact Algebra.subset_adjoin (Or.inr hx)
  · apply Algebra.adjoin_mono
    rintro x ((hx | hx) | hx)
    · exact Or.inl (Or.inl (Algebra.subset_adjoin hx))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx

theorem adjoinCubeCoordinates_fg [Finite ι] (i : K →ₐ[k] K') (A : Subalgebra vk.integer K) (g : K) (v : ι → K') (N : ι → ℕ)
    (hA : A.FG) : (adjoinCubeCoordinates i A g v N).FG := by
  obtain ⟨T, hTf, hT⟩ := Subalgebra.fg_def.mp hA
  rw [Subalgebra.fg_def]
  exact ⟨_, ((hTf.image _).union (Set.finite_range _)).union (Set.finite_range _),
    (adjoinCubeCoordinates_eq_adjoin_of_adjoin_eq i A g v N T hT).symm⟩

def fractionSubalgebra (B : Subalgebra vk.integer K') : Subalgebra k K' := (fractionIntermediateField B).toSubalgebra

theorem inv_mem_fractionSubalgebra (B : Subalgebra vk.integer K') {x : K'} (hx : x ∈ fractionSubalgebra B) : x⁻¹ ∈ fractionSubalgebra B :=
  (fractionIntermediateField B).inv_mem hx

theorem isFractionSubalgebra_adjoinCubeCoordinates (i : K →ₐ[k] K') (A : Subalgebra vk.integer K) (g : K) (v : ι → K') (N : ι → ℕ)
    (hQ : IsCubeVariables i v N) (hA : IsFractionSubalgebra A) : IsFractionSubalgebra (adjoinCubeCoordinates i A g v N) := by
  intro x
  let F := (fractionSubalgebra (adjoinCubeCoordinates i A g v N)).toIntermediateField (fun y hy => inv_mem_fractionSubalgebra _ hy)
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨z, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hA z
      refine ⟨i p, Algebra.subset_adjoin (Or.inl (Or.inl ⟨p, hp, rfl⟩)), i q,
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)), ?_, by rw [map_div₀]⟩
      intro h0
      exact hq0 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)
    · exact ⟨v a, Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩)), 1, (adjoinCubeCoordinates i A g v N).one_mem, one_ne_zero,
        by rw [div_one]⟩
  rw [hQ.2.2] at hle
  exact hle (IntermediateField.mem_top (x := x))

theorem adjoinCubeCoordinates_mono (i : K →ₐ[k] K') {A A' : Subalgebra vk.integer K} (g : K) (v : ι → K') (N : ι → ℕ) (h : A ≤ A') :
    adjoinCubeCoordinates i A g v N ≤ adjoinCubeCoordinates i A' g v N := by
  unfold adjoinCubeCoordinates
  apply Algebra.adjoin_mono
  rintro x ((hx | hx) | hx)
  · exact Or.inl (Or.inl (Subalgebra.map_mono h hx))
  · exact Or.inl (Or.inr hx)
  · exact Or.inr hx

theorem adjoinCubeCoordinates_le_of_dominates (i : K →ₐ[k] K') {A R : Subalgebra vk.integer K} (g : K) (v : ι → K') (N : ι → ℕ)
    {R₁ R' : Subalgebra vk.integer K'} (hAR : IsLocalizationOf A R) (hC : cubeChartOfGenerator i A g v N ≤ R₁) (hR' : R.map (i.restrictScalars vk.integer) ≤ R')
    (hd : Dominates R' R₁) : adjoinCubeCoordinates i R g v N ≤ R₁ := by
  have hB0 : adjoinCubeCoordinates i A g v N ≤ R₁ := le_trans (le_normalization _) hC
  unfold adjoinCubeCoordinates
  rw [Algebra.adjoin_le_iff]
  rintro y ((⟨x, hx, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
  · obtain ⟨p, hp, q, hq, hqU, rfl⟩ := hAR.2 x hx
    have hp1 : i p ∈ R₁ := hB0 (Algebra.subset_adjoin (Or.inl (Or.inl ⟨p, hp, rfl⟩)))
    have hq1 : i q ∈ R₁ := hB0 (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)))
    have hqU' : IsUnitIn R' (i q) := isUnitIn_mono hR' (isUnitIn_map i hqU)
    have hqU1 : IsUnitIn R₁ (i q) := by
      by_contra hn
      exact (hd.2 ⟨hq1, hn⟩).2 hqU'
    show i (p / q) ∈ R₁
    rw [map_div₀, div_eq_mul_inv]
    exact R₁.mul_mem hp1 hqU1.2.2
  · exact hB0 (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩)))
  · exact hB0 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))

theorem exists_affineChart_mem_spec_normalization_adjoinCubeCoordinates (hB : SpecLocalizationProperties vk) (hNF : NormalizationFinite vk) [Finite ι] (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ)
    (R : Subalgebra vk.integer K) (g : K) (hQ : IsCubeVariables i v N) (hR : IsPoint R) (hg : g ∈ R) (R' : Subalgebra vk.integer K')
    (hR' : R' ∈ spec (cubeChartOfGenerator i R g v N)) (hd : Dominates R' (R.map (i.restrictScalars vk.integer))) :
    ∃ A₀ : Subalgebra vk.integer K, GlobalPrincipalization.IsAffineChart A₀ ∧ A₀ ≤ R ∧ g ∈ A₀ ∧ IsPoint R' ∧
      R' ∈ spec (GlobalPrincipalization.normalization (adjoinCubeCoordinates i A₀ g v N)) := by
  obtain ⟨A₁, hA₁, hRA₁⟩ := hR
  obtain ⟨f, hfA, hfU, hgT⟩ := hB.spread hRA₁ (Set.finite_singleton g) (Set.singleton_subset_iff.mpr hg)
  have hAw := hB.away_chart hA₁ hfA hfU.2.1
  have hRw : R ∈ spec (away A₁ f) := by rw [hAw.2]; exact ⟨hRA₁, hfU⟩
  set A₀ := away A₁ f with hA₀def
  have hA₀ : GlobalPrincipalization.IsAffineChart A₀ := hAw.1
  have hAR : IsLocalizationOf A₀ R := (hB.spec_iff.mp hRw).2
  have hgA : g ∈ A₀ := hgT rfl
  have hloc : IsLocalSubalgebra R' := (hB.spec_iff.mp hR').1
  rw [cubeChartOfGenerator_eq_normalization] at hR'
  have hQR' : GlobalPrincipalization.normalization (adjoinCubeCoordinates i R g v N) ≤ R' := (hB.spec_iff.mp hR').2.1
  have hC : GlobalPrincipalization.IsAffineChart (cubeChartOfGenerator i A₀ g v N) :=
    (hNF (adjoinCubeCoordinates_fg i A₀ g v N hA₀.1) (isFractionSubalgebra_adjoinCubeCoordinates i A₀ g v N hQ hA₀.2.1)).1
  have hCQ : cubeChartOfGenerator i A₀ g v N ≤ GlobalPrincipalization.normalization (adjoinCubeCoordinates i R g v N) := normalization_mono hB (adjoinCubeCoordinates_mono i g v N hAR.1)
  obtain ⟨R₁, ⟨hR₁, hd₁⟩, -⟩ := hB.centre hloc (le_trans hCQ hQR')
  have hCR₁ : cubeChartOfGenerator i A₀ g v N ≤ R₁ := (hB.spec_iff.mp hR₁).2.1
  have hR₁Q : R₁ ∈ spec (GlobalPrincipalization.normalization (adjoinCubeCoordinates i R g v N)) :=
    hB.mid hR₁ hCQ (normalization_le_of_isNormal hB (adjoinCubeCoordinates_le_of_dominates i g v N hAR hCR₁ hd.1 hd₁)
      (hB.pt ⟨_, hC, hR₁⟩).2.1)
  obtain ⟨R₂, -, hu⟩ := hB.centre hloc hQR'
  have e1 := hu R' ⟨hR', le_rfl, subset_rfl⟩
  have e2 := hu R₁ ⟨hR₁Q, hd₁⟩
  have hE : R' = R₁ := by rw [e1, ← e2]
  rw [← hE] at hR₁
  exact ⟨A₀, hA₀, hAR.1, hgA, ⟨_, hC, hR₁⟩, hR₁⟩

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeTaylorMapsSubstitution
