import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.CubeCoordinatesAdjoin
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeChartsOverPrincipalChart
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CubeTowers
universe u

variable {k K K' : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem adjoinCubeCoordinates_mono (i : K →ₐ[k] K') {A A' : Subalgebra vk.integer K} (g : K) (v : ι → K') (N : ι → ℕ) (h : A ≤ A') :
    adjoinCubeCoordinates i A g v N ≤ adjoinCubeCoordinates i A' g v N := by
  unfold adjoinCubeCoordinates
  apply Algebra.adjoin_mono
  rintro x ((hx | hx) | hx)
  · exact Or.inl (Or.inl (Subalgebra.map_mono h hx))
  · exact Or.inl (Or.inr hx)
  · exact Or.inr hx

theorem isAffineChart_cubeChartOfGenerator (hNF : NormalizationFinite vk) [Finite ι] (i : K →ₐ[k] K') (A : Subalgebra vk.integer K) (g : K) (v : ι → K')
    (N : ι → ℕ) (hQ : IsCubeVariables i v N) (hA : GlobalPrincipalization.IsAffineChart A) : GlobalPrincipalization.IsAffineChart (cubeChartOfGenerator i A g v N) :=
  (hNF (adjoinCubeCoordinates_fg i A g v N hA.1) (isFractionSubalgebra_adjoinCubeCoordinates i A g v N hQ hA.2.1)).1

theorem isUnitIn_mono {R S : Subalgebra vk.integer K'} (h : R ≤ S) {x : K'} (hx : IsUnitIn R x) : IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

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

theorem spec_cubeChartOfGenerator (hB : SpecLocalizationProperties vk) (hV : VarietyProperties vk) (hNF : NormalizationFinite vk) [Finite ι] (i : K →ₐ[k] K') (v : ι → K')
    (N : ι → ℕ) (X : ModelSpace vk K) (π : IdealSheaf vk K) (A₀ : Subalgebra vk.integer K) (g : K) (hQ : IsCubeVariables i v N)
    (hX : IsSeparatedVariety X) (hA : GlobalPrincipalization.IsAffineChart A₀) (hAX : spec A₀ ⊆ X) (hπ : ∀ R ∈ spec A₀, π R = span R {g}) :
    spec (cubeChartOfGenerator i A₀ g v N) = {R' | R' ∈ cubeModelSpace i X π v N ∧ ∃ R ∈ spec A₀, Dominates R' (R.map (i.restrictScalars vk.integer))} := by
  have hC := isAffineChart_cubeChartOfGenerator hNF i A₀ g v N hQ hA
  ext R'
  constructor
  · intro hR'
    obtain ⟨hloc, hlocof⟩ := hB.spec_iff.mp hR'
    have hCR : cubeChartOfGenerator i A₀ g v N ≤ R' := hlocof.1
    have hAS : A₀ ≤ R'.comap (i.restrictScalars vk.integer) := fun x hx =>
      hCR (le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, hx, rfl⟩))))
    obtain ⟨R, ⟨hRA, hdS⟩, -⟩ := hB.centre (isLocalSubalgebra_comap i hloc) hAS
    have hdom : Dominates R' (R.map (i.restrictScalars vk.integer)) := dominates_map_of_dominates_comap i hdS
    have hAR : A₀ ≤ R := (hB.spec_iff.mp hRA).2.1
    have hnorm : CommutativeAlgebra.IsNormal R' := (hB.pt ⟨_, hC, hR'⟩).2.1
    have hQR : R' ∈ spec (cubeChart i R π v N) := by
      rw [cubeChart_eq_cubeChartOfGenerator i R π v N g (hπ R hRA), cubeChartOfGenerator_eq_normalization]
      refine hB.mid hR' (normalization_mono hB (adjoinCubeCoordinates_mono i g v N hAR)) (normalization_le_of_isNormal hB ?_ hnorm)
      unfold adjoinCubeCoordinates
      rw [Algebra.adjoin_le_iff]
      rintro y ((hy | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      · exact hdom.1 hy
      · exact hCR (le_normalization _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))))
      · exact hCR (le_normalization _ (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)))
    exact ⟨⟨R, hAX hRA, hdom, hQR⟩, R, hRA, hdom⟩
  · rintro ⟨⟨R, hRX, hdomR, hspec⟩, R₀, hR₀A, hdom₀⟩
    have hloc : IsLocalSubalgebra R' := (hB.spec_iff.mp hspec).1
    have hRR : R = R₀ := hV.dom_eq hX hRX (hAX hR₀A) (isLocalSubalgebra_comap i hloc) (dominates_comap_of_dominates_map i hdomR) (dominates_comap_of_dominates_map i hdom₀)
    subst hRR
    change R' ∈ spec (cubeChart i R π v N) at hspec
    rw [cubeChart_eq_cubeChartOfGenerator i R π v N g (hπ R hR₀A), cubeChartOfGenerator_eq_normalization] at hspec
    have hQR' : GlobalPrincipalization.normalization (adjoinCubeCoordinates i R g v N) ≤ R' := (hB.spec_iff.mp hspec).2.1
    have hAR : IsLocalizationOf A₀ R := (hB.spec_iff.mp hR₀A).2
    have hCQ : cubeChartOfGenerator i A₀ g v N ≤ GlobalPrincipalization.normalization (adjoinCubeCoordinates i R g v N) := normalization_mono hB (adjoinCubeCoordinates_mono i g v N hAR.1)
    obtain ⟨R₁, ⟨hR₁, hd₁⟩, -⟩ := hB.centre hloc (le_trans hCQ hQR')
    have hCR₁ : cubeChartOfGenerator i A₀ g v N ≤ R₁ := (hB.spec_iff.mp hR₁).2.1
    have hR₁Q : R₁ ∈ spec (GlobalPrincipalization.normalization (adjoinCubeCoordinates i R g v N)) :=
      hB.mid hR₁ hCQ (normalization_le_of_isNormal hB (adjoinCubeCoordinates_le_of_dominates i g v N hAR hCR₁ hdomR.1 hd₁)
        (hB.pt ⟨_, hC, hR₁⟩).2.1)
    obtain ⟨R₂, -, hu⟩ := hB.centre hloc hQR'
    have e1 := hu R' ⟨hspec, le_rfl, subset_rfl⟩
    have e2 := hu R₁ ⟨hR₁Q, hd₁⟩
    rw [e1, ← e2]
    exact hR₁

end Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeChartsOverPrincipalChart
