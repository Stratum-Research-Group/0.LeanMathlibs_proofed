import Desingularization.SemistableReduction.SeriesFamilies.PowDivVarsAdjoin
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeChartsOverPrincipalChart
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem adjoinVarsAndPowDivVars_mono (i : K →ₐ[k] K') {A A' : Subalgebra k K} (g : K) (v : ι → K') (N : ι → ℕ) (h : A ≤ A') :
    adjoinVarsAndPowDivVars i A g v N ≤ adjoinVarsAndPowDivVars i A' g v N := by
  unfold adjoinVarsAndPowDivVars
  apply Algebra.adjoin_mono
  rintro x ((hx | hx) | hx)
  · exact Or.inl (Or.inl (Subalgebra.map_mono h hx))
  · exact Or.inl (Or.inr hx)
  · exact Or.inr hx

theorem isChart_cubeChartOfGenerator (hNF : NormalizationFinite k) [Finite ι] (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K')
    (N : ι → ℕ) (hQ : IsCubeVariables i v N) (hA : Desingularization.LogRegularModels.IsAffineChart A) : Desingularization.LogRegularModels.IsAffineChart (cubeChartOfGenerator i A g v N) :=
  (hNF (adjoinVarsAndPowDivVars_fg i A g v N hA.1) (spansFractionField_adjoinVarsAndPowDivVars i A g v N hQ hA.2.1)).1

theorem isUnitIn_of_le {R S : Subalgebra k K'} (h : R ≤ S) {x : K'} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

theorem adjoinVarsAndPowDivVars_le_of_dominates (i : K →ₐ[k] K') {A R : Subalgebra k K} (g : K) (v : ι → K') (N : ι → ℕ)
    {R₁ R' : Subalgebra k K'} (hAR : IsLocalizationOf A R) (hC : cubeChartOfGenerator i A g v N ≤ R₁) (hR' : R.map i ≤ R')
    (hd : Desingularization.LogRegularModels.Dominates R' R₁) : adjoinVarsAndPowDivVars i R g v N ≤ R₁ := by
  have hB0 : adjoinVarsAndPowDivVars i A g v N ≤ R₁ := le_trans (le_normalize _) hC
  unfold adjoinVarsAndPowDivVars
  rw [Algebra.adjoin_le_iff]
  rintro y ((⟨x, hx, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
  · obtain ⟨p, hp, q, hq, hqU, rfl⟩ := hAR.2 x hx
    have hp1 : i p ∈ R₁ := hB0 (Algebra.subset_adjoin (Or.inl (Or.inl ⟨p, hp, rfl⟩)))
    have hq1 : i q ∈ R₁ := hB0 (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)))
    have hqU' : Desingularization.LogRegularModels.IsUnitIn R' (i q) := isUnitIn_of_le hR' (isUnit_map i hqU)
    have hqU1 : Desingularization.LogRegularModels.IsUnitIn R₁ (i q) := by
      by_contra hn
      exact (hd.2 ⟨hq1, hn⟩).2 hqU'
    show i (p / q) ∈ R₁
    rw [map_div₀, div_eq_mul_inv]
    exact R₁.mul_mem hp1 hqU1.2.2
  · exact hB0 (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩)))
  · exact hB0 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))

theorem spec_cubeChartOfGenerator (hB : SubalgebraSpectrumProperties k) (hV : NormalVarietyProperties k) (hNF : NormalizationFinite k) [Finite ι] (i : K →ₐ[k] K') (v : ι → K')
    (N : ι → ℕ) (X : Desingularization.LogRegularModels.Model k K) (π : Desingularization.LogRegularModels.IdealSheaf k K) (A₀ : Subalgebra k K) (g : K) (hQ : IsCubeVariables i v N)
    (hX : Desingularization.LogRegularModels.IsNormalVariety X) (hA : Desingularization.LogRegularModels.IsAffineChart A₀) (hAX : Desingularization.LogRegularModels.spec A₀ ⊆ X) (hπ : ∀ R ∈ Desingularization.LogRegularModels.spec A₀, π R = Desingularization.LogRegularModels.spanIn R {g}) :
    Desingularization.LogRegularModels.spec (cubeChartOfGenerator i A₀ g v N) = {R' | R' ∈ cubeExtensionSpace i X π v N ∧ ∃ R ∈ Desingularization.LogRegularModels.spec A₀, Desingularization.LogRegularModels.Dominates R' (R.map i)} := by
  have hC := isChart_cubeChartOfGenerator hNF i A₀ g v N hQ hA
  ext R'
  constructor
  · intro hR'
    obtain ⟨hloc, hlocof⟩ := hB.spec_iff.mp hR'
    have hCR : cubeChartOfGenerator i A₀ g v N ≤ R' := hlocof.1
    have hAS : A₀ ≤ R'.comap i := fun x hx =>
      hCR (le_normalize _ (Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, hx, rfl⟩))))
    obtain ⟨R, ⟨hRA, hdS⟩, -⟩ := hB.centre (isLocalSubalgebra_comap i hloc) hAS
    have hdom : Desingularization.LogRegularModels.Dominates R' (R.map i) := dominates_map_of_dominates_comap i hdS
    have hAR : A₀ ≤ R := (hB.spec_iff.mp hRA).2.1
    have hnorm : BirationalAlgebra.IsNormal R' := (hB.pt ⟨_, hC, hR'⟩).2.1
    have hQR : R' ∈ Desingularization.LogRegularModels.spec (cubeChart i R π v N) := by
      rw [cubeChart_eq_cubeChartOfGenerator i R π v N g (hπ R hRA), cubeChartOfGenerator_eq_normalize]
      refine hB.mid hR' (normalize_mono hB (adjoinVarsAndPowDivVars_mono i g v N hAR)) (normalize_le_of_isNormal hB ?_ hnorm)
      unfold adjoinVarsAndPowDivVars
      rw [Algebra.adjoin_le_iff]
      rintro y ((hy | ⟨a, rfl⟩) | ⟨a, rfl⟩)
      · exact hdom.1 hy
      · exact hCR (le_normalize _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))))
      · exact hCR (le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)))
    exact ⟨⟨R, hAX hRA, hdom, hQR⟩, R, hRA, hdom⟩
  · rintro ⟨⟨R, hRX, hdomR, hspec⟩, R₀, hR₀A, hdom₀⟩
    have hloc : IsLocalSubalgebra R' := (hB.spec_iff.mp hspec).1
    have hRR : R = R₀ := hV.dom_eq hX hRX (hAX hR₀A) (isLocalSubalgebra_comap i hloc) (dominates_comap_of_dominates_map i hdomR) (dominates_comap_of_dominates_map i hdom₀)
    subst hRR
    change R' ∈ Desingularization.LogRegularModels.spec (cubeChart i R π v N) at hspec
    rw [cubeChart_eq_cubeChartOfGenerator i R π v N g (hπ R hR₀A), cubeChartOfGenerator_eq_normalize] at hspec
    have hQR' : Desingularization.LogRegularModels.normalization (adjoinVarsAndPowDivVars i R g v N) ≤ R' := (hB.spec_iff.mp hspec).2.1
    have hAR : IsLocalizationOf A₀ R := (hB.spec_iff.mp hR₀A).2
    have hCQ : cubeChartOfGenerator i A₀ g v N ≤ Desingularization.LogRegularModels.normalization (adjoinVarsAndPowDivVars i R g v N) := normalize_mono hB (adjoinVarsAndPowDivVars_mono i g v N hAR.1)
    obtain ⟨R₁, ⟨hR₁, hd₁⟩, -⟩ := hB.centre hloc (le_trans hCQ hQR')
    have hCR₁ : cubeChartOfGenerator i A₀ g v N ≤ R₁ := (hB.spec_iff.mp hR₁).2.1
    have hR₁Q : R₁ ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (adjoinVarsAndPowDivVars i R g v N)) :=
      hB.mid hR₁ hCQ (normalize_le_of_isNormal hB (adjoinVarsAndPowDivVars_le_of_dominates i g v N hAR hCR₁ hdomR.1 hd₁)
        (hB.pt ⟨_, hC, hR₁⟩).2.1)
    obtain ⟨R₂, -, hu⟩ := hB.centre hloc hQR'
    have e1 := hu R' ⟨hspec, le_rfl, subset_rfl⟩
    have e2 := hu R₁ ⟨hR₁Q, hd₁⟩
    rw [e1, ← e2]
    exact hR₁

end Desingularization.SemistableReduction.BallFamilies.CubeChartsOverPrincipalChart
