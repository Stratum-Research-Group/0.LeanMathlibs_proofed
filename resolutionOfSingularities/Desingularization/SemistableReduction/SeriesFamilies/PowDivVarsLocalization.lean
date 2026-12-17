import Desingularization.SemistableReduction.SeriesFamilies.CubeChartDefs
import Desingularization.SemistableReduction.SeriesFamilies.BallPresentations
open scoped BigOperators
namespace Desingularization.SemistableReduction.BallFamilies.CubeTaylorMapsSubstitution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.Cubes
universe u

variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] {ι : Type}

theorem normalize_le_of_isNormal (hB : SubalgebraSpectrumProperties k) {A R : Subalgebra k K} (h : A ≤ R) (hR : BirationalAlgebra.IsNormal R) :
    Desingularization.LogRegularModels.normalization A ≤ R := by
  unfold Desingularization.LogRegularModels.normalization
  rw [Algebra.adjoin_le_iff]
  intro x hx
  change IsIntegral A x at hx
  apply hR
  rw [hB.normal_val] at hx ⊢
  intro O hO hRO
  exact hx O hO (le_trans h hRO)

theorem le_normalize (A : Subalgebra k K) : A ≤ Desingularization.LogRegularModels.normalization A := by
  intro x hx
  apply Algebra.subset_adjoin
  exact isIntegral_algebraMap (R := A) (x := (⟨x, hx⟩ : A))

theorem normalize_mono (hB : SubalgebraSpectrumProperties k) {A A' : Subalgebra k K} (h : A ≤ A') :
    Desingularization.LogRegularModels.normalization A ≤ Desingularization.LogRegularModels.normalization A' := by
  unfold Desingularization.LogRegularModels.normalization
  apply Algebra.adjoin_mono
  intro x hx
  change IsIntegral A x at hx
  change IsIntegral A' x
  rw [hB.normal_val] at hx ⊢
  intro O hO hRO
  exact hx O hO (le_trans h hRO)

theorem isUnitIn_map (i : K →ₐ[k] K') {R : Subalgebra k K} {x : K} (h : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn (R.map i) (i x) := by
  refine ⟨⟨x, h.1, rfl⟩, ?_, ⟨x⁻¹, h.2.2, map_inv₀ i x⟩⟩
  intro h0
  exact h.2.1 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)

theorem isUnitIn_mono {R S : Subalgebra k K'} (h : R ≤ S) {x : K'} (hx : Desingularization.LogRegularModels.IsUnitIn R x) : Desingularization.LogRegularModels.IsUnitIn S x :=
  ⟨h hx.1, hx.2.1, h hx.2.2⟩

def adjoinVarsAndPowDivVars (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) : Subalgebra k K' :=
  Algebra.adjoin k ((A.map i : Set K') ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a))

theorem cubeChartOfGenerator_eq_normalize (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) :
    cubeChartOfGenerator i A g v N = Desingularization.LogRegularModels.normalization (adjoinVarsAndPowDivVars i A g v N) := rfl

theorem adjoinVarsAndPowDivVars_eq_adjoin (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ) (T : Set K)
    (hT : Algebra.adjoin k T = A) :
    adjoinVarsAndPowDivVars i A g v N = Algebra.adjoin k (i '' T ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)) := by
  unfold adjoinVarsAndPowDivVars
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

theorem adjoinVarsAndPowDivVars_fg [Finite ι] (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ)
    (hA : A.FG) : (adjoinVarsAndPowDivVars i A g v N).FG := by
  obtain ⟨T, hTf, hT⟩ := Subalgebra.fg_def.mp hA
  rw [Subalgebra.fg_def]
  exact ⟨_, ((hTf.image _).union (Set.finite_range _)).union (Set.finite_range _),
    (adjoinVarsAndPowDivVars_eq_adjoin i A g v N T hT).symm⟩

def fractionSubalgebra (B : Subalgebra k K') : Subalgebra k K' where
  carrier := {x | ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * c, B.mul_mem ha hc, b * d, B.mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * d + b * c, B.add_mem (B.mul_mem ha hd) (B.mul_mem hb hc), b * d, B.mul_mem hb hd,
      mul_ne_zero hb0 hd0, by rw [div_add_div _ _ hb0 hd0]⟩
  algebraMap_mem' := by
    intro c
    exact ⟨algebraMap k K' c, B.algebraMap_mem c, 1, B.one_mem, one_ne_zero, by rw [div_one]⟩

theorem inv_mem_fractionSubalgebra (B : Subalgebra k K') {x : K'} (hx : x ∈ fractionSubalgebra B) : x⁻¹ ∈ fractionSubalgebra B := by
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hx
  by_cases ha0 : a = 0
  · exact ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by simp [ha0]⟩
  · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩

theorem spansFractionField_adjoinVarsAndPowDivVars (i : K →ₐ[k] K') (A : Subalgebra k K) (g : K) (v : ι → K') (N : ι → ℕ)
    (hQ : IsCubeVariables i v N) (hA : SpansFractionField A) : SpansFractionField (adjoinVarsAndPowDivVars i A g v N) := by
  intro x
  let F := (fractionSubalgebra (adjoinVarsAndPowDivVars i A g v N)).toIntermediateField (fun y hy => inv_mem_fractionSubalgebra _ hy)
  have hle : IntermediateField.adjoin k (Set.range i ∪ Set.range v) ≤ F := by
    rw [IntermediateField.adjoin_le_iff]
    rintro y (⟨z, rfl⟩ | ⟨a, rfl⟩)
    · obtain ⟨p, hp, q, hq, hq0, rfl⟩ := hA z
      refine ⟨i p, Algebra.subset_adjoin (Or.inl (Or.inl ⟨p, hp, rfl⟩)), i q,
        Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)), ?_, by rw [map_div₀]⟩
      intro h0
      exact hq0 ((map_eq_zero_iff i i.toRingHom.injective).mp h0)
    · exact ⟨v a, Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩)), 1, (adjoinVarsAndPowDivVars i A g v N).one_mem, one_ne_zero,
        by rw [div_one]⟩
  rw [hQ.2.2] at hle
  exact hle (IntermediateField.mem_top (x := x))

theorem adjoinVarsAndPowDivVars_mono (i : K →ₐ[k] K') {A A' : Subalgebra k K} (g : K) (v : ι → K') (N : ι → ℕ) (h : A ≤ A') :
    adjoinVarsAndPowDivVars i A g v N ≤ adjoinVarsAndPowDivVars i A' g v N := by
  unfold adjoinVarsAndPowDivVars
  apply Algebra.adjoin_mono
  rintro x ((hx | hx) | hx)
  · exact Or.inl (Or.inl (Subalgebra.map_mono h hx))
  · exact Or.inl (Or.inr hx)
  · exact Or.inr hx

theorem adjoinVarsAndPowDivVars_le_of_isLocalizationOf (i : K →ₐ[k] K') {A R : Subalgebra k K} (g : K) (v : ι → K') (N : ι → ℕ)
    {R₁ R' : Subalgebra k K'} (hAR : IsLocalizationOf A R) (hC : cubeChartOfGenerator i A g v N ≤ R₁) (hR' : R.map i ≤ R')
    (hd : Desingularization.LogRegularModels.Dominates R' R₁) : adjoinVarsAndPowDivVars i R g v N ≤ R₁ := by
  have hB0 : adjoinVarsAndPowDivVars i A g v N ≤ R₁ := le_trans (le_normalize _) hC
  unfold adjoinVarsAndPowDivVars
  rw [Algebra.adjoin_le_iff]
  rintro y ((⟨x, hx, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
  · obtain ⟨p, hp, q, hq, hqU, rfl⟩ := hAR.2 x hx
    have hp1 : i p ∈ R₁ := hB0 (Algebra.subset_adjoin (Or.inl (Or.inl ⟨p, hp, rfl⟩)))
    have hq1 : i q ∈ R₁ := hB0 (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)))
    have hqU' : Desingularization.LogRegularModels.IsUnitIn R' (i q) := isUnitIn_mono hR' (isUnitIn_map i hqU)
    have hqU1 : Desingularization.LogRegularModels.IsUnitIn R₁ (i q) := by
      by_contra hn
      exact (hd.2 ⟨hq1, hn⟩).2 hqU'
    show i (p / q) ∈ R₁
    rw [map_div₀, div_eq_mul_inv]
    exact R₁.mul_mem hp1 hqU1.2.2
  · exact hB0 (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩)))
  · exact hB0 (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩))

theorem exists_chart_mem_spec_normalize_adjoin_of_mem_spec (hB : SubalgebraSpectrumProperties k) (hNF : NormalizationFinite k) [Finite ι] (i : K →ₐ[k] K') (v : ι → K') (N : ι → ℕ)
    (R : Subalgebra k K) (g : K) (hQ : IsCubeVariables i v N) (hR : IsPoint R) (hg : g ∈ R) (R' : Subalgebra k K')
    (hR' : R' ∈ Desingularization.LogRegularModels.spec (cubeChartOfGenerator i R g v N)) (hd : Desingularization.LogRegularModels.Dominates R' (R.map i)) :
    ∃ A₀ : Subalgebra k K, Desingularization.LogRegularModels.IsAffineChart A₀ ∧ A₀ ≤ R ∧ g ∈ A₀ ∧ IsPoint R' ∧
      R' ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (adjoinVarsAndPowDivVars i A₀ g v N)) := by
  obtain ⟨A₁, hA₁, hRA₁⟩ := hR
  obtain ⟨f, hfA, hfU, hgT⟩ := hB.spread hRA₁ (Set.finite_singleton g) (Set.singleton_subset_iff.mpr hg)
  have hAw := hB.away_chart hA₁ hfA hfU.2.1
  have hRw : R ∈ Desingularization.LogRegularModels.spec (away A₁ f) := by rw [hAw.2]; exact ⟨hRA₁, hfU⟩
  set A₀ := away A₁ f with hA₀def
  have hA₀ : Desingularization.LogRegularModels.IsAffineChart A₀ := hAw.1
  have hAR : IsLocalizationOf A₀ R := (hB.spec_iff.mp hRw).2
  have hgA : g ∈ A₀ := hgT rfl
  have hloc : IsLocalSubalgebra R' := (hB.spec_iff.mp hR').1
  rw [cubeChartOfGenerator_eq_normalize] at hR'
  have hQR' : Desingularization.LogRegularModels.normalization (adjoinVarsAndPowDivVars i R g v N) ≤ R' := (hB.spec_iff.mp hR').2.1
  have hC : Desingularization.LogRegularModels.IsAffineChart (cubeChartOfGenerator i A₀ g v N) :=
    (hNF (adjoinVarsAndPowDivVars_fg i A₀ g v N hA₀.1) (spansFractionField_adjoinVarsAndPowDivVars i A₀ g v N hQ hA₀.2.1)).1
  have hCQ : cubeChartOfGenerator i A₀ g v N ≤ Desingularization.LogRegularModels.normalization (adjoinVarsAndPowDivVars i R g v N) := normalize_mono hB (adjoinVarsAndPowDivVars_mono i g v N hAR.1)
  obtain ⟨R₁, ⟨hR₁, hd₁⟩, -⟩ := hB.centre hloc (le_trans hCQ hQR')
  have hCR₁ : cubeChartOfGenerator i A₀ g v N ≤ R₁ := (hB.spec_iff.mp hR₁).2.1
  have hR₁Q : R₁ ∈ Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (adjoinVarsAndPowDivVars i R g v N)) :=
    hB.mid hR₁ hCQ (normalize_le_of_isNormal hB (adjoinVarsAndPowDivVars_le_of_isLocalizationOf i g v N hAR hCR₁ hd.1 hd₁)
      (hB.pt ⟨_, hC, hR₁⟩).2.1)
  obtain ⟨R₂, -, hu⟩ := hB.centre hloc hQR'
  have e1 := hu R' ⟨hR', le_rfl, subset_rfl⟩
  have e2 := hu R₁ ⟨hR₁Q, hd₁⟩
  have hE : R' = R₁ := by rw [e1, ← e2]
  rw [← hE] at hR₁
  exact ⟨A₀, hA₀, hAR.1, hgA, ⟨_, hC, hR₁⟩, hR₁⟩

end Desingularization.SemistableReduction.BallFamilies.CubeTaylorMapsSubstitution
