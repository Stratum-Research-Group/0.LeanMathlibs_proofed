import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.PolydiscInvariance.ConstantRatioOnAdjoin
import Desingularization.SemistableReduction.PolydiscInvariance.RadiusBox
import Desingularization.SemistableReduction.SeriesFamilies.CubeChartDefs
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.Cubes
universe u

section
variable {k K K' : Type u} [Field k] [Field K] [Algebra k K] [Field K'] [Algebra k K']
variable {ι : Type} [Fintype ι] {i : K →ₐ[k] K'} {v : ι → K'} {η : Desingularization.LogRegularModels.SeminormPoint k K} {ζ : (ι → ℝ) → Desingularization.LogRegularModels.SeminormPoint k K'}
  {S : Set (ι → ℝ)}

theorem finite_setOf_mem_spec_hasCenter (hB : SubalgebraSpectrumProperties k) (hpos : ∀ c ∈ S, ∀ a, 0 < c a) (hG : ∀ c ∈ S, IsGaussExtension i v c η (ζ c))
    {A : Subalgebra k K'} {T : Set K'} (hTf : T.Finite) (hAT : A = Algebra.adjoin k T)
    (hom : ∀ t ∈ T, ∃ (g : K) (e : ι → ℤ), t = i g * ∏ a, v a ^ e a) :
    {R | R ∈ Desingularization.LogRegularModels.spec A ∧ ∃ c ∈ S, (ζ c).HasCenter R}.Finite := by
  classical
  let f : Subalgebra k K' → Set K' := fun R => {t | t ∈ T ∧ Desingularization.LogRegularModels.IsUnitIn R t}
  refine Set.Finite.of_finite_image (f := f) ((hTf.finite_subsets).subset ?_) ?_
  · rintro _ ⟨R, -, rfl⟩; exact fun t ht => ht.1
  rintro R₁ ⟨hR₁, c₁, hc₁, hcen₁⟩ R₂ ⟨hR₂, c₂, hc₂, hcen₂⟩ hf
  have hAR₁ : A ≤ R₁ := ((hB.spec_iff).1 hR₁).2.1
  have hAR₂ : A ≤ R₂ := ((hB.spec_iff).1 hR₂).2.1
  have hTA : T ⊆ A := by rw [hAT]; exact Algebra.subset_adjoin
  set w := ζ c₁
  set w' := ζ c₂
  have hU : ∀ t ∈ T, (Desingularization.LogRegularModels.IsUnitIn R₁ t ↔ Desingularization.LogRegularModels.IsUnitIn R₂ t) := by
    intro t ht
    have e := congrArg (fun s : Set K' => t ∈ s) hf
    simp only [f, Set.mem_setOf_eq, eq_iff_iff] at e
    exact ⟨fun h => (e.1 ⟨ht, h⟩).2, fun h => (e.2 ⟨ht, h⟩).2⟩
  have hT : ∀ t ∈ T, (t ∈ w.R ∧ w.v t ≤ 1) ∧ (t ∈ w'.R ∧ w'.v t ≤ 1) := fun t ht =>
    ⟨⟨hcen₁.1 (hAR₁ (hTA ht)), (hcen₁.2 t (hAR₁ (hTA ht))).1⟩,
     ⟨hcen₂.1 (hAR₂ (hTA ht)), (hcen₂.2 t (hAR₂ (hTA ht))).1⟩⟩
  let T₁ : Set K' := {t | t ∈ T ∧ Desingularization.LogRegularModels.IsUnitIn R₁ t}
  have hT₁ : T₁ ⊆ T := fun t ht => ht.1
  have hlt : ∀ t ∈ T, t ∉ T₁ → w.v t < 1 ∧ w'.v t < 1 := by
    intro t ht hn
    have h1 : ¬ Desingularization.LogRegularModels.IsUnitIn R₁ t := fun h => hn ⟨ht, h⟩
    have h2 : ¬ Desingularization.LogRegularModels.IsUnitIn R₂ t := fun h => h1 ((hU t ht).2 h)
    exact ⟨((hcen₁.2 t (hAR₁ (hTA ht))).2).2 h1, ((hcen₂.2 t (hAR₂ (hTA ht))).2).2 h2⟩
  have hone : ∀ t ∈ T₁, w.v t = 1 ∧ w'.v t = 1 := by
    intro t ht
    have h2 : Desingularization.LogRegularModels.IsUnitIn R₂ t := (hU t ht.1).1 ht.2
    refine ⟨le_antisymm (hT t ht.1).1.2 (not_lt.1 fun h => ?_), le_antisymm (hT t ht.1).2.2 (not_lt.1 fun h => ?_)⟩
    · exact ((hcen₁.2 t (hAR₁ (hTA ht.1))).2.1 h) ht.2
    · exact ((hcen₂.2 t (hAR₂ (hTA ht.1))).2.1 h) h2
  have hQ : ∀ t ∈ T₁, HasConstantRatioMulMonomial i v η c₁ c₂ t := by
    intro t ht
    obtain ⟨g, e, rfl⟩ := hom t ht.1
    exact hasConstantRatioMulMonomial_of_toFun_eq_one (hpos c₁ hc₁) (hpos c₂ hc₂) (hG c₁ hc₁) (hG c₂ hc₂) (hT _ ht.1).1.1 (hone _ ht).1 (hone _ ht).2
  have heq : ∀ y ∈ Algebra.adjoin k T₁, w.v y = w'.v y := by
    intro y hy
    have hy1 := mem_ring_and_le_one_of_mem_adjoin w (fun t ht => (hT t (hT₁ ht)).1) hy
    have hy2 := mem_ring_and_le_one_of_mem_adjoin w' (fun t ht => (hT t (hT₁ ht)).2) hy
    exact toFun_eq_of_hasConstantRatioMulMonomial (hpos c₁ hc₁) (hpos c₂ hc₂) (hG c₁ hc₁) (hG c₂ hc₂) (hasConstantRatioMulMonomial_of_mem_adjoin hQ hy) hy1.1 hy2.1
  have hsame : ∀ x ∈ A, (Desingularization.LogRegularModels.IsUnitIn R₁ x ↔ Desingularization.LogRegularModels.IsUnitIn R₂ x) := by
    intro x hx
    have hl := toFun_lt_one_iff_of_eq_on_adjoin w w' hT₁ hT hlt heq (by rw [← hAT]; exact hx)
    have e1 := (hcen₁.2 x (hAR₁ hx)).2
    have e2 := (hcen₂.2 x (hAR₂ hx)).2
    constructor
    · intro h; by_contra h'; exact (e1.1 (hl.2 (e2.2 h'))) h
    · intro h; by_contra h'; exact (e2.1 (hl.1 (e1.2 h'))) h
  obtain ⟨p₁, _, hp₁, hR₁eq, -⟩ := hB.atPrime hAR₁ hR₁
  obtain ⟨p₂, _, hp₂, hR₂eq, -⟩ := hB.atPrime hAR₂ hR₂
  have hp : p₁ = p₂ := by
    ext a; rw [hp₁, hp₂]; exact not_congr (hsame a a.2)
  rw [hR₁eq, hR₂eq, hp]

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]

theorem exists_eq_mul_prod_zpow_of_isHomogeneous (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined k) {A B : LocalizedFrame k} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι] {v : ι → B.K}
    {N : ι → ℕ} (hcube : IsCube A B i v N) {t : B.K} (ht : Desingularization.SemistableReduction.BirationalAlgebra.IsHomogeneous B.F.G t) :
    ∃ (g : A.K) (e : ι → ℤ), t = i g * ∏ a, v a ^ e a := by
  obtain ⟨σ, hwt⟩ := hcube.wt
  have hq := (hCubeGradingDetermined i ι v N A.F.G B.F.G σ ⟨hcube.pos, hcube.indep, hcube.gen⟩ hwt).1
  obtain ⟨l', hl'⟩ := ht
  let l : Fin A.j → ℤ := fun j => l' (σ.symm (Sum.inl j))
  let e : ι → ℤ := fun a => l' (σ.symm (Sum.inr a))
  have hle : (fun b => Sum.elim l e (σ b)) = l' := by
    funext b
    rcases h : σ b with j | a
    · show l' (σ.symm (Sum.inl j)) = l' b; rw [← h, Equiv.symm_apply_apply]
    · show l' (σ.symm (Sum.inr a)) = l' b; rw [← h, Equiv.symm_apply_apply]
  have h2 : t ∈ (B.F.G.pc (fun b => Sum.elim l e (σ b)) : Set B.K) := by rw [hle]; exact hl'
  rw [hq l e] at h2
  obtain ⟨f, -, rfl⟩ := h2
  exact ⟨f, e, rfl⟩

theorem finite_setOf_isModelCenter_radiusBox (hL : Cubes.LocalAlgebraInputs k) (hCubeGradingDetermined : BallFamilies.CubeGradingDetermined k) (A B : LocalizedFrame k) (i : A.K →ₐ[k] B.K) (ι : Type) [Fintype ι]
    (v : ι → B.K) (N : ι → ℕ) (hcube : IsCube A B i v N) (η : A.Point) (hη : η ∈ A.F.tube A.space) (ζ : (ι → ℝ) → B.Point)
    (hG : ∀ c ∈ radiusBox η N, IsGaussExtension i v c η (ζ c)) (s : Desingularization.LogRegularModels.IdealSheaf k B.K) (hs : B.F.IsAdmissibleIdeal B.space s) :
    {R | ∃ c ∈ radiusBox η N, IsCenterOnNormalizedBlowup B.F s (ζ c) R}.Finite := by
  have hnv := hL.normalizedBlowupChartDescription.var B.F.var hs.1
  obtain ⟨s', hs'f, hs'ch, hWeq⟩ := hL.var.inv_cover hnv.1 (hnv.2.2.2 B.F.G B.F.inv hs.2.1)
  have hfin : ∀ A' ∈ s', {R | R ∈ Desingularization.LogRegularModels.spec A' ∧ ∃ c ∈ radiusBox η N, (ζ c).HasCenter R}.Finite := by
    intro A' hA'
    obtain ⟨T, hTf, hThom, hAT⟩ := hL.grad.gens (hs'ch A' hA').2 (hs'ch A' hA').1.1
    exact finite_setOf_mem_spec_hasCenter hL.base (pos_of_mem_radiusBox hL hη N) hG hTf hAT fun t ht => exists_eq_mul_prod_zpow_of_isHomogeneous hCubeGradingDetermined hcube (hThom t ht)
  refine (hs'f.biUnion hfin).subset ?_
  rintro R ⟨c, hc, hRW, hcen⟩
  rw [hWeq] at hRW
  obtain ⟨A', hA', hRA⟩ := Set.mem_iUnion₂.1 hRW
  exact Set.mem_iUnion₂.2 ⟨A', hA', hRA, c, hc, hcen⟩

end Desingularization.SemistableReduction.CubeTranslations.GaussNormsContinuousAndCentersFinite
