import Desingularization.SemistableReduction.LogChartAlgebra.BoundedMulNonarchimedeanSeminorm
namespace Desingularization.SemistableReduction.BirationalAlgebra.TubePointsSeparatedByIdealNorms
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.GermFamilies.ResolutionHypotheses Desingularization.SemistableReduction.BirationalAlgebra
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K}

noncomputable def evalOrZero (v : A → ℝ) (t : K) : ℝ := by
  classical
  exact if h : t ∈ A then v ⟨t, h⟩ else 0

theorem evalOrZero_of_mem (v : A → ℝ) {t : K} (ht : t ∈ A) : evalOrZero v t = v ⟨t, ht⟩ := by
  unfold evalOrZero; rw [dif_pos ht]

theorem continuous_evalOrZero (t : K) : Continuous fun v : A → ℝ => evalOrZero v t := by
  unfold evalOrZero; split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem isClosed_setOf_isBoundedMulNonarchimedean : IsClosed {v : A → ℝ | IsBoundedMulNonarchimedean v} := by
  have e : {v : A → ℝ | IsBoundedMulNonarchimedean v} = {v | v 1 = 1} ∩ {v | v 0 = 0} ∩ (⋂ a, ⋂ b, {v | v (a * b) = v a * v b}) ∩
      (⋂ a, ⋂ b, {v | v (a + b) ≤ max (v a) (v b)}) ∩ (⋂ a, {v | 0 ≤ v a}) ∩ (⋂ a, {v | v a ≤ 1}) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩; exact ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩
    · rintro ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩; exact ⟨h1, h2, h3, h4, h5, h6⟩
  have c1 : IsClosed {v : A → ℝ | v 1 = 1} := isClosed_eq (continuous_apply (1 : A)) continuous_const
  have c2 : IsClosed {v : A → ℝ | v 0 = 0} := isClosed_eq (continuous_apply (0 : A)) continuous_const
  have c3 : IsClosed (⋂ a : A, ⋂ b : A, {v : A → ℝ | v (a * b) = v a * v b}) :=
    isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_eq (continuous_apply (a * b)) ((continuous_apply a).mul (continuous_apply b))
  have c4 : IsClosed (⋂ a : A, ⋂ b : A, {v : A → ℝ | v (a + b) ≤ max (v a) (v b)}) :=
    isClosed_iInter fun a => isClosed_iInter fun b =>
      isClosed_le (continuous_apply (a + b)) ((continuous_apply a).max (continuous_apply b))
  have c5 : IsClosed (⋂ a : A, {v : A → ℝ | 0 ≤ v a}) :=
    isClosed_iInter fun a => isClosed_le continuous_const (continuous_apply a)
  have c6 : IsClosed (⋂ a : A, {v : A → ℝ | v a ≤ 1}) :=
    isClosed_iInter fun a => isClosed_le (continuous_apply a) continuous_const
  rw [e]
  exact ((((c1.inter c2).inter c3).inter c4).inter c5).inter c6

def normalizedSeminorms (A : Subalgebra k K) (S : Set K) : Set (A → ℝ) :=
  {v | IsBoundedMulNonarchimedean v ∧ (∀ s ∈ S, evalOrZero v s ≤ Real.exp (-1)) ∧ ∃ s ∈ S, evalOrZero v s = Real.exp (-1)}

theorem isCompact_normalizedSeminorms {S : Set K} (hS : S.Finite) : IsCompact (normalizedSeminorms A S) := by
  have e : normalizedSeminorms A S = {v : A → ℝ | IsBoundedMulNonarchimedean v} ∩ (⋂ s ∈ S, {v | evalOrZero v s ≤ Real.exp (-1)}) ∩
      (⋃ s ∈ S, {v | evalOrZero v s = Real.exp (-1)}) := by
    ext v
    simp only [normalizedSeminorms, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  have hc : IsClosed (normalizedSeminorms A S) := by
    rw [e]
    exact (isClosed_setOf_isBoundedMulNonarchimedean.inter (isClosed_biInter fun s _ => isClosed_le (continuous_evalOrZero s) continuous_const)).inter
      (hS.isClosed_biUnion fun s _ => isClosed_eq (continuous_evalOrZero s) continuous_const)
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hc ?_
  intro v hv a _
  exact ⟨hv.1.nonneg a, hv.1.le_one a⟩

theorem toPoint_v_eq_evalOrZero {v : A → ℝ} (hv : IsBoundedMulNonarchimedean v) {t : K} (ht : t ∈ A) : (toPoint hv).v t = evalOrZero v t := by
  rw [evalOrZero_of_mem v ht]; exact toPoint_v hv ⟨t, ht⟩

theorem exists_mem_spec_toPoint_hasCenter (hp : SeminormPointProperties k) {v : A → ℝ} (hv : IsBoundedMulNonarchimedean v) : ∃ R ∈ Desingularization.LogRegularModels.spec A, (toPoint hv).HasCenter R :=
  hp.cen_ex (le_localizationAt A _) fun f hf => by rw [toPoint_v_eq_evalOrZero hv hf, evalOrZero_of_mem v hf]; exact hv.le_one _

theorem exists_mem_idealNorm_eq_of_pull_span_eq (hp : SeminormPointProperties k) {X W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hXv : Desingularization.LogRegularModels.IsNormalVariety X) (hWv : Desingularization.LogRegularModels.IsNormalVariety W)
    (hOver : LiesOver W X) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J) (hAW : Desingularization.LogRegularModels.spec A ⊆ W) {T : Set K} (hT : T.Finite) (hTA : T ⊆ A)
    (hTne : T.Nonempty) (hTe : ∀ R ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.pullback X J R = Desingularization.LogRegularModels.spanIn R T) {u : Desingularization.LogRegularModels.SeminormPoint k K} {R'}
    (hR' : R' ∈ Desingularization.LogRegularModels.spec A) (cu : u.HasCenter R') :
    (∃ g ∈ T, Desingularization.LogRegularModels.idealNorm X J u = u.v g) ∧ ∀ t ∈ T, u.v t ≤ Desingularization.LogRegularModels.idealNorm X J u := by
  rw [← hp.norm_pull hXv hWv hOver hJ ⟨R', hAW hR', cu⟩]
  obtain ⟨h1, h2⟩ := hp.norm (J := Desingularization.LogRegularModels.pullback X J) hWv (hAW hR') cu hT hTne (hTA.trans (le_of_mem_spec hR'))
    (hTe R' hR')
  exact ⟨h1, fun t ht => h2 t (by rw [hTe R' hR']; exact Submodule.subset_span ht)⟩

theorem exists_finite_span_eq_pull (hv : NormalVarietyProperties k) (hi : CoherentIdealProperties k) {X W : Desingularization.LogRegularModels.Model k K} {J : Desingularization.LogRegularModels.IdealSheaf k K} (hXv : Desingularization.LogRegularModels.IsNormalVariety X)
    (hWv : Desingularization.LogRegularModels.IsNormalVariety W) (hOver : LiesOver W X) (hJ : Desingularization.LogRegularModels.IsCoherentIdeal X J) (hA : Desingularization.LogRegularModels.IsAffineChart A) (hAW : Desingularization.LogRegularModels.spec A ⊆ W) :
    ∃ T : Set K, T.Finite ∧ T ⊆ A ∧ T.Nonempty ∧ ∀ R ∈ Desingularization.LogRegularModels.spec A, Desingularization.LogRegularModels.pullback X J R = Desingularization.LogRegularModels.spanIn R T := by
  have hWW : Desingularization.LogRegularModels.IsOpenSubspace W W := ⟨subset_rfl, fun R hR => hv.pt hWv hR⟩
  obtain ⟨T, hT, hTA, ⟨f, hf, -⟩, hTe⟩ := (hi.pull_idl hXv hWW hOver hJ).1 A hA hAW
  exact ⟨T, hT, hTA, ⟨f, hf⟩, hTe⟩

theorem one_mem_spanIn_of_isUnit {R : Subalgebra k K} {S : Set K} {s : K} (hs : s ∈ S) (hu : Desingularization.LogRegularModels.IsUnitIn R s) :
    (1 : K) ∈ Desingularization.LogRegularModels.spanIn R S := by
  have := Submodule.smul_mem (Submodule.span R S) (⟨s⁻¹, hu.2.2⟩ : R) (Submodule.subset_span hs)
  rw [Subalgebra.smul_def] at this
  show (1 : K) ∈ Submodule.span R S
  convert this using 1
  exact (inv_mul_cancel₀ hu.2.1).symm

end Desingularization.SemistableReduction.BirationalAlgebra.TubePointsSeparatedByIdealNorms
