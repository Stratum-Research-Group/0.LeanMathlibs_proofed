import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LogChartAlgebra.BoundedNonarchimedeanAbsValue
namespace Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealNormsSeparateTube
open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.ResolutionPredicates Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras
universe u
variable {k : Type u} [Field k] {K : Type u} [Field K] [Algebra k K] {A : Subalgebra k K}

noncomputable def extendByZero (v : A → ℝ) (t : K) : ℝ := by
  classical
  exact if h : t ∈ A then v ⟨t, h⟩ else 0

theorem extendByZero_of_mem (v : A → ℝ) {t : K} (ht : t ∈ A) : extendByZero v t = v ⟨t, ht⟩ := by
  unfold extendByZero; rw [dif_pos ht]

theorem continuous_extendByZero (t : K) : Continuous fun v : A → ℝ => extendByZero v t := by
  unfold extendByZero; split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem isClosed_setOf_isBoundedNonarchimedeanAbsValue : IsClosed {v : A → ℝ | IsBoundedNonarchimedeanAbsValue v} := by
  have e : {v : A → ℝ | IsBoundedNonarchimedeanAbsValue v} = {v | v 1 = 1} ∩ {v | v 0 = 0} ∩ (⋂ a, ⋂ b, {v | v (a * b) = v a * v b}) ∩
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
  {v | IsBoundedNonarchimedeanAbsValue v ∧ (∀ s ∈ S, extendByZero v s ≤ Real.exp (-1)) ∧ ∃ s ∈ S, extendByZero v s = Real.exp (-1)}

theorem isCompact_normalizedSeminorms {S : Set K} (hS : S.Finite) : IsCompact (normalizedSeminorms A S) := by
  have e : normalizedSeminorms A S = {v : A → ℝ | IsBoundedNonarchimedeanAbsValue v} ∩ (⋂ s ∈ S, {v | extendByZero v s ≤ Real.exp (-1)}) ∩
      (⋃ s ∈ S, {v | extendByZero v s = Real.exp (-1)}) := by
    ext v
    simp only [normalizedSeminorms, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  have hc : IsClosed (normalizedSeminorms A S) := by
    rw [e]
    exact (isClosed_setOf_isBoundedNonarchimedeanAbsValue.inter (isClosed_biInter fun s _ => isClosed_le (continuous_extendByZero s) continuous_const)).inter
      (hS.isClosed_biUnion fun s _ => isClosed_eq (continuous_extendByZero s) continuous_const)
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hc ?_
  intro v hv a _
  exact ⟨hv.1.nonneg a, hv.1.le_one a⟩

theorem toPoint_toFun_eq_extendByZero {v : A → ℝ} (hv : IsBoundedNonarchimedeanAbsValue v) {t : K} (ht : t ∈ A) : (toPoint hv).v t = extendByZero v t := by
  rw [extendByZero_of_mem v ht]; exact toPoint_toFun_coe hv ⟨t, ht⟩

theorem exists_mem_spec_toPoint_hasCenter (hp : ValuativePointProperties k) {v : A → ℝ} (hv : IsBoundedNonarchimedeanAbsValue v) : ∃ R ∈ spec A, (toPoint hv).HasCenterOn R :=
  hp.cen_ex (le_localizationAt A _) fun f hf => by rw [toPoint_toFun_eq_extendByZero hv hf, extendByZero_of_mem v hf]; exact hv.le_one _

theorem idealNorm_eq_max_toFun_of_spanIn_eq (hp : ValuativePointProperties k) {X W : BirationalSpace k K} {J : IdealSheaf k K} (hXv : IsNormalSeparatedVariety X) (hWv : IsNormalSeparatedVariety W)
    (hOver : LiesOver W X) (hJ : IsCoherentIdeal X J) (hAW : spec A ⊆ W) {T : Set K} (hT : T.Finite) (hTA : T ⊆ A)
    (hTne : T.Nonempty) (hTe : ∀ R ∈ spec A, pullback X J R = spanIn R T) {u : SeminormPoint k K} {R'}
    (hR' : R' ∈ spec A) (cu : u.HasCenterOn R') :
    (∃ g ∈ T, idealNorm X J u = u.v g) ∧ ∀ t ∈ T, u.v t ≤ idealNorm X J u := by
  rw [← hp.norm_pull hXv hWv hOver hJ ⟨R', hAW hR', cu⟩]
  obtain ⟨h1, h2⟩ := hp.norm (J := pullback X J) hWv (hAW hR') cu hT hTne (hTA.trans (le_of_mem_spec hR'))
    (hTe R' hR')
  exact ⟨h1, fun t ht => h2 t (by rw [hTe R' hR']; exact Submodule.subset_span ht)⟩

theorem exists_finite_spanIn_eq_pullback (hv : VarietyProperties k) (hi : IdealSheafProperties k) {X W : BirationalSpace k K} {J : IdealSheaf k K} (hXv : IsNormalSeparatedVariety X)
    (hWv : IsNormalSeparatedVariety W) (hOver : LiesOver W X) (hJ : IsCoherentIdeal X J) (hA : IsAffineChart A) (hAW : spec A ⊆ W) :
    ∃ T : Set K, T.Finite ∧ T ⊆ A ∧ T.Nonempty ∧ ∀ R ∈ spec A, pullback X J R = spanIn R T := by
  have hWW : IsOpenIn W W := ⟨subset_rfl, fun R hR => hv.pt hWv hR⟩
  obtain ⟨T, hT, hTA, ⟨f, hf, -⟩, hTe⟩ := (hi.pull_idl hXv hWW hOver hJ).1 A hA hAW
  exact ⟨T, hT, hTA, ⟨f, hf⟩, hTe⟩

theorem one_mem_spanIn_of_isUnitIn {R : Subalgebra k K} {S : Set K} {s : K} (hs : s ∈ S) (hu : IsUnitIn R s) :
    (1 : K) ∈ spanIn R S := by
  have := Submodule.smul_mem (Submodule.span R S) (⟨s⁻¹, hu.2.2⟩ : R) (Submodule.subset_span hs)
  rw [Subalgebra.smul_def] at this
  show (1 : K) ∈ Submodule.span R S
  convert this using 1
  exact (inv_mul_cancel₀ hu.2.1).symm

end Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.IdealNormsSeparateTube
