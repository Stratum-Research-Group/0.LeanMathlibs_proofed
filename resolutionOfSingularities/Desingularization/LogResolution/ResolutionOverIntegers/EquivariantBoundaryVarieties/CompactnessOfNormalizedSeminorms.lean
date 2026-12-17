import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.BoundedNonarchAbsValue
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealNormsSeparatePoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k : Type u} [CommRing k] {K : Type u} [Field K] [Algebra k K] [FaithfulSMul k K] {A : Subalgebra k K}

noncomputable def evalOrZero (v : A → ℝ) (t : K) : ℝ := by
  classical
  exact if h : t ∈ A then v ⟨t, h⟩ else 0

theorem evalOrZero_of_mem (v : A → ℝ) {t : K} (ht : t ∈ A) : evalOrZero v t = v ⟨t, ht⟩ := by
  unfold evalOrZero; rw [dif_pos ht]

theorem continuous_evalOrZero (t : K) : Continuous fun v : A → ℝ => evalOrZero v t := by
  unfold evalOrZero; split_ifs
  · exact continuous_apply _
  · exact continuous_const

theorem isClosed_setOf_isBoundedNonarchAbsValue : IsClosed {v : A → ℝ | IsBoundedNonarchAbsValue v} := by
  have e : {v : A → ℝ | IsBoundedNonarchAbsValue v} = {v | v 1 = 1} ∩ {v | v 0 = 0} ∩ (⋂ a, ⋂ b, {v | v (a * b) = v a * v b}) ∩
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

def NormalizedSeminorms (A : Subalgebra k K) (S : Set K) : Set (A → ℝ) :=
  {v | IsBoundedNonarchAbsValue v ∧ (∀ s ∈ S, evalOrZero v s ≤ Real.exp (-1)) ∧ ∃ s ∈ S, evalOrZero v s = Real.exp (-1)}

theorem isCompact_normalizedSeminorms {S : Set K} (hS : S.Finite) : IsCompact (NormalizedSeminorms A S) := by
  have e : NormalizedSeminorms A S = {v : A → ℝ | IsBoundedNonarchAbsValue v} ∩ (⋂ s ∈ S, {v | evalOrZero v s ≤ Real.exp (-1)}) ∩
      (⋃ s ∈ S, {v | evalOrZero v s = Real.exp (-1)}) := by
    ext v
    simp only [NormalizedSeminorms, Set.mem_inter_iff, Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
    constructor
    · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, h3⟩
  have hc : IsClosed (NormalizedSeminorms A S) := by
    rw [e]
    exact (isClosed_setOf_isBoundedNonarchAbsValue.inter (isClosed_biInter fun s _ => isClosed_le (continuous_evalOrZero s) continuous_const)).inter
      (hS.isClosed_biUnion fun s _ => isClosed_eq (continuous_evalOrZero s) continuous_const)
  refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset hc ?_
  intro v hv a _
  exact ⟨hv.1.nonneg a, hv.1.le_one a⟩

theorem toPoint_toFun_eq_evalOrZero {v : A → ℝ} (hv : IsBoundedNonarchAbsValue v) {t : K} (ht : t ∈ A) : (toPoint hv).v t = evalOrZero v t := by
  rw [evalOrZero_of_mem v ht]; exact toPoint_toFun_coe hv ⟨t, ht⟩

theorem exists_toPoint_isCentredAt (hp : ValuativePointProperties k) {v : A → ℝ} (hv : IsBoundedNonarchAbsValue v) : ∃ R ∈ spec A, (toPoint hv).IsCentredAt R :=
  hp.cen_ex (le_localizationAt A _) fun f hf => by rw [toPoint_toFun_eq_evalOrZero hv hf, evalOrZero_of_mem v hf]; exact hv.le_one _

theorem exists_mem_idealNorm_eq_and_toFun_le_idealNorm (hp : ValuativePointProperties k) {X W : PointSpace k K} {J : IdealSheaf k K} (hXv : IsNormalVariety X) (hWv : IsNormalVariety W)
    (hOver : LiesOver W X) (hJ : IsCoherentIdeal X J) (hAW : spec A ⊆ W) {T : Set K} (hT : T.Finite) (hTA : T ⊆ A)
    (hTne : T.Nonempty) (hTe : ∀ R ∈ spec A, pullback X J R = spanIn R T) {u : LocalSeminorm k K} {R'}
    (hR' : R' ∈ spec A) (cu : u.IsCentredAt R') :
    (∃ g ∈ T, idealNorm X J u = u.v g) ∧ ∀ t ∈ T, u.v t ≤ idealNorm X J u := by
  rw [← hp.norm_pull hXv hWv hOver hJ ⟨R', hAW hR', cu⟩]
  obtain ⟨h1, h2⟩ := hp.norm (J := pullback X J) hWv (hAW hR') cu hT hTne (hTA.trans (le_of_mem_spec hR'))
    (hTe R' hR')
  exact ⟨h1, fun t ht => h2 t (by rw [hTe R' hR']; exact Submodule.subset_span ht)⟩

theorem exists_finite_pullback_eq_spanIn (hv : VarietyProperties k) (hi : IdealSheafProperties k) {X W : PointSpace k K} {J : IdealSheaf k K} (hXv : IsNormalVariety X)
    (hWv : IsNormalVariety W) (hOver : LiesOver W X) (hJ : IsCoherentIdeal X J) (hA : IsNormalAffineChart A) (hAW : spec A ⊆ W) :
    ∃ T : Set K, T.Finite ∧ T ⊆ A ∧ T.Nonempty ∧ ∀ R ∈ spec A, pullback X J R = spanIn R T := by
  have hWW : IsOpenSubspace W W := ⟨subset_rfl, fun R hR => hv.pt hWv hR⟩
  obtain ⟨T, hT, hTA, ⟨f, hf, -⟩, hTe⟩ := (hi.pull_idl hXv hWW hOver hJ).1 A hA hAW
  exact ⟨T, hT, hTA, ⟨f, hf⟩, hTe⟩

theorem one_mem_spanIn_of_isUnitIn {R : Subalgebra k K} {S : Set K} {s : K} (hs : s ∈ S) (hu : IsUnitIn R s) :
    (1 : K) ∈ spanIn R S := by
  have := Submodule.smul_mem (Submodule.span R S) (⟨s⁻¹, hu.2.2⟩ : R) (Submodule.subset_span hs)
  rw [Subalgebra.smul_def] at this
  show (1 : K) ∈ Submodule.span R S
  convert this using 1
  exact (inv_mul_cancel₀ hu.2.1).symm

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealNormsSeparatePoints
