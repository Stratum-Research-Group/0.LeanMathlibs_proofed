import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.CoherentHulls
import Desingularization.WeakFactorization.MonomialTowers.MonomialDecompositions
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.TowerComposition
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def trivialTower (X : _root_.Desingularization.LogRegularModels.Model k K) (π : _root_.Desingularization.LogRegularModels.IdealSheaf k K) : BlowupTower X π where
  length := 0
  spaces := fun _ => X
  divisors := fun _ => π
  centers := fun i => i.elim0
  space_zero := rfl
  divisor_zero := rfl
  blowup := fun i => i.elim0
  boundary := fun i => i.elim0
  permissible := fun i => i.elim0

private theorem le_of_dom_aux {S R : Subalgebra k K} (d : LogRegularModels.Dominates S R) : R ≤ S := by
  unfold LogRegularModels.Dominates at d
  exact d.1

private theorem spanIn_mono_aux (R : Subalgebra k K) {A B : Set K} (h : A ⊆ B) :
    LogRegularModels.spanIn R A ⊆ LogRegularModels.spanIn R B :=
  SetLike.coe_subset_coe.mpr (Submodule.span_mono h)

private theorem subset_spanIn_aux (R : Subalgebra k K) (A : Set K) : A ⊆ LogRegularModels.spanIn R A :=
  fun _ h => Submodule.subset_span h

private theorem spanIn_spanIn_of_le_aux {R S : Subalgebra k K} (h : R ≤ S) (T : Set K) :
    LogRegularModels.spanIn S (LogRegularModels.spanIn R T) = LogRegularModels.spanIn S T := by
  unfold LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    intro x hx
    change x ∈ Submodule.span R T at hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul r a _ ha =>
      have hr : r • a = (⟨(r : K), h r.2⟩ : S) • a := rfl
      rw [hr]
      exact Submodule.smul_mem _ _ ha
  · exact Submodule.span_mono Submodule.subset_span

theorem spanIn_iUnion_spanIn (R : Subalgebra k K) {ι : Type*} (A : ι → Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R (⋃ t, _root_.Desingularization.LogRegularModels.spanIn R (A t)) = _root_.Desingularization.LogRegularModels.spanIn R (⋃ t, A t) := by
  unfold LogRegularModels.spanIn
  congr 1
  apply le_antisymm
  · rw [Submodule.span_le]
    refine Set.iUnion_subset fun t => ?_
    exact SetLike.coe_subset_coe.mpr (Submodule.span_mono (Set.subset_iUnion A t))
  · exact Submodule.span_mono (Set.iUnion_mono fun t => Submodule.subset_span)

end

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

private theorem tower_points_aux {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : BlowupTower X π)
    (hX : ∀ R ∈ X, IsLocalSubalgebra R) :
    ∀ i : Fin (T.length + 1), ∀ R ∈ T.spaces i, IsLocalSubalgebra R ∧ ∃ R0 ∈ X, _root_.Desingularization.LogRegularModels.Dominates R R0 := by
  intro i
  induction i using Fin.induction with
  | zero =>
    intro R hR
    rw [T.space_zero] at hR
    exact ⟨hX R hR, R, hR, dominates_refl R⟩
  | succ i ih =>
    intro R hR
    rw [T.blowup i] at hR
    obtain ⟨hl, R1, hR1, hd⟩ := isLocal_and_dominates_of_mem_normalizedBlowup hR
    obtain ⟨-, R0, hR0, hd0⟩ := ih R1 hR1
    exact ⟨hl, R0, hR0, dominates_trans hd hd0⟩

theorem tower_points_local_and_dominate {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) (T : BlowupTower X π) :
    ∀ i : Fin (T.length + 1), ∀ R ∈ T.spaces i, Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R ∧ ∃ R0 ∈ X, _root_.Desingularization.LogRegularModels.Dominates R R0 := by
  exact tower_points_aux T (fun R hR => isLocal_of_mem hX hR)

private theorem pullback_eq_spanIn_of_dominates_aux {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K) {R0 S : Subalgebra k K} (hR0 : R0 ∈ X)
    (hS : IsLocalSubalgebra S) (d : _root_.Desingularization.LogRegularModels.Dominates S R0) :
    _root_.Desingularization.LogRegularModels.pullback X J S = _root_.Desingularization.LogRegularModels.spanIn S (J R0) := by
  show _root_.Desingularization.LogRegularModels.spanIn S
      {f | ∃ R ∈ X, _root_.Desingularization.LogRegularModels.Dominates S R ∧ f ∈ J R} = _
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    rwa [eq_of_dominates_both hX hR0 hR hS d hd]
  · intro hf
    exact ⟨R0, hR0, d, hf⟩

private theorem pullback_congr_aux {W : _root_.Desingularization.LogRegularModels.Model k K} {I I' : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (h : ∀ R ∈ W, I R = I' R) (S : Subalgebra k K) :
    _root_.Desingularization.LogRegularModels.pullback W I S = _root_.Desingularization.LogRegularModels.pullback W I' S := by
  show _root_.Desingularization.LogRegularModels.spanIn S
      {f | ∃ R ∈ W, _root_.Desingularization.LogRegularModels.Dominates S R ∧ f ∈ I R} =
    _root_.Desingularization.LogRegularModels.spanIn S
      {f | ∃ R ∈ W, _root_.Desingularization.LogRegularModels.Dominates S R ∧ f ∈ I' R}
  congr 1
  ext f
  constructor
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, h R hR ▸ hf⟩
  · rintro ⟨R, hR, hd, hf⟩
    exact ⟨R, hR, hd, (h R hR).symm ▸ hf⟩

private theorem isPrincipalAt_pullback_aux {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R0 S : Subalgebra k K} (hR0 : R0 ∈ X)
    (hS : IsLocalSubalgebra S) (d : _root_.Desingularization.LogRegularModels.Dominates S R0) (h : IsPrincipalAt J R0) :
    IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X J) S := by
  unfold IsPrincipalAt at h ⊢
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  rw [pullback_eq_spanIn_of_dominates_aux hX J hR0 hS d, hg, spanIn_spanIn_of_le_aux (le_of_dom_aux d)]

private theorem isMonomialIdeal_pullback_aux {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    {π D J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R0 S : Subalgebra k K} (hR0 : R0 ∈ X)
    (hS : IsLocalSubalgebra S) (d : _root_.Desingularization.LogRegularModels.Dominates S R0)
    (hm : _root_.Desingularization.LogRegularModels.IsMonomialIdeal π J R0)
    (hsub : _root_.Desingularization.LogRegularModels.monomials π R0 ⊆ _root_.Desingularization.LogRegularModels.monomials D S) :
    _root_.Desingularization.LogRegularModels.IsMonomialIdeal D (_root_.Desingularization.LogRegularModels.pullback X J) S := by
  unfold _root_.Desingularization.LogRegularModels.IsMonomialIdeal at hm ⊢
  rw [pullback_eq_spanIn_of_dominates_aux hX J hR0 hS d]
  apply Set.Subset.antisymm
  · calc _root_.Desingularization.LogRegularModels.spanIn S (J R0)
        = _root_.Desingularization.LogRegularModels.spanIn S
            (_root_.Desingularization.LogRegularModels.spanIn R0 (J R0 ∩ _root_.Desingularization.LogRegularModels.monomials π R0)) :=
          congrArg _ hm
      _ = _root_.Desingularization.LogRegularModels.spanIn S (J R0 ∩ _root_.Desingularization.LogRegularModels.monomials π R0) :=
          spanIn_spanIn_of_le_aux (le_of_dom_aux d) _
      _ ⊆ _root_.Desingularization.LogRegularModels.spanIn S (_root_.Desingularization.LogRegularModels.spanIn S (J R0) ∩ _root_.Desingularization.LogRegularModels.monomials D S) :=
          spanIn_mono_aux S fun f hf => ⟨subset_spanIn_aux S (J R0) hf.1, hsub hf.2⟩
  · calc _ ⊆ _root_.Desingularization.LogRegularModels.spanIn S (_root_.Desingularization.LogRegularModels.spanIn S (J R0)) :=
          spanIn_mono_aux S Set.inter_subset_left
      _ = _ := spanIn_spanIn_of_le_aux le_rfl _

theorem isPrincipalAt_of_dominates {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R0 R1 R' : Subalgebra k K} (hR0 : R0 ∈ X)
    (l1 : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R1) (l' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') (d1 : _root_.Desingularization.LogRegularModels.Dominates R1 R0) (d' : _root_.Desingularization.LogRegularModels.Dominates R' R1)
    (h : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X J) R1) : Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X J) R' := by
  unfold IsPrincipalAt at h ⊢
  obtain ⟨g, hg⟩ := h
  refine ⟨g, ?_⟩
  have d'0 := dominates_trans d' d1
  rw [pullback_eq_spanIn_of_dominates_aux hX J hR0 l1 d1] at hg
  rw [pullback_eq_spanIn_of_dominates_aux hX J hR0 l' d'0, ← spanIn_spanIn_of_le_aux (le_of_dom_aux d') (J R0), hg,
    spanIn_spanIn_of_le_aux (le_of_dom_aux d')]

theorem sumIdeal_pullback_eq {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {m : ℕ} (J : Fin m → _root_.Desingularization.LogRegularModels.IdealSheaf k K) {R0 R' : Subalgebra k K}
    (hR0 : R0 ∈ X) (l' : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R') (d : _root_.Desingularization.LogRegularModels.Dominates R' R0) :
    sumIdeal (fun t => _root_.Desingularization.LogRegularModels.pullback X (J t)) R' = _root_.Desingularization.LogRegularModels.pullback X (sumIdeal J) R' := by
  have h1 : ∀ t, _root_.Desingularization.LogRegularModels.pullback X (J t) R' =
      _root_.Desingularization.LogRegularModels.spanIn R' (J t R0) :=
    fun t => pullback_eq_spanIn_of_dominates_aux hX (J t) hR0 l' d
  rw [pullback_eq_spanIn_of_dominates_aux hX (sumIdeal J) hR0 l' d]
  simp only [sumIdeal, h1]
  exact (spanIn_iUnion_spanIn R' (fun t => J t R0)).trans (spanIn_spanIn_of_le_aux (le_of_dom_aux d) _).symm

theorem exists_tower_principalizing_families (hP : PermissibleBlowup k) (hL : LogMonomialPersists k) (hCC : CoordinateChart' k) (hMS : MonomialSum k)
    (hTC : TowerConcatenation k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (hX : SncSpace X π) (hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II) (hLM : IsLogMonomial π II X)
    {N : ℕ} {m : Fin N → ℕ} (J : (α : Fin N) → Fin (m α) → _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    (hJ : ∀ α t, _root_.Desingularization.LogRegularModels.IsCoherentIdeal X (J α t) ∧ ∀ R ∈ X, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (J α t) R ∧ _root_.Desingularization.LogRegularModels.IsMonomialIdeal π (J α t) R) :
    ∀ n : ℕ, ∃ T : BlowupTower X π, T.ConditionAlpha ∧
      (∀ i : Fin T.length, Desingularization.LogResolution.RegularSystemMonomials.OneMemOfOneMem (T.spaces i.castSucc) (T.divisors i.castSucc) (T.centers i)) ∧
      ∀ α : Fin N, α.val < n → ∀ R ∈ T.last, Desingularization.SemistableReduction.BallPresentations.IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X (sumIdeal (J α))) R := by
  have hXv : _root_.Desingularization.LogRegularModels.IsNormalVariety X := hX.is_variety
  have hXl : ∀ R ∈ X, IsLocalSubalgebra R := fun R hR => isLocal_of_mem hXv hR
  intro n
  induction n with
  | zero =>
    refine ⟨trivialTower X π, ?_, ?_, ?_⟩
    · intro i
      exact i.elim0
    · intro i
      exact i.elim0
    · intro α h
      exact absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    obtain ⟨T, hTA, hTO, hTP⟩ := ih
    by_cases hn : n < N
    swap
    · refine ⟨T, hTA, hTO, fun α hα => hTP α ?_⟩
      have := α.isLt
      omega
    obtain ⟨α₀, hα₀⟩ : ∃ a : Fin N, a.val = n := ⟨⟨n, hn⟩, rfl⟩
    have hpts := tower_points_aux T hXl
    obtain ⟨hSlast, hLies, -⟩ :=
      tower_steps_snc_over_logMonomial hP hL T hX hII hLM (coordinated_of_alpha T hTA) (Fin.last T.length)
    have hSL : SncSpace T.last T.lastDivisor := hSlast
    have hcoh : ∀ t, _root_.Desingularization.LogRegularModels.IsCoherentIdeal T.last
        (_root_.Desingularization.LogRegularModels.pullback X (J α₀ t)) := fun t =>
      ((ChartProperties.idealSheafAxioms k).pull_idl hXv (isOpenSubspace_self hSL.is_variety) hLies
        (hJ α₀ t).1).1
    have hprm : ∀ t, ∀ R ∈ T.last,
        IsPrincipalAt (_root_.Desingularization.LogRegularModels.pullback X (J α₀ t)) R ∧
          _root_.Desingularization.LogRegularModels.IsMonomialIdeal T.lastDivisor
            (_root_.Desingularization.LogRegularModels.pullback X (J α₀ t)) R := by
      intro t R hR
      obtain ⟨hl, R0, hR0, hd⟩ := hpts (Fin.last _) R hR
      refine ⟨isPrincipalAt_pullback_aux hXv hR0 hl hd ((hJ α₀ t).2 R0 hR0).1, ?_⟩
      exact isMonomialIdeal_pullback_aux hXv hR0 hl hd ((hJ α₀ t).2 R0 hR0).2
        (monomials_subset_along_tower hP hL hCC T hX hII hLM hTA (Fin.last _) R hR R0 hR0 hd)
    obtain ⟨T', hT'A, hT'O, hT'P⟩ :=
      hMS K T.last T.lastDivisor (m α₀) (fun t => _root_.Desingularization.LogRegularModels.pullback X (J α₀ t))
        hSL hcoh hprm
    obtain ⟨T'', hlast, -, hsteps, hpb⟩ := hTC K X π T T' hX
    refine ⟨T'', ?_, ?_, ?_⟩
    · intro i R hR h1
      rcases hsteps i with ⟨j, hs, hd, hc⟩ | ⟨j, hs, hd, hc⟩
      · rw [hs] at hR
        rw [hc] at h1 ⊢
        rw [hd]
        exact hTA j R hR h1
      · rw [hs] at hR
        rw [hc] at h1 ⊢
        rw [hd]
        exact hT'A j R hR h1
    · intro i
      rcases hsteps i with ⟨j, hs, hd, hc⟩ | ⟨j, hs, hd, hc⟩
      · rw [hs, hd, hc]
        exact hTO j
      · rw [hs, hd, hc]
        exact hT'O j
    · intro α hα R hR
      rw [hlast] at hR
      have hpts' := tower_points_aux T' (fun R1 hR1 => (hpts (Fin.last _) R1 hR1).1)
      obtain ⟨hl', R1, hR1, d'⟩ := hpts' (Fin.last _) R hR
      obtain ⟨hl1, R0, hR0, d1⟩ := hpts (Fin.last _) R1 hR1
      by_cases hαn : α.val < n
      · exact isPrincipalAt_of_dominates hXv hR0 hl1 hl' d1 d' (hTP α hαn R1 hR1)
      · have hαe : α = α₀ := Fin.ext (by omega)
        subst hαe
        have hagree : ∀ S ∈ T.last,
            sumIdeal (fun t => _root_.Desingularization.LogRegularModels.pullback X (J α t)) S =
              _root_.Desingularization.LogRegularModels.pullback X (sumIdeal (J α)) S := by
          intro S hS
          obtain ⟨hlS, S0, hS0, dS⟩ := hpts (Fin.last _) S hS
          exact sumIdeal_pullback_eq hXv (J α) hS0 hlS dS
        have E := (pullback_congr_aux hagree R).trans (hpb (sumIdeal (J α)) (Fin.last _) R hR)
        have key := (hT'P R hR).1
        unfold IsPrincipalAt at key ⊢
        rwa [E] at key

theorem exists_tower_principalizing_monomialHull (hMG : MonomialIdealDecomposition k) (hP : PermissibleBlowup k) (hCC : CoordinateChart' k) (hMS : MonomialSum k)
    (hL : LogMonomialPersists k) (hTC : TowerConcatenation k) : LogPrincipalMonomial k := by
  intro K _ _ X π II hX hII hLM
  obtain ⟨N, m, J, hJ, hcov⟩ := hMG K X π (monomialHull π II) X hX Set.Subset.rfl
    (isCoherentIdeal_monomialHull hX hII) (fun R hR => isMonomialIdeal_monomialHull hX hLM hR)
  obtain ⟨T, hA, hO, hPr⟩ := exists_tower_principalizing_families hP hL hCC hMS hTC hX hII hLM J hJ N
  refine ⟨T, hA, hO, fun R hR => ?_⟩
  have hXv : _root_.Desingularization.LogRegularModels.IsNormalVariety X := hX.is_variety
  obtain ⟨hl, R0, hR0, d⟩ := tower_points_local_and_dominate hXv T (Fin.last _) R hR
  obtain ⟨α, hα⟩ := hcov R0 hR0
  have h1 : monomialHull T.lastDivisor (_root_.Desingularization.LogRegularModels.pullback X II) R =
      _root_.Desingularization.LogRegularModels.spanIn R (monomialHull π II R0) :=
    monomialHull_along_tower hP hL hCC T hX hII hLM hA (Fin.last _) R hR R0 hR0 d
  have h2 := hPr α α.2 R hR
  unfold IsPrincipalAt at h2 ⊢
  rw [pullback_eq_spanIn_of_dominates_aux hXv _ hR0 hl d, ← hα] at h2
  rw [h1]
  exact h2

end Desingularization.WeakFactorization.MonomialTowers.TowerComposition
