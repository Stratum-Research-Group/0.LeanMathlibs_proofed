import Desingularization.WeakFactorization.MonomialTowers.TowerComposition.PermissibleBlowupPullback
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.MonomialTowers.TowerComposition
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

universe u

variable {k : Type u} [Field k] [Desingularization.PerfectBaseField k]
variable {K : Type u} [Field K] [Algebra k K]

private theorem exists_valuation_subalgebra_dominating {S : Subalgebra k K}
    (hS : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S) :
    ∃ O : Subalgebra k K, (∀ x : K, x ∈ O ∨ x⁻¹ ∈ O) ∧ _root_.Desingularization.LogRegularModels.Dominates O S := by
  have key : ∀ b : S.toSubring, _root_.Desingularization.LogRegularModels.IsUnitIn S (b : K) → IsUnit b := by
    intro b hb
    obtain ⟨-, hb0, hbinv⟩ := hb
    exact isUnit_iff_exists_inv.mpr ⟨⟨(b : K)⁻¹, hbinv⟩, Subtype.ext (mul_inv_cancel₀ hb0)⟩
  have hloc : IsLocalRing S.toSubring := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    rcases hS (a : K) a.2 with h | h
    · exact Or.inl (key a h)
    · refine Or.inr (key (1 - a) ?_)
      push_cast
      exact h
  let A : LocalSubring K := ⟨S.toSubring⟩
  obtain ⟨B, hB⟩ := A.exists_le_valuationSubring
  obtain ⟨hle, hlocal⟩ := LocalSubring.le_def.mp hB
  let O : Subalgebra k K :=
    { B.toSubring.toSubsemiring with algebraMap_mem' := fun r => hle (S.algebraMap_mem r) }
  refine ⟨O, fun x => B.mem_or_inv_mem x, ?_⟩
  unfold _root_.Desingularization.LogRegularModels.Dominates
  refine ⟨fun x hx => hle hx, ?_⟩
  intro f hf
  obtain ⟨hfS, hfnu⟩ := hf
  refine ⟨hle hfS, ?_⟩
  rintro ⟨-, hf0, hfinv⟩
  apply hfnu
  have hu : IsUnit (Subring.inclusion hle ⟨f, hfS⟩) :=
    isUnit_iff_exists_inv.mpr ⟨⟨f⁻¹, hfinv⟩, Subtype.ext (mul_inv_cancel₀ hf0)⟩
  obtain ⟨v, hv⟩ := (hlocal.map_nonunit _ hu).exists_right_inv
  have hv' : f * (v : K) = 1 := congrArg Subtype.val hv
  refine ⟨hfS, hf0, ?_⟩
  rw [← eq_inv_of_mul_eq_one_right hv']
  exact v.2

theorem eq_of_dominates_both {X : _root_.Desingularization.LogRegularModels.Model k K} (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X) {R0 R1 S : Subalgebra k K} (h0 : R0 ∈ X) (h1 : R1 ∈ X)
    (hS : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra S) (d0 : _root_.Desingularization.LogRegularModels.Dominates S R0) (d1 : _root_.Desingularization.LogRegularModels.Dominates S R1) : R0 = R1 := by
  obtain ⟨O, hO, hOS⟩ := exists_valuation_subalgebra_dominating hS
  obtain ⟨-, hsep⟩ := hX
  exact hsep R0 h0 R1 h1 O hO (dominates_trans hOS d0) (dominates_trans hOS d1)

private theorem exists_dominated_of_mem_succ {X : _root_.Desingularization.LogRegularModels.Model k K} {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (T : BlowupTower X π) (hX : _root_.Desingularization.LogRegularModels.IsNormalVariety X)
    (hlie : ∀ i, Desingularization.SemistableReduction.BirationalAlgebra.LiesOver (T.spaces i) X) (i : Fin T.length)
    {R' R0 : Subalgebra k K} (hR' : R' ∈ T.spaces i.succ) (hR0 : R0 ∈ X) (hd : _root_.Desingularization.LogRegularModels.Dominates R' R0) :
    ∃ R ∈ T.spaces i.castSucc, _root_.Desingularization.LogRegularModels.Dominates R' R ∧ _root_.Desingularization.LogRegularModels.Dominates R R0 := by
  rw [T.blowup i] at hR'
  obtain ⟨hloc, R, hR, hR'R⟩ := isLocal_and_dominates_of_mem_normalizedBlowup hR'
  obtain ⟨R1, hR1, hRR1⟩ := hlie i.castSucc R hR
  have h := eq_of_dominates_both hX hR1 hR0 hloc (dominates_trans hR'R hRR1) hd
  subst h
  exact ⟨R, hR, hR'R, hRR1⟩

theorem monomials_subset_along_tower (hP : PermissibleBlowup k) (hL : LogMonomialPersists k) (hCC : CoordinateChart' k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (T : BlowupTower X π) (hX : SncSpace X π) (hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II) (hLM : IsLogMonomial π II X) (hA : T.ConditionAlpha) :
    ∀ i : Fin (T.length + 1), ∀ R' ∈ T.spaces i, ∀ R0 ∈ X, _root_.Desingularization.LogRegularModels.Dominates R' R0 → _root_.Desingularization.LogRegularModels.monomials π R0 ⊆ _root_.Desingularization.LogRegularModels.monomials (T.divisors i) R' := by
  have hst := tower_steps_snc_over_logMonomial hP hL T hX hII hLM (coordinated_of_alpha T hA)
  have hXn : _root_.Desingularization.LogRegularModels.IsNormalVariety X := hX.is_variety
  intro i
  induction i using Fin.induction with
  | zero =>
    intro R' hR' R0 hR0 hd
    rw [T.space_zero] at hR'
    have h := eq_of_dominates_both hXn hR' hR0 (isLocal_of_mem hXn hR') (dominates_refl R') hd
    subst h
    rw [T.divisor_zero]
  | succ i ih =>
    intro R' hR' R0 hR0 hd m hm
    obtain ⟨R, hR, hR'R, hRR0⟩ := exists_dominated_of_mem_succ T hXn (fun j => (hst j).2.1) i hR' hR0 hd
    have hR'b : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (T.spaces i.castSucc) (T.centers i) := T.blowup i ▸ hR'
    rw [T.boundary i]
    exact mem_monomials_pullback_of_permissible_blowup hP hCC (hst i.castSucc).1 (T.permissible i) (hA i) hR hR'b hR'R
      (ih R hR R0 hR0 hRR0 hm)

private theorem spanIn_mono_ring {R R' : Subalgebra k K} (h : R ≤ R') (G : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R G ⊆ _root_.Desingularization.LogRegularModels.spanIn R' G := by
  unfold _root_.Desingularization.LogRegularModels.spanIn
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span hy
  | zero => exact Submodule.zero_mem _
  | add y z _ _ hy hz => exact Submodule.add_mem _ hy hz
  | smul r y _ hy =>
    have e : r • y = (⟨(r : K), h r.2⟩ : R') • y := rfl
    rw [e]
    exact Submodule.smul_mem _ _ hy

private theorem spanIn_spanIn_of_le {R R' : Subalgebra k K} (h : R ≤ R') (G : Set K) :
    _root_.Desingularization.LogRegularModels.spanIn R' (_root_.Desingularization.LogRegularModels.spanIn R G) =
      _root_.Desingularization.LogRegularModels.spanIn R' G := by
  have h1 := spanIn_mono_ring h G
  have h2 : G ⊆ _root_.Desingularization.LogRegularModels.spanIn R G := by
    unfold _root_.Desingularization.LogRegularModels.spanIn
    exact Submodule.subset_span
  unfold _root_.Desingularization.LogRegularModels.spanIn at h1 h2 ⊢
  exact Set.Subset.antisymm (SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr h1))
    (SetLike.coe_subset_coe.mpr (Submodule.span_mono h2))

private theorem spanIn_monomialHull_self {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} :
    _root_.Desingularization.LogRegularModels.spanIn R (monomialHull π II R) = monomialHull π II R := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    have hmem : ∀ S ∈ {S | S ⊆ _root_.Desingularization.LogRegularModels.monomials π R ∧
        II R ⊆ _root_.Desingularization.LogRegularModels.spanIn R S},
        x ∈ _root_.Desingularization.LogRegularModels.spanIn R S := by
      intro S hS
      have hM : monomialHull π II R ⊆ _root_.Desingularization.LogRegularModels.spanIn R S := by
        unfold monomialHull
        exact Set.biInter_subset_of_mem hS
      unfold _root_.Desingularization.LogRegularModels.spanIn at hx hM ⊢
      exact Submodule.span_le.mpr hM hx
    unfold monomialHull
    exact Set.mem_iInter₂.mpr hmem
  · unfold _root_.Desingularization.LogRegularModels.spanIn
    exact Submodule.subset_span

private theorem monomialHull_of_eq_spanIn {π II J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K}
    (h : J R = _root_.Desingularization.LogRegularModels.spanIn R (II R)) : monomialHull π J R = monomialHull π II R := by
  have key : ∀ S : Set K, _root_.Desingularization.LogRegularModels.spanIn R (II R) ⊆ _root_.Desingularization.LogRegularModels.spanIn R S ↔
      II R ⊆ _root_.Desingularization.LogRegularModels.spanIn R S := by
    intro S
    unfold _root_.Desingularization.LogRegularModels.spanIn
    exact ⟨fun h' => Submodule.subset_span.trans h', fun h' => SetLike.coe_subset_coe.mpr (Submodule.span_le.mpr h')⟩
  unfold monomialHull
  rw [h]
  simp only [key]

private theorem pullback_eq_spanIn_of_dominates {Y : _root_.Desingularization.LogRegularModels.Model k K}
    (hY : _root_.Desingularization.LogRegularModels.IsNormalVariety Y) (J : _root_.Desingularization.LogRegularModels.IdealSheaf k K)
    {R R0 : Subalgebra k K} (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R) (hR0 : R0 ∈ Y)
    (hd : _root_.Desingularization.LogRegularModels.Dominates R R0) :
    _root_.Desingularization.LogRegularModels.pullback Y J R = _root_.Desingularization.LogRegularModels.spanIn R (J R0) := by
  unfold _root_.Desingularization.LogRegularModels.pullback
  congr 1
  ext f
  constructor
  · rintro ⟨R1, hR1, hd1, hf⟩
    rwa [eq_of_dominates_both hY hR1 hR0 hR hd1 hd] at hf
  · intro hf
    exact ⟨R0, hR0, hd, hf⟩

theorem monomialHull_along_tower (hP : PermissibleBlowup k) (hL : LogMonomialPersists k) (hCC : CoordinateChart' k) {X : _root_.Desingularization.LogRegularModels.Model k K} {π II : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    (T : BlowupTower X π) (hX : SncSpace X π) (hII : _root_.Desingularization.LogRegularModels.IsCoherentIdeal X II) (hLM : IsLogMonomial π II X) (hA : T.ConditionAlpha) :
    ∀ i : Fin (T.length + 1), ∀ R' ∈ T.spaces i, ∀ R0 ∈ X, _root_.Desingularization.LogRegularModels.Dominates R' R0 →
      monomialHull (T.divisors i) (_root_.Desingularization.LogRegularModels.pullback X II) R' = _root_.Desingularization.LogRegularModels.spanIn R' (monomialHull π II R0) := by
  have hst := tower_steps_snc_over_logMonomial hP hL T hX hII hLM (coordinated_of_alpha T hA)
  have hXn : _root_.Desingularization.LogRegularModels.IsNormalVariety X := hX.is_variety
  have hcoh : ∀ j, _root_.Desingularization.LogRegularModels.IsCoherentIdeal (T.spaces j) (_root_.Desingularization.LogRegularModels.pullback X II) :=
    fun j => ((ChartProperties.idealSheafAxioms k).pull_idl hXn (isOpenSubspace_self (hst j).1.is_variety) (hst j).2.1 hII).1
  intro i
  induction i using Fin.induction with
  | zero =>
    intro R' hR' R0 hR0 hd
    rw [T.space_zero] at hR'
    have hloc := isLocal_of_mem hXn hR'
    have h := eq_of_dominates_both hXn hR' hR0 hloc (dominates_refl R') hd
    subst h
    rw [T.divisor_zero, monomialHull_of_eq_spanIn (pullback_eq_spanIn_of_dominates hXn II hloc hR' (dominates_refl R')),
      spanIn_monomialHull_self]
  | succ i ih =>
    intro R' hR' R0 hR0 hd
    obtain ⟨R, hR, hR'R, hRR0⟩ := exists_dominated_of_mem_succ T hXn (fun j => (hst j).2.1) i hR' hR0 hd
    have hR'b : R' ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup (T.spaces i.castSucc) (T.centers i) := T.blowup i ▸ hR'
    have hloc' := (isLocal_and_dominates_of_mem_normalizedBlowup hR'b).1
    have hWn := (hst i.castSucc).1.is_variety
    have hle : R ≤ R' := by
      obtain ⟨h1, -⟩ := hR'R
      exact h1
    have key := monomialHull_pullback_eq_span hP hCC (hst i.castSucc).1 (T.permissible i) (hcoh i.castSucc)
      (hst i.castSucc).2.2 (hA i) hR hR'b hR'R
    have hpb : _root_.Desingularization.LogRegularModels.pullback (T.spaces i.castSucc) (_root_.Desingularization.LogRegularModels.pullback X II) R' =
        _root_.Desingularization.LogRegularModels.pullback X II R' := by
      rw [pullback_eq_spanIn_of_dominates hWn _ hloc' hR hR'R,
        pullback_eq_spanIn_of_dominates hXn _ (isLocal_of_mem hWn hR) hR0 hRR0,
        pullback_eq_spanIn_of_dominates hXn _ hloc' hR0 hd, spanIn_spanIn_of_le hle]
    rw [T.boundary i, ← monomialHull_congr hpb, key, ih R hR R0 hR0 hRR0, spanIn_spanIn_of_le hle]

end Desingularization.WeakFactorization.MonomialTowers.TowerComposition
