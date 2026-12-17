import Desingularization.WeakFactorization.LogChartChanges.EtalePivotChart
import Desingularization.SemistableReduction.LogChartAlgebra.NormalizedBlowupChart
import Desingularization.Statements
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.GoodLocusPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LogChartLocalPropertiesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.SncOfEtaleLogChartSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.StatementDefinitionsSupplement
open scoped BigOperators
namespace Desingularization.WeakFactorization.LogChartChanges
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.LogResolution.RegularSystemMonomials Desingularization.SemistableReduction.Cubes
universe u

def HasBlowupChartCoordinates {k K : Type u} [Field k] [Field K] [Algebra k K] (R' : Subalgebra k K) (πT : Set K) {r c : ℕ}
    (e : Fin r → K) (y : Fin c → K) (S : Finset (Fin r)) (T : Finset (Fin c)) (g : K) : Prop :=
  ∃ (Cd' : _root_.Desingularization.LogRegularModels.LogCoordinates R' πT) (i₀ : Fin Cd'.r) (ζ : K)
    (fe : Fin r → Option (Fin Cd'.r)) (fy : Fin c → Option (Fin Cd'.r ⊕ Fin Cd'.c))
    (ue : Fin r → K) (uy : Fin c → K),
    Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord Cd' ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R' ζ ∧ g = ζ * ((Cd'.e i₀ : Kˣ) : K) ∧
    (∀ i, _root_.Desingularization.LogRegularModels.IsUnitIn R' (ue i)) ∧ (∀ t, _root_.Desingularization.LogRegularModels.IsUnitIn R' (uy t)) ∧
    (∀ i, e i = (if i ∈ S then g else 1) * ue i *
      (match fe i with | none => 1 | some i' => ((Cd'.e i' : Kˣ) : K))) ∧
    (∀ t, y t = (if t ∈ T then g else 1) * uy t *
      (match fy t with | none => 1 | some (Sum.inl i') => ((Cd'.e i' : Kˣ) : K) | some (Sum.inr t') => Cd'.y t')) ∧
    (∀ i, i ∉ S → fe i ≠ none) ∧ (∀ t i', fy t ≠ some (Sum.inl i')) ∧
    (∀ i' : Fin Cd'.r, i' = i₀ ∨ ∃ i, fe i = some i') ∧
    (∀ i, fe i ≠ some i₀) ∧ (∀ t, fy t ≠ some (Sum.inl i₀)) ∧
    (∀ i j, fe i = fe j → fe i ≠ none → i = j) ∧ (∀ t s, fy t = fy s → fy t ≠ none → t = s) ∧
    (∀ i t i', fe i = some i' → fy t ≠ some (Sum.inl i'))

theorem isUnitIn_one {k K : Type u} [Field k] [Field K] [Algebra k K] (R : Subalgebra k K) : _root_.Desingularization.LogRegularModels.IsUnitIn R (1 : K) := by
  unfold _root_.Desingularization.LogRegularModels.IsUnitIn
  exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem isUnitIn_of_not_mem_nonUnits {k K : Type u} [Field k] [Field K] [Algebra k K] {R : Subalgebra k K} {x : K}
    (hx : x ∈ R) (h : x ∉ _root_.Desingularization.LogRegularModels.nonUnits R) : _root_.Desingularization.LogRegularModels.IsUnitIn R x := by
  by_contra hu
  apply h
  unfold _root_.Desingularization.LogRegularModels.nonUnits
  exact ⟨hx, hu⟩

theorem coordinate_change_of_blowup_by_log_coordinate (k : Type u) [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    {A R R' : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}
    {W : Fin d → K} {a₀ : Fin r → ℤ} (hL : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π A e Q y W a₀) (hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ a i)
    (S : Finset (Fin r)) (T : Finset (Fin c)) (i0 : Fin r) (hi0 : i0 ∈ S)
    (he : ∀ i, (e i : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R) (hdom : _root_.Desingularization.LogRegularModels.Dominates R' R)
    (hR'D : R' ∈ _root_.Desingularization.LogRegularModels.spec (Desingularization.LogRegularModels.normalization (Algebra.adjoin k ((A : Set K) ∪ (fun f => f / (e i0 : K)) ''
          ((fun i => (e i : K)) '' (S : Set (Fin r)) ∪ y '' (T : Set (Fin c)))))))
    {πT : Set K} (hrad : _root_.Desingularization.LogRegularModels.radical R' πT = _root_.Desingularization.LogRegularModels.radical R' {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀}) :
    HasBlowupChartCoordinates R' πT (fun i => (e i : K)) y S T (e i0 : K) := by
  classical
  have hi0' : i0 ∉ S.erase i0 := by simp
  have hins : insert i0 (S.erase i0) = S := Finset.insert_erase hi0
  obtain ⟨Qn, hQn, hL', hmono⟩ := isEtaleLogChart_pivot k hL hQ i0 (S.erase i0) hi0' T
  rw [hins] at hL'
  set A' : Subalgebra k K := Algebra.adjoin k ((A : Set K) ∪ (fun f => f / (e i0 : K)) ''
    ((fun i => (e i : K)) '' (S : Set (Fin r)) ∪ y '' (T : Set (Fin c)))) with hA'
  set e' : Fin r → Kˣ := pivotCoordinates e i0 (S.erase i0) with he'def
  set y' : Fin c → K := fun t => if t ∈ T then y t / (e i0 : K) else y t with hy'def
  
  have hAff : _root_.Desingularization.LogRegularModels.IsAffineChart A' := by
    have h := hL'
    unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart at h
    exact h.1
  unfold _root_.Desingularization.LogRegularModels.IsAffineChart at hAff
  have hnorm : _root_.Desingularization.LogRegularModels.normalization A' = A' := by
    apply le_antisymm
    · unfold _root_.Desingularization.LogRegularModels.normalization
      exact Algebra.adjoin_le (fun x hx => hAff.2.2 x hx)
    · intro x hx
      unfold _root_.Desingularization.LogRegularModels.normalization
      apply Algebra.subset_adjoin
      have hint : IsIntegral A' (algebraMap A' K ⟨x, hx⟩) := isIntegral_algebraMap
      simpa using hint
  have hR'sp : R' ∈ _root_.Desingularization.LogRegularModels.spec A' := by
    rw [← hnorm]; exact hR'D
  have hA'R' : A' ≤ R' := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.le_of_mem_spec hR'sp
  have hrad' : _root_.Desingularization.LogRegularModels.radical R' πT = _root_.Desingularization.LogRegularModels.radical R'
      {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e' ((pivotExponentEquiv i0 (S.erase i0) hi0').symm a₀)} := by
    rw [hmono]; exact hrad
  obtain ⟨C, hsnc, σ, hσinj, hσe, hσu, β, hβ1, hβ2, hβ3⟩ :=
    exists_logCoordinates_at_point_of_chart_with_free k hL' hQn hR'sp hrad'
  
  have hne0 : (e i0 : K) ≠ 0 := (e i0).ne_zero
  have he'i0 : (e' i0 : K) = (e i0 : K) := by
    simp [he'def, pivotCoordinates, hi0']
  have he'j : ∀ j, j ≠ i0 → (e j : K) = (if j ∈ S then (e i0 : K) else 1) * (e' j : K) := by
    intro j hj
    by_cases hjS : j ∈ S
    · have hj' : j ∈ S.erase i0 := Finset.mem_erase.2 ⟨hj, hjS⟩
      simp only [he'def, pivotCoordinates, if_pos hj', if_pos hjS, Units.val_mul, Units.val_inv_eq_inv_val]
      field_simp
    · have hj' : j ∉ S.erase i0 := fun h => hjS (Finset.mem_of_mem_erase h)
      simp only [he'def, pivotCoordinates, if_neg hj', if_neg hjS, one_mul]
  have hy't : ∀ t, y t = (if t ∈ T then (e i0 : K) else 1) * y' t := by
    intro t
    by_cases ht : t ∈ T
    · simp only [hy'def, if_pos ht]; field_simp
    · simp only [hy'def, if_neg ht, one_mul]
  have hnu : ∀ j, (e j : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R' := fun j => hdom.2 (he j)
  have hnotunit : ∀ j, j ∉ S.erase i0 → ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R' (e' j : K) := by
    intro j hj
    have h1 : (e' j : K) = (e j : K) := by simp [he'def, pivotCoordinates, hj]
    rw [h1]
    have h2 := hnu j
    unfold _root_.Desingularization.LogRegularModels.nonUnits at h2
    exact h2.2
  obtain ⟨i₀, hi₀⟩ := (hσu i0).1 (hnotunit i0 hi0')
  
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin r → Option (Fin C.r), ∀ j m, τ j = some m ↔ σ m = j := by
    refine ⟨fun j => if h : ∃ i, σ i = j then some h.choose else none, fun j m => ?_⟩
    by_cases h : ∃ i, σ i = j
    · simp only [dif_pos h, Option.some.injEq]
      constructor
      · rintro rfl; exact h.choose_spec
      · intro hm; exact hσinj (h.choose_spec.trans hm.symm)
    · simp only [dif_neg h]
      constructor
      · intro h'; cases h'
      · intro hm; exact absurd ⟨m, hm⟩ h
  have hτnone : ∀ j, τ j = none → _root_.Desingularization.LogRegularModels.IsUnitIn R' (e' j : K) := by
    intro j hj
    by_contra hu
    obtain ⟨m, hm⟩ := (hσu j).1 hu
    rw [(hτ j m).2 hm] at hj
    cases hj
  have hy'mem : ∀ t, y' t ∈ R' := by
    intro t
    apply hA'R'
    by_cases ht : t ∈ T
    · simp only [hy'def, if_pos ht]
      exact Algebra.subset_adjoin (Or.inr ⟨y t, Or.inr ⟨t, ht, rfl⟩, rfl⟩)
    · simp only [hy'def, if_neg ht]
      have hyA : y t ∈ A := by
        have h := hL
        unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart at h
        obtain ⟨hle, -⟩ := h.2.2.2.2.1
        apply hle
        unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra
        exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨t, rfl⟩))
      exact Algebra.subset_adjoin (Or.inl hyA)
  have hβsome : ∀ t t', β t = some t' → C.y t' = y' t := by
    intro t t' h
    have hmem : y' t ∈ _root_.Desingularization.LogRegularModels.nonUnits R' := by
      by_contra hn
      rw [hβ2 t hn] at h
      cases h
    obtain ⟨t'', h1, h2⟩ := hβ1 t hmem
    rw [h] at h1
    cases h1
    exact h2
  obtain ⟨fe, hfe⟩ : ∃ fe : Fin r → Option (Fin C.r), ∀ i, fe i = if i = i0 then none else τ i := ⟨_, fun _ => rfl⟩
  obtain ⟨ue, hue⟩ : ∃ ue : Fin r → K, ∀ i, ue i = if i = i0 then 1 else if τ i = none then (e' i : K) else 1 :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨fy, hfy⟩ : ∃ fy : Fin c → Option (Fin C.r ⊕ Fin C.c), ∀ t, fy t = (β t).map Sum.inr := ⟨_, fun _ => rfl⟩
  obtain ⟨uy, huy⟩ : ∃ uy : Fin c → K, ∀ t, uy t = if β t = none then y' t else 1 := ⟨_, fun _ => rfl⟩
  have hfy_inl : ∀ t i', fy t ≠ some (Sum.inl i') := by
    intro t i' h
    rw [hfy] at h
    cases hb : β t with
    | none => rw [hb] at h; cases h
    | some t' => rw [hb] at h; cases h
  refine ⟨C, i₀, 1, fe, fy, ue, uy, hsnc, isUnitIn_one R', ?_, ?_, ?_, ?_, ?_, ?_, hfy_inl, ?_, ?_,
    fun t => hfy_inl t i₀, ?_, ?_, fun i t i' _ => hfy_inl t i'⟩
  · 
    rw [one_mul, hσe i₀, hi₀, he'i0]
  · intro i
    rw [hue]
    by_cases hi : i = i0
    · rw [if_pos hi]; exact isUnitIn_one R'
    · rw [if_neg hi]
      by_cases hn : τ i = none
      · rw [if_pos hn]; exact hτnone i hn
      · rw [if_neg hn]; exact isUnitIn_one R'
  · intro t
    rw [huy]
    by_cases hn : β t = none
    · rw [if_pos hn]
      apply isUnitIn_of_not_mem_nonUnits (hy'mem t)
      intro hm
      obtain ⟨t', h1, -⟩ := hβ1 t hm
      rw [hn] at h1
      cases h1
    · rw [if_neg hn]; exact isUnitIn_one R'
  · intro i
    beta_reduce
    by_cases hi : i = i0
    · subst hi
      rw [hfe, if_pos rfl, hue, if_pos rfl, if_pos hi0]
      simp
    · rw [he'j i hi, hfe, if_neg hi, hue, if_neg hi]
      cases hτi : τ i with
      | none => simp
      | some m =>
        have hm : σ m = i := (hτ i m).1 hτi
        simp only [reduceCtorEq, if_false, mul_one]
        rw [hσe m, hm]
  · intro t
    rw [hy't t, huy, hfy]
    cases hbt : β t with
    | none => simp
    | some t' =>
      simp only [reduceCtorEq, if_false, mul_one, Option.map_some]
      rw [hβsome t t' hbt]
  · intro i hiS h
    have hi : i ≠ i0 := fun h' => hiS (h' ▸ hi0)
    rw [hfe, if_neg hi] at h
    have hj : i ∉ S.erase i0 := fun h' => hiS (Finset.mem_of_mem_erase h')
    obtain ⟨m, hm⟩ := (hσu i).1 (hnotunit i hj)
    rw [(hτ i m).2 hm] at h
    cases h
  · intro i'
    by_cases h : σ i' = i0
    · left; exact hσinj (h.trans hi₀.symm)
    · right
      refine ⟨σ i', ?_⟩
      rw [hfe, if_neg h]
      exact (hτ _ _).2 rfl
  · intro i h
    rw [hfe] at h
    by_cases hi : i = i0
    · rw [if_pos hi] at h; cases h
    · rw [if_neg hi] at h
      exact hi (((hτ i i₀).1 h).symm.trans hi₀)
  · intro i j hij hne
    have hi : i ≠ i0 := by
      intro h; apply hne; rw [hfe, if_pos h]
    have hj : j ≠ i0 := by
      intro h; apply hne; rw [hij, hfe, if_pos h]
    obtain ⟨m, hm⟩ := Option.ne_none_iff_exists'.1 hne
    have hmj := hm
    rw [hij] at hmj
    rw [hfe, if_neg hi] at hm
    rw [hfe, if_neg hj] at hmj
    exact ((hτ i m).1 hm).symm.trans ((hτ j m).1 hmj)
  · intro t s hts hne
    rw [hfy, hfy] at hts
    have hb : β t = β s := Option.map_injective Sum.inr_injective hts
    apply hβ3 t s hb
    intro h
    apply hne
    rw [hfy, h]
    rfl
end Desingularization.WeakFactorization.LogChartChanges
