import Desingularization.WeakFactorization.LogChartChanges.CoordinatesAtPoint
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
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.SingularLocusIdeals Desingularization.LogResolution.RegularSystemMonomials
universe u

open MvPowerSeries in
private theorem coeff_single_one_mul_aux {σ K : Type*} [CommRing K] (i : σ) (φ ψ : MvPowerSeries σ K) :
    coeff (Finsupp.single i 1) (φ * ψ) =
      constantCoeff φ * coeff (Finsupp.single i 1) ψ + coeff (Finsupp.single i 1) φ * constantCoeff ψ := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single]
  simp [Finset.Nat.antidiagonal_succ]

theorem exists_logCoordinates_at_point_of_chart_with_free (k : Type u) [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    {A R' : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}
    {W : Fin d → K} {a₀ : Fin r → ℤ} (hL : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π A e Q y W a₀) (hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ a i)
    (hR' : R' ∈ _root_.Desingularization.LogRegularModels.spec A) {πT : Set K} (hrad : _root_.Desingularization.LogRegularModels.radical R' πT = _root_.Desingularization.LogRegularModels.radical R' {Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀}) :
    ∃ C : _root_.Desingularization.LogRegularModels.LogCoordinates R' πT, Desingularization.SemistableReduction.SingularLocusIdeals.IsSncLogCoord C ∧ ∃ σ : Fin C.r → Fin r, Function.Injective σ ∧
      (∀ i, (C.e i : K) = e (σ i)) ∧ (∀ j, ¬ _root_.Desingularization.LogRegularModels.IsUnitIn R' (e j) ↔ ∃ i, σ i = j) ∧
      ∃ β : Fin c → Option (Fin C.c), (∀ t, y t ∈ _root_.Desingularization.LogRegularModels.nonUnits R' → ∃ t', β t = some t' ∧ C.y t' = y t) ∧
        (∀ t, y t ∉ _root_.Desingularization.LogRegularModels.nonUnits R' → β t = none) ∧ (∀ t s, β t = β s → β t ≠ none → t = s) := by
  classical
  obtain ⟨C, hC, σ, hσ, hCe, hunit⟩ := exists_logCoordinates_at_point_of_chart k hL hQ hR' hrad
  obtain ⟨τ, hτ, hτA⟩ := ((Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.logChartTaylorExistsUnique k)
    K π A r c d e Q y W a₀ hL).1 1
  obtain ⟨hτ0, hτe, hτy, -⟩ := hτ
  have hτA' := hτA A.one_mem
  obtain ⟨D, hD⟩ : ∃ D : Fin c → K → K, ∀ t f, D t f =
      MvPowerSeries.coeff (Finsupp.single (Sum.inr (Sum.inl t) : Fin r ⊕ Fin c ⊕ Fin d) 1) (τ f) :=
    ⟨_, fun _ _ => rfl⟩
  have hDadd : ∀ t f g, D t (f + g) = D t f + D t g := by
    intro t f g; rw [hD, hD, hD, map_add, map_add]
  have hDmul : ∀ t f g, D t (f * g) = f * D t g + g * D t f := by
    intro t f g; rw [hD, hD, hD, map_mul, coeff_single_one_mul_aux, hτ0, hτ0]; ring
  have hD0 : ∀ t, D t 0 = 0 := by intro t; simp [hD]
  have hD1 : ∀ t, D t 1 = 0 := by intro t; simp [hD, MvPowerSeries.coeff_one]
  have hDk : ∀ t (a : k), D t (algebraMap k K a) = 0 := by
    intro t a
    rw [hD, AlgHom.commutes, MvPowerSeries.algebraMap_apply, MvPowerSeries.coeff_C]
    simp
  have hDy : ∀ t s, D t (y s) = if t = s then 1 else 0 := by
    intro t s; rw [hD, hτy]; simp [MvPowerSeries.coeff_X, MvPowerSeries.coeff_C, Finsupp.single_eq_single_iff]
  have hDe : ∀ t j, D t (e j : K) = 0 := by
    intro t j; rw [hD, hτe]; simp [MvPowerSeries.coeff_X, MvPowerSeries.coeff_C, MvPowerSeries.coeff_C_mul, mul_add, Finsupp.single_eq_single_iff]
  have hDA : ∀ t, ∀ f ∈ A, D t f ∈ A := by
    intro t f hf; rw [hD]; exact hτA' f hf _
  obtain ⟨p, hp, hRp⟩ := hR'
  have hAR : ∀ x ∈ A, x ∈ R' := by
    intro x hx; rw [hRp]; exact Algebra.subset_adjoin (Or.inl hx)
  have hDR : ∀ t, ∀ f ∈ R', D t f ∈ R' := by
    intro t f hf
    rw [hRp] at hf ⊢
    unfold _root_.Desingularization.LogRegularModels.localizationAt at hf ⊢
    induction hf using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact Algebra.subset_adjoin (Or.inl (hDA t x hx))
      · have hb0 : (b : K) ≠ 0 := by
          intro h
          have : b = 0 := Subtype.ext h
          exact hb (this ▸ p.zero_mem)
        have h1 := hD1 t
        rw [← mul_inv_cancel₀ hb0, hDmul] at h1
        have e1 : D t (b : K)⁻¹ = (b : K)⁻¹ * ((b : K) * D t (b : K)⁻¹) := by
          rw [← mul_assoc, inv_mul_cancel₀ hb0, one_mul]
        have e2 : (b : K) * D t (b : K)⁻¹ = -((b : K)⁻¹ * D t b) := by linear_combination h1
        rw [e1, e2]
        have hbi : (b : K)⁻¹ ∈ Algebra.adjoin k ((A : Set K) ∪ {x | ∃ b : A, b ∉ p ∧ x = (b : K)⁻¹}) :=
          Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)
        have hDb : D t b ∈ Algebra.adjoin k ((A : Set K) ∪ {x | ∃ b : A, b ∉ p ∧ x = (b : K)⁻¹}) :=
          Algebra.subset_adjoin (Or.inl (hDA t b b.2))
        exact Subalgebra.mul_mem _ hbi (Subalgebra.neg_mem _ (Subalgebra.mul_mem _ hbi hDb))
    | algebraMap a => rw [hDk]; exact Subalgebra.zero_mem _
    | add x y hx hy ihx ihy => rw [hDadd]; exact Subalgebra.add_mem _ ihx ihy
    | mul x y hx hy ihx ihy =>
      rw [hDmul]; exact Subalgebra.add_mem _ (Subalgebra.mul_mem _ hx ihy) (Subalgebra.mul_mem _ hy ihx)
  
  have hmonD : ∀ t (a : Fin C.r → ℤ), D t ((∏ i, C.e i ^ a i : Kˣ) : K) = 0 := by
    intro t a
    let H : Subgroup Kˣ :=
      { carrier := {u | D t (u : K) = 0}
        mul_mem' := by
          intro u v hu hv
          simp only [Set.mem_ofPred_eq, Units.val_mul] at hu hv ⊢
          rw [hDmul, hu, hv]; ring
        one_mem' := by simp only [Set.mem_ofPred_eq, Units.val_one]; exact hD1 t
        inv_mem' := by
          intro u hu
          simp only [Set.mem_ofPred_eq] at hu ⊢
          have h1 := hD1 t
          rw [← Units.mul_inv u, hDmul, hu, mul_zero, add_zero] at h1
          exact (mul_eq_zero.mp h1).resolve_left u.ne_zero }
    have hmem : (∏ i, C.e i ^ a i : Kˣ) ∈ H :=
      Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _ (show D t (C.e i : K) = 0 by rw [hCe i]; exact hDe t (σ i)) _
    exact hmem
  have h1nm : (1 : K) ∉ _root_.Desingularization.LogRegularModels.nonUnits R' := by
    intro h; exact h.2 ⟨R'.one_mem, one_ne_zero, by rw [inv_one]; exact R'.one_mem⟩
  set Gset : Set K := {f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} with hGset
  have key : ∀ S : Finset (Fin c), (∀ t ∈ S, y t ∈ _root_.Desingularization.LogRegularModels.nonUnits R') →
      ∃ (z : Fin C.c → K) (β : Fin c → Option (Fin C.c)),
        _root_.Desingularization.LogRegularModels.nonUnits R' = _root_.Desingularization.LogRegularModels.spanIn R' (Gset ∪ Set.range z) ∧
        (∀ t ∈ S, ∃ l, β t = some l ∧ z l = y t) ∧ (∀ t, t ∉ S → β t = none) ∧
        (∀ t s, β t = β s → β t ≠ none → t = s) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨C.y, fun _ => none, C.maxl, by simp, fun _ _ => rfl, fun _ _ _ h => absurd rfl h⟩
    | @insert t0 S ht0 ih =>
      intro hN
      obtain ⟨z, β, hz, hβS, hβn, hβinj⟩ := ih (fun t ht => hN t (Finset.mem_insert_of_mem ht))
      have hy0 : y t0 ∈ _root_.Desingularization.LogRegularModels.nonUnits R' := hN t0 (Finset.mem_insert_self _ _)
      have hmN : _root_.Desingularization.LogRegularModels.nonUnits R' =
          ((Submodule.span R' (Gset ∪ Set.range z) : Submodule R' K) : Set K) := hz
      have hy0N : y t0 ∈ Submodule.span R' (Gset ∪ Set.range z) := by
        rw [← SetLike.mem_coe, ← hmN]; exact hy0
      rw [Submodule.span_union, Submodule.mem_sup] at hy0N
      obtain ⟨g, hg, w, hw, hgw⟩ := hy0N
      obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun R').mp hw
      by_cases hA : ∃ l, (∀ t, β t ≠ some l) ∧ _root_.Desingularization.LogRegularModels.IsUnitIn R' (b l : K)
      · obtain ⟨l, hfree, hbl⟩ := hA
        refine ⟨Function.update z l (y t0), Function.update β t0 (some l), ?_, ?_, ?_, ?_⟩
        · have hsp : Submodule.span R' (Gset ∪ Set.range z) =
              Submodule.span R' (Gset ∪ Set.range (Function.update z l (y t0))) := by
            apply le_antisymm
            · rw [Submodule.span_le]
              rintro x (hx | ⟨j, rfl⟩)
              · exact Submodule.subset_span (Or.inl hx)
              · by_cases hj : j = l
                · subst hj
                  have hbz : b j • z j ∈ Submodule.span R' (Gset ∪ Set.range (Function.update z j (y t0))) := by
                    have hsum : b j • z j = y t0 - g - ∑ i ∈ Finset.univ.erase j, b i • z i := by
                      rw [← hgw, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]; abel
                    rw [hsum]
                    refine Submodule.sub_mem _ (Submodule.sub_mem _ ?_ ?_) ?_
                    · exact Submodule.subset_span (Or.inr ⟨j, by simp⟩)
                    · exact Submodule.span_mono Set.subset_union_left hg
                    · refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
                      have hij : i ≠ j := Finset.ne_of_mem_erase hi
                      exact Submodule.subset_span (Or.inr ⟨i, by simp [hij]⟩)
                  have hzj : z j = (⟨(b j : K)⁻¹, hbl.2.2⟩ : R') • (b j • z j) := by
                    rw [Subalgebra.smul_def, Subalgebra.smul_def, smul_eq_mul, smul_eq_mul, ← mul_assoc,
                      inv_mul_cancel₀ hbl.2.1, one_mul]
                  rw [hzj]; exact Submodule.smul_mem _ _ hbz
                · exact Submodule.subset_span (Or.inr ⟨j, by simp [hj]⟩)
            · rw [Submodule.span_le]
              rintro x (hx | ⟨j, rfl⟩)
              · exact Submodule.subset_span (Or.inl hx)
              · by_cases hj : j = l
                · subst hj
                  simp only [Function.update_self]
                  rw [← hmN]; exact hy0
                · simp only [ne_eq, hj, not_false_eq_true, Function.update_of_ne]
                  exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
          rw [hz]
          exact congrArg (fun N : Submodule R' K => (N : Set K)) hsp
        · intro t ht
          rcases Finset.mem_insert.mp ht with rfl | htS
          · exact ⟨l, by simp, by simp⟩
          · have htne : t ≠ t0 := fun h => ht0 (h ▸ htS)
            obtain ⟨l1, hl1, hzl1⟩ := hβS t htS
            have hl1ne : l1 ≠ l := fun h => hfree t (h ▸ hl1)
            exact ⟨l1, by simp [htne, hl1], by simp [hl1ne, hzl1]⟩
        · intro t ht
          have htne : t ≠ t0 := fun h => ht (h ▸ Finset.mem_insert_self _ _)
          rw [Function.update_of_ne htne]
          exact hβn t (fun h => ht (Finset.mem_insert_of_mem h))
        · intro t s hts hne
          by_cases ht : t = t0 <;> by_cases hs : s = t0
          · rw [ht, hs]
          · subst ht
            simp only [Function.update_self, ne_eq, hs, not_false_eq_true, Function.update_of_ne] at hts
            exact absurd hts.symm (hfree s)
          · subst hs
            simp only [Function.update_self, ne_eq, ht, not_false_eq_true, Function.update_of_ne] at hts
            exact absurd hts (hfree t)
          · simp only [ne_eq, ht, hs, not_false_eq_true, Function.update_of_ne] at hts hne
            exact hβinj t s hts hne
      · exfalso
        push Not at hA
        have hzero : (0 : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R' := by
          rw [hmN]; exact Submodule.zero_mem _
        have hadd : ∀ v w, v ∈ _root_.Desingularization.LogRegularModels.nonUnits R' →
            w ∈ _root_.Desingularization.LogRegularModels.nonUnits R' →
            v + w ∈ _root_.Desingularization.LogRegularModels.nonUnits R' := by
          intro v w hv hw; rw [hmN] at hv hw ⊢; exact Submodule.add_mem _ hv hw
        have hmul : ∀ x ∈ R', ∀ w ∈ _root_.Desingularization.LogRegularModels.nonUnits R',
            x * w ∈ _root_.Desingularization.LogRegularModels.nonUnits R' := by
          intro x hx w hw
          rw [hmN] at hw ⊢
          have := Submodule.smul_mem _ (⟨x, hx⟩ : R') hw
          rwa [Subalgebra.smul_def, smul_eq_mul] at this
        have hzm : ∀ i, z i ∈ _root_.Desingularization.LogRegularModels.nonUnits R' := by
          intro i; rw [hmN]; exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
        have hDg : D t0 g ∈ _root_.Desingularization.LogRegularModels.nonUnits R' := by
          have hP : ∀ x ∈ Submodule.span R' Gset, x ∈ _root_.Desingularization.LogRegularModels.nonUnits R' ∧
              D t0 x ∈ _root_.Desingularization.LogRegularModels.nonUnits R' := by
            intro x hx
            induction hx using Submodule.span_induction with
            | mem x hx =>
              refine ⟨by rw [hmN]; exact Submodule.subset_span (Or.inl hx), ?_⟩
              obtain ⟨a, -, -, rfl⟩ := hx
              rw [hmonD]; exact hzero
            | zero => exact ⟨hzero, by rw [hD0]; exact hzero⟩
            | add x y _ _ hx hy => exact ⟨hadd _ _ hx.1 hy.1, by rw [hDadd]; exact hadd _ _ hx.2 hy.2⟩
            | smul a x _ hx =>
              rw [Subalgebra.smul_def, smul_eq_mul]
              refine ⟨hmul _ a.2 _ hx.1, ?_⟩
              rw [hDmul]
              refine hadd _ _ (hmul _ a.2 _ hx.2) ?_
              rw [mul_comm]; exact hmul _ (hDR t0 _ a.2) _ hx.1
          exact (hP g hg).2
        have hDsum : D t0 (∑ i, b i • z i) ∈ _root_.Desingularization.LogRegularModels.nonUnits R' := by
          have hs : D t0 (∑ i, b i • z i) = ∑ i, D t0 (b i • z i) := by simp only [hD, map_sum]
          rw [hs]
          refine Finset.sum_induction _ (· ∈ _root_.Desingularization.LogRegularModels.nonUnits R')
            (fun v w hv hw => hadd v w hv hw) hzero ?_
          intro i _
          rw [Subalgebra.smul_def, smul_eq_mul, hDmul]
          refine hadd _ _ ?_ (by rw [mul_comm]; exact hmul _ (hDR t0 _ (b i).2) _ (hzm i))
          by_cases hfree : ∀ t, β t ≠ some i
          · have hbm : (b i : K) ∈ _root_.Desingularization.LogRegularModels.nonUnits R' := ⟨(b i).2, hA i hfree⟩
            rw [mul_comm]; exact hmul _ (hDR t0 _ (hzm i).1) _ hbm
          · push Not at hfree
            obtain ⟨t, ht⟩ := hfree
            have htS : t ∈ S := by
              by_contra h; rw [hβn t h] at ht; exact absurd ht (by simp)
            obtain ⟨l', hl', hzl'⟩ := hβS t htS
            rw [ht] at hl'
            cases hl'
            have htne : t0 ≠ t := fun h => ht0 (h ▸ htS)
            rw [hzl', hDy]
            simp [htne, hzero]
        have h1m : D t0 (y t0) ∈ _root_.Desingularization.LogRegularModels.nonUnits R' := by
          rw [← hgw, hDadd]; exact hadd _ _ hDg hDsum
        rw [hDy] at h1m
        simp only [if_true] at h1m
        exact h1nm h1m
  obtain ⟨z, β, hz, hβS, hβn, hβinj⟩ :=
    key (Finset.univ.filter fun t => y t ∈ _root_.Desingularization.LogRegularModels.nonUnits R')
      (fun t ht => (Finset.mem_filter.mp ht).2)
  refine ⟨{ C with y := z, maxl := hz }, hC, σ, hσ, hCe, hunit, β, ?_, ?_, hβinj⟩
  · intro t ht; exact hβS t (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩)
  · intro t ht; exact hβn t (fun h => ht (Finset.mem_filter.mp h).2)

end Desingularization.WeakFactorization.LogChartChanges
