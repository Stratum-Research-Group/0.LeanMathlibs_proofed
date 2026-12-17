import Desingularization.WeakFactorization.LogChartChanges.PivotCoordinates
import Desingularization.LogResolution.RegularSystemMonomials.DilatationCharts.LogChartOfDilatation
import Desingularization.LogResolution.RegularSystemMonomials.LogChartOfUnramified
import Desingularization.LogResolution.RegularSystemMonomials.LogChartOfPromotion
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

private theorem laurentMonomial_single_one_aux {K : Type u} [Field K] {r : ℕ} (e : Fin r → Kˣ) (j : Fin r) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (Pi.single j (1 : ℤ)) = (e j : K) := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
  rw [Finset.prod_eq_single j]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · intro h
    exact absurd (Finset.mem_univ j) h

private theorem laurentMonomial_mem_of_nonneg_aux {k K : Type u} [Field k] [Field K] [Algebra k K] {r : ℕ}
    (S : Subalgebra k K) (u : Fin r → Kˣ) (b : Fin r → ℤ) (hb : ∀ i, 0 ≤ b i) (hu : ∀ i, (u i : K) ∈ S) :
    Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial u b ∈ S := by
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial
  rw [Units.coe_prod]
  refine Subalgebra.prod_mem S fun i _ => ?_
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (hb i)
  rw [hn, zpow_natCast, Units.val_pow_eq_pow_val]
  exact Subalgebra.pow_mem S (hu i) n

private theorem radical_principalIdeal_aux {k K : Type u} [Field k] [Field K] [Algebra k K] (f : K) (R : Subalgebra k K) :
    Desingularization.LogRegularModels.radical R (Desingularization.SemistableReduction.Cubes.principalIdeal (k := k) f R) =
      Desingularization.LogRegularModels.radical R {f} := by
  simp only [Desingularization.LogRegularModels.radical, Desingularization.LogRegularModels.spanIn,
    Desingularization.SemistableReduction.Cubes.principalIdeal, Submodule.span_eq]

theorem isEtaleLogChart_pivot (k : Type u) [Field k] [Desingularization.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K] {π : _root_.Desingularization.LogRegularModels.IdealSheaf k K}
    {A : Subalgebra k K} {r c d : ℕ} {e : Fin r → Kˣ} {Q : AddSubmonoid (Fin r → ℤ)} {y : Fin c → K}
    {W : Fin d → K} {a₀ : Fin r → ℤ} (hL : Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart π A e Q y W a₀) (hQ : ∀ a, a ∈ Q ↔ ∀ i, 0 ≤ a i)
    (i0 : Fin r) (S' : Finset (Fin r)) (hi0 : i0 ∉ S') (T : Finset (Fin c)) :
    ∃ Qn : AddSubmonoid (Fin r → ℤ), (∀ b, b ∈ Qn ↔ ∀ i, 0 ≤ b i) ∧
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart (Desingularization.SemistableReduction.Cubes.principalIdeal (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀))
        (Algebra.adjoin k ((A : Set K) ∪ (fun f => f / (e i0 : K)) ''
          ((fun i => (e i : K)) '' (↑(insert i0 S') : Set (Fin r)) ∪ y '' (T : Set (Fin c)))))
        (pivotCoordinates e i0 S') Qn (fun t => if t ∈ T then y t / (e i0 : K) else y t) W ((pivotExponentEquiv i0 S' hi0).symm a₀) ∧
      Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (pivotCoordinates e i0 S') ((pivotExponentEquiv i0 S' hi0).symm a₀) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀ := by
  classical
  have hL' := hL
  unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.IsEtaleLogChart at hL'
  obtain ⟨-, hFG, hSat, -, ⟨hmon, -⟩, -, -, -, -⟩ := hL'
  have hsingle : ∀ j : Fin r, (Pi.single j (1 : ℤ) : Fin r → ℤ) ∈ Q := fun j =>
    (hQ _).2 fun i => by
      rw [Pi.single_apply]
      split_ifs <;> norm_num
  have hM : ∀ b, Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial (pivotCoordinates e i0 S') b = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (pivotExponentEquiv i0 S' hi0 b) :=
    fun b => laurentMonomial_pivotCoordinates e i0 S' hi0 b
  
  let Q' : AddSubmonoid (Fin r → ℤ) := Q.map (pivotExponentEquiv i0 S' hi0).toAddMonoidHom
  have hQQ' : Q ≤ Q' := by
    intro a ha
    refine AddSubmonoid.mem_map.2 ⟨(pivotExponentEquiv i0 S' hi0).symm a, ?_, by simp⟩
    have ha' := (hQ a).1 ha
    refine (hQ _).2 fun j => ?_
    rw [pivotExponentEquiv_symm_apply]
    split_ifs
    · exact add_nonneg (ha' j) (Finset.sum_nonneg fun i _ => ha' i)
    · simpa using ha' j
  have hFG' : Q'.FG := hFG.map _
  have hSat' : ∀ a (n : ℕ), 0 < n → n • a ∈ Q' → a ∈ Q' := by
    intro a n hn h
    obtain ⟨b, hb, hba⟩ := AddSubmonoid.mem_map.1 h
    have hb' : b = n • (pivotExponentEquiv i0 S' hi0).symm a := by
      rw [← map_nsmul, ← hba]
      simp
    rw [hb'] at hb
    exact AddSubmonoid.mem_map.2 ⟨_, hSat _ n hn hb, by simp⟩
  have h1 := (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.LogChartProperties.logChartSaturatedExtension k)
    K π (Desingularization.SemistableReduction.Cubes.principalIdeal (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀)) A r c d e Q Q' y W a₀
    hL hQQ' hFG' hSat' (fun R _ => radical_principalIdeal_aux _ R)
  have hm : (Pi.single i0 (1 : ℤ) : Fin r → ℤ) ∈ Q' := hQQ' (hsingle i0)
  have h2 := (isLogChartOfDilatation_of_unramified k (isLogChartOfUnramified k)) K
    (Desingularization.SemistableReduction.Cubes.principalIdeal (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀))
    (Desingularization.SemistableReduction.Cubes.principalIdeal (Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a₀)) _ r c d e Q' y W a₀
    (Pi.single i0 1) T h1.2 hm (fun R _ => radical_principalIdeal_aux _ R)
  have h3 := isEtaleLogChart_of_exponent_change h2 (pivotExponentEquiv i0 S' hi0) hM
  simp only [laurentMonomial_single_one_aux] at h3
  
  have hpiv : ∀ j, ((pivotCoordinates e i0 S' j : Kˣ) : K) ∈ Algebra.adjoin k ((A : Set K) ∪ (fun f => f / (e i0 : K)) ''
      ((fun i => (e i : K)) '' (↑(insert i0 S') : Set (Fin r)) ∪ y '' (T : Set (Fin c)))) := by
    intro j
    unfold pivotCoordinates
    split_ifs with hj
    · rw [Units.val_mul, Units.val_inv_eq_inv_val, ← div_eq_mul_inv]
      exact Algebra.subset_adjoin (Or.inr ⟨e j, Or.inl ⟨j, by simp [hj], rfl⟩, rfl⟩)
    · have hej : (e j : K) ∈ Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra (k := k) e Q y W := by
        unfold Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.monomialSubalgebra
        exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨Pi.single j 1, hsingle j, (laurentMonomial_single_one_aux e j).symm⟩))
      exact Algebra.subset_adjoin (Or.inl (hmon hej))
  have hAlg : Algebra.adjoin k ((↑(Algebra.adjoin k ((A : Set K) ∪ {f | ∃ a ∈ Q', f = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e a})) : Set K) ∪
        (fun i => y i / (e i0 : K)) '' (T : Set (Fin c))) =
      Algebra.adjoin k ((A : Set K) ∪ (fun f => f / (e i0 : K)) ''
        ((fun i => (e i : K)) '' (↑(insert i0 S') : Set (Fin r)) ∪ y '' (T : Set (Fin c)))) := by
    apply le_antisymm
    · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
      · refine Algebra.adjoin_le (Set.union_subset (fun x hx => Algebra.subset_adjoin (Or.inl hx)) ?_)
        rintro f ⟨a, ha, rfl⟩
        obtain ⟨b, hb, rfl⟩ := AddSubmonoid.mem_map.1 ha
        rw [AddEquiv.coe_toAddMonoidHom, ← hM b]
        exact laurentMonomial_mem_of_nonneg_aux _ _ b ((hQ b).1 hb) hpiv
      · rintro _ ⟨t, ht, rfl⟩
        exact Algebra.subset_adjoin (Or.inr ⟨y t, Or.inr ⟨t, ht, rfl⟩, rfl⟩)
    · refine Algebra.adjoin_le (Set.union_subset ?_ ?_)
      · intro x hx
        exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inl hx)))
      · rintro _ ⟨f, ⟨j, hj, rfl⟩ | ⟨t, ht, rfl⟩, rfl⟩
        · rw [Finset.coe_insert, Set.mem_insert_iff] at hj
          rcases hj with rfl | hj
          · simp only
            rw [div_self (Units.ne_zero _)]
            exact Subalgebra.one_mem _
          · have hmem : (e j : K) / (e i0 : K) = Desingularization.SemistableReduction.BirationalAlgebra.LogCharts.laurentMonomial e (pivotExponentEquiv i0 S' hi0 (Pi.single j 1)) := by
              rw [← hM, laurentMonomial_single_one_aux]
              simp [pivotCoordinates, Finset.mem_coe.1 hj, div_eq_mul_inv]
            simp only
            rw [hmem]
            exact Algebra.subset_adjoin (Or.inl (Algebra.subset_adjoin (Or.inr
              ⟨_, AddSubmonoid.mem_map.2 ⟨Pi.single j 1, hsingle j, rfl⟩, rfl⟩)))
        · exact Algebra.subset_adjoin (Or.inr ⟨t, ht, rfl⟩)
  rw [hAlg] at h3
  refine ⟨Q'.map (pivotExponentEquiv i0 S' hi0).symm.toAddMonoidHom, ?_, h3, ?_⟩
  · intro b
    constructor
    · intro hb
      obtain ⟨x, hx, rfl⟩ := AddSubmonoid.mem_map.1 hb
      obtain ⟨z, hz, rfl⟩ := AddSubmonoid.mem_map.1 hx
      simpa using (hQ z).1 hz
    · intro hb
      exact AddSubmonoid.mem_map.2 ⟨pivotExponentEquiv i0 S' hi0 b,
        AddSubmonoid.mem_map.2 ⟨b, (hQ b).2 hb, rfl⟩, by simp⟩
  · rw [hM, AddEquiv.apply_symm_apply]
end Desingularization.WeakFactorization.LogChartChanges
