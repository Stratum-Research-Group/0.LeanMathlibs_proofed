import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.DropCoordinateSnc
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity in
theorem mul_mem_boundaryIdealWithDivisors_of_mem_subalgebra {π : IdealSheaf k K} {m : ℕ} {D : Fin m → Set (Subalgebra k K)} {R : Subalgebra k K} {r z : K}
    (hr : r ∈ R) (hz : z ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R) : r * z ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors π D R := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul spanIn at *
  have e : r * z = (⟨r, hr⟩ : R) • z := rfl
  rw [e]
  exact Submodule.smul_mem _ _ hz

open Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity in
theorem isSncAt_boundaryIdealWithDivisors_succ_of_isSncAt {X : PointSpace k K} (hX : IsNormalVariety X) {π : IdealSheaf k K} (hI : IsCoherentIdeal X π)
    {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra k K))
    (hDfin : ∀ i, (D i).Finite)
    (hDO : ∀ i, ∀ O ∈ D i, O ∈ X ∧ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDVRSubalgebra O ∧ (1 : K) ∈ π O)
    {R R0 : Subalgebra k K} (hpt : IsChartPoint R) (hR0X : R0 ∈ X) (hdom : Dominates R R0)
    (hsnc : IsSncAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π) D) R) (hsub0 : {O | O ∈ D 0 ∧ R ≤ O}.Subsingleton)
    {g : K} (hg : pullback X π R = spanIn R {g})
    {O : Subalgebra k K} (hO0 : O ∈ D 0) (hRO : R ≤ O) (hOn : O ∉ ⋃ i : Fin m, D i.succ) :
    IsSncAt (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π) (fun i => D i.succ)) R := by
  classical
  have hB := chartAxioms_of_isNoetherianRing k
  obtain ⟨C, hS⟩ := hsnc
  have hxR : ∀ i, C.boundaryEquation i ∈ R := MonomialDegreeIdeal.boundaryEquation_mem C hS
  have hx0 : ∀ i, C.boundaryEquation i ≠ 0 := fun i => Units.ne_zero _
  have hnu : ∀ i, C.boundaryEquation i ∈ nonUnitsIn R := boundaryEquation_mem_nonUnitsIn hpt C hS
  have hpr : ∀ i, IsPrimeElementIn R (C.boundaryEquation i) := isPrimeElementIn_boundaryEquation hpt C hS
  obtain ⟨chart, hA0, hR0A, hsubA⟩ := exists_isNormalAffineChart_mem_spec hX hR0X
  have hAR : chart ≤ R := le_trans (le_of_mem_spec hR0A) hdom.1
  have hcomp : ∀ O', (∃ i, O' ∈ D i) → R ≤ O' →
      O' ∈ spec chart ∧ IsValuationSubalgebra O' ∧ IsNoetherianRing O' ∧ IsLocalSubalgebra O' := by
    rintro O' ⟨i, hi⟩ hRO'
    obtain ⟨hX', ⟨hval, hnoe, -⟩, -⟩ := hDO i O' hi
    exact ⟨mem_spec_of_isValuationSubalgebra hX hsubA hX' hval (le_trans hAR hRO'), hval, hnoe, (hB.val hval).1⟩
  have hgR : g ∈ R := by
    have h := pullback_subset hX hI R
    rw [hg] at h
    exact h (mem_spanIn_singleton_self g)
  have hbd : ∀ O', (∃ i, O' ∈ D i) → R ≤ O' →
      Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π) D R ⊆ nonUnitsIn O' := by
    rintro O' ⟨i, hi⟩ hRO'
    unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul
    apply spanIn_subset_nonUnitsIn hRO' (hcomp O' ⟨i, hi⟩ hRO').2.2.2
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hb' : b ∈ R ∧ ∀ O ∈ ⋃ i, D i, R ≤ O → b ∈ nonUnitsIn O := hb
    exact mul_mem_nonUnitsIn (hRO' (pullback_subset hX hI R ha)) (hb'.2 O' (Set.mem_iUnion.2 ⟨i, hi⟩) hRO')
  obtain ⟨b₀, hb₀, hrad⟩ := exists_radicalIn_eq_prod_boundaryEquation_pow C hS
  have hmon : ∀ O', (∃ i, O' ∈ D i) → R ≤ O' → ∃ l, C.boundaryEquation l ∈ nonUnitsIn O' := by
    intro O' hi hRO'
    have hmR : ∏ i, C.boundaryEquation i ^ b₀ i ∈ R := Subalgebra.prod_mem _ fun i _ => R.pow_mem (hxR i) _
    have hm : ∏ i, C.boundaryEquation i ^ b₀ i ∈ radicalIn R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π) D R) := by
      rw [hrad]
      exact ⟨hmR, 1, by rw [pow_one]; exact mem_spanIn_singleton_self _⟩
    obtain ⟨-, n, hn⟩ := hm
    rw [spanIn_boundaryIdealWithDivisors] at hn
    have h1 := mem_nonUnitsIn_of_pow_mem (hRO' hmR) (hbd O' hi hRO' hn)
    obtain ⟨l, -, hl⟩ := exists_mem_nonUnitsIn_of_prod_mem Finset.univ _ (fun i _ => hRO' (R.pow_mem (hxR i) _)) h1
    exact ⟨l, mem_nonUnitsIn_of_pow_mem (hRO' (hxR l)) hl⟩
  have hcen : ∀ O', (∃ i, O' ∈ D i) → R ≤ O' → ∀ l, C.boundaryEquation l ∈ nonUnitsIn O' →
      ∀ z ∈ R, z ∈ nonUnitsIn O' ↔ z ∈ spanIn R {C.boundaryEquation l} := by
    intro O' hi hRO' l hl z hz
    obtain ⟨hOA, hval, hnoe, -⟩ := hcomp O' hi hRO'
    haveI := hnoe
    constructor
    · exact mem_spanIn_singleton_of_mem_nonUnitsIn hRO' hval (exists_isUnitIn_mul_mem_of_mem_spec hOA hAR) hl (hx0 l) (hpr l) (hnu l) hz
    · intro h
      obtain ⟨r, hr, rfl⟩ := mem_spanIn_singleton_iff.1 h
      exact mul_mem_nonUnitsIn (hRO' hr) hl
  have hOi : ∃ i, O ∈ D i := ⟨0, hO0⟩
  obtain ⟨j, hj⟩ := hmon O hOi hRO
  have hSfin : {O' | O' ∈ ⋃ i : Fin m, D i.succ ∧ R ≤ O'}.Finite :=
    (Set.finite_iUnion fun i : Fin m => hDfin i.succ).subset fun O' h => h.1
  set T := hSfin.toFinset with hT
  have hTmem : ∀ O', O' ∈ T ↔ O' ∈ ⋃ i : Fin m, D i.succ ∧ R ≤ O' := fun O' => hSfin.mem_toFinset
  have hTi : ∀ O' ∈ T, (∃ i, O' ∈ D i) ∧ R ≤ O' := by
    intro O' h
    obtain ⟨h1, h2⟩ := (hTmem O').1 h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 h1
    exact ⟨⟨i.succ, hi⟩, h2⟩
  let κ : Subalgebra k K → Fin C.r := fun O' => if h : ∃ l, C.boundaryEquation l ∈ nonUnitsIn O' then h.choose else j
  have hκ : ∀ O' ∈ T, C.boundaryEquation (κ O') ∈ nonUnitsIn O' := by
    intro O' h
    have he := hmon O' (hTi O' h).1 (hTi O' h).2
    simp only [κ, dif_pos he]
    exact he.choose_spec
  have hκj : ∀ O' ∈ T, κ O' ≠ j := by
    intro O' h e
    have hP : ∀ z ∈ R, z ∈ nonUnitsIn O' ↔ z ∈ nonUnitsIn O := fun z hz => by
      rw [hcen O' (hTi O' h).1 (hTi O' h).2 (κ O') (hκ O' h) z hz, hcen O hOi hRO j hj z hz, e]
    have c1 := hcomp O' (hTi O' h).1 (hTi O' h).2
    have c2 := hcomp O hOi hRO
    have hO'O : O' = O :=
      le_antisymm (le_of_forall_mem_nonUnitsIn hRO (exists_isUnitIn_mul_mem_of_mem_spec c1.1 hAR) fun z hz h' => (hP z hz).2 h')
        (le_of_forall_mem_nonUnitsIn (hTi O' h).2 (exists_isUnitIn_mul_mem_of_mem_spec c2.1 hAR) fun z hz h' => (hP z hz).1 h')
    exact hOn (by rw [← hO'O]; exact ((hTmem O').1 h).1)
  set h0 := ∏ O' ∈ T, C.boundaryEquation (κ O') with hh0
  have hh0R : h0 ∈ R := Subalgebra.prod_mem _ fun O' _ => hxR _
  have hh0ne : h0 ≠ 0 := Finset.prod_ne_zero_iff.2 fun O' _ => hx0 _
  have hh0I : h0 ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal (fun i => D i.succ) R := by
    show h0 ∈ R ∧ ∀ O' ∈ ⋃ i : Fin m, D i.succ, R ≤ O' → h0 ∈ nonUnitsIn O'
    refine ⟨hh0R, fun O' hO' hRO' => ?_⟩
    have hmem : O' ∈ T := (hTmem O').2 ⟨hO', hRO'⟩
    rw [hh0, ← Finset.mul_prod_erase T _ hmem, mul_comm]
    exact mul_mem_nonUnitsIn (hRO' (Subalgebra.prod_mem _ fun O'' _ => hxR _)) (hκ O' hmem)
  have hh0j : h0 ∉ spanIn R {C.boundaryEquation j} :=
    prod_notMem_spanIn_singleton (hpr j) (hnu j) T _ (fun O' _ => hxR _) fun O' h => boundaryEquation_notMem_spanIn hpt C hS (hκj O' h)
  have hgU : IsUnitIn O g :=
    isUnitIn_of_pullback_eq_spanIn hI hA0 hsubA hR0A hR0X hdom (hcomp O hOi hRO).1 hRO (hDO 0 O hO0).2.2 hgR hg
  have hgj : g ∉ spanIn R {C.boundaryEquation j} := fun h => ((hcen O hOi hRO j hj g hgR).2 h).2 hgU
  set mm := g * h0 with hmm
  have hmmR : mm ∈ R := R.mul_mem hgR hh0R
  have hmm0 : mm ≠ 0 := mul_ne_zero hgU.2.1 hh0ne
  have hmmj : mm ∉ spanIn R {C.boundaryEquation j} := fun h => by
    rcases hpr j _ _ hgR hh0R h with h1 | h1
    · exact hgj h1
    · exact hh0j h1
  have hmmI : mm ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π) (fun i => D i.succ) R :=
    mul_mem_boundaryIdealWithDivisors (by rw [hg]; exact mem_spanIn_singleton_self g) hh0I
  have hsubm : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π) D R ⊆ radicalIn R {mm} := by
    unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul
    apply Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization.spanIn_subset_radicalIn
    rintro _ ⟨a, ha, c, hc, rfl⟩
    have hc' : c ∈ R ∧ ∀ O ∈ ⋃ i, D i, R ≤ O → c ∈ nonUnitsIn O := hc
    rw [hg] at ha
    obtain ⟨ρ, hρ, rfl⟩ := mem_spanIn_singleton_iff.1 ha
    have hcT : ∀ O' ∈ T, c ∈ spanIn R {C.boundaryEquation (κ O')} := by
      intro O' h
      obtain ⟨⟨i, hi⟩, hRO'⟩ := hTi O' h
      exact (hcen O' ⟨i, hi⟩ hRO' (κ O') (hκ O' h) c hc'.1).1
        (hc'.2 O' (Set.mem_iUnion.2 ⟨i, hi⟩) hRO')
    obtain ⟨σ, hσ, hσe⟩ := mem_spanIn_singleton_iff.1 (pow_card_mem_spanIn_prod T (fun O' => C.boundaryEquation (κ O')) hc'.1 hcT)
    refine ⟨R.mul_mem (R.mul_mem hρ hgR) hc'.1, T.card + 1,
      mem_spanIn_singleton_iff.2 ⟨ρ ^ (T.card + 1) * g ^ T.card * c * σ,
      R.mul_mem (R.mul_mem (R.mul_mem (R.pow_mem hρ _) (R.pow_mem hgR _)) hc'.1) hσ, ?_⟩⟩
    calc (ρ * g * c) ^ (T.card + 1) = ρ ^ (T.card + 1) * g ^ T.card * c * (g * c ^ T.card) := by
          ring
      _ = _ := by rw [hσe, hmm]; ring
  obtain ⟨a, ha, u, hu, hmeq⟩ := C.mono mm hmmR hmm0 hsubm
  rw [coe_prod_chartUnits_pow C a ((hS a).1 ha)] at hmeq
  set b : Fin C.r → ℕ := fun i => (a i).toNat with hb
  have hmeq' : mm = u * ∏ i, C.boundaryEquation i ^ b i := hmeq
  have hbj : b j = 0 := by
    by_contra hne
    apply hmmj
    rw [hmeq']
    exact mul_mem_spanIn_singleton hu.1 (prod_pow_mem_spanIn_singleton hxR b (Nat.one_le_iff_ne_zero.2 hne))
  apply isSncAt_of_radicalIn_eq_dropCoordinate hpt C hS j
  apply Set.Subset.antisymm
  · have hgen : Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors (pullback X π) (fun i => D i.succ) R ⊆
        radicalIn R {∏ i, dropCoordinate C.boundaryEquation j i} := by
      unfold Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors idealMul
      apply Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization.spanIn_subset_radicalIn
      rintro _ ⟨a', ha', c', hc', rfl⟩
      have hc'' : c' ∈ R ∧ ∀ O ∈ ⋃ i : Fin m, D i.succ, R ≤ O → c' ∈ nonUnitsIn O := hc'
      have haR : a' ∈ R := pullback_subset hX hI R ha'
      have hwR : a' * c' ∈ R := R.mul_mem haR hc''.1
      have hD : c' * C.boundaryEquation j ∈ Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.allDivisorsIdeal D R := by
        show c' * C.boundaryEquation j ∈ R ∧ ∀ O ∈ ⋃ i, D i, R ≤ O → c' * C.boundaryEquation j ∈ nonUnitsIn O
        refine ⟨R.mul_mem hc''.1 (hxR j), fun O'' hO'' hRO'' => ?_⟩
        rcases mem_zero_or_mem_iUnion_succ hO'' with h0' | h0'
        · have e : O'' = O := hsub0 ⟨h0', hRO''⟩ ⟨hO0, hRO⟩
          rw [e]
          exact mul_mem_nonUnitsIn (hRO hc''.1) hj
        · rw [mul_comm]
          exact mul_mem_nonUnitsIn (hRO'' (hxR j)) (hc''.2 O'' h0' hRO'')
      have hw : a' * c' * C.boundaryEquation j ∈ radicalIn R {∏ i, C.boundaryEquation i ^ b₀ i} := by
        rw [← hrad, mul_assoc]
        exact ⟨R.mul_mem haR (R.mul_mem hc''.1 (hxR j)), 1,
          by rw [pow_one, spanIn_boundaryIdealWithDivisors]; exact mul_mem_boundaryIdealWithDivisors ha' hD⟩
      obtain ⟨-, n, hn⟩ := hw
      have hall : ∀ i ∈ Finset.univ, a' * c' ∈ spanIn R {dropCoordinate C.boundaryEquation j i} := by
        intro i _
        unfold dropCoordinate
        by_cases hij : i = j
        · rw [if_pos hij]
          exact mem_spanIn_singleton_iff.2 ⟨a' * c', hwR, by ring⟩
        · rw [if_neg hij]
          have h1 : (a' * c' * C.boundaryEquation j) ^ n ∈ spanIn R {C.boundaryEquation i} :=
            mem_spanIn_singleton_trans (prod_pow_mem_spanIn_singleton hxR b₀ (hb₀ i)) hn
          rw [mul_pow] at h1
          rcases hpr i _ _ (R.pow_mem hwR n) (R.pow_mem (hxR j) n) h1 with h2 | h2
          · exact mem_spanIn_singleton_of_pow_mem (hpr i) (hnu i) hwR n h2
          · exact absurd (mem_spanIn_singleton_of_pow_mem (hpr i) (hnu i) (hxR j) n h2)
              (boundaryEquation_notMem_spanIn hpt C hS (Ne.symm hij))
      exact ⟨hwR, _, pow_card_mem_spanIn_prod Finset.univ _ hwR hall⟩
    rintro f ⟨hf, n, hn⟩
    rw [spanIn_boundaryIdealWithDivisors] at hn
    exact Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncOpenLocalization.mem_radicalIn_of_pow_mem hf (hgen hn)
  · apply radicalIn_singleton_subset
    refine ⟨Subalgebra.prod_mem _ fun i _ => dropCoordinate_mem hxR j i, ∑ i, b i, ?_⟩
    have h1 := prod_dropCoordinate_pow_mem_spanIn hxR j b hbj hu
    rw [← hmeq'] at h1
    obtain ⟨ρ, hρ, e⟩ := mem_spanIn_singleton_iff.1 h1
    rw [e, spanIn_boundaryIdealWithDivisors]
    exact mul_mem_boundaryIdealWithDivisors_of_mem_subalgebra hρ hmmI

end

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.SncCoordinateDrop
