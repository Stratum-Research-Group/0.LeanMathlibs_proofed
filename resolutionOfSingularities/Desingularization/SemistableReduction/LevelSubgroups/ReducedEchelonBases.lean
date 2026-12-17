import Desingularization.SemistableReduction.LevelSubgroups.UnitriangularMatrices
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.BoundedLevelCurve
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames Desingularization.SemistableReduction.AnalyticFrames.CoefficientRetraction

variable {m : ℕ}

theorem exists_reducedEchelonFamily_of_finset {κ : Type u} [Field κ] (S : Finset (MvPolynomial (Fin m) κ)) :
    ∃ (s : ℕ) (G : Fin s → MvPolynomial (Fin m) κ) (β : Fin s → (Fin m →₀ ℕ)),
      (∀ i, G i ∈ Submodule.span κ (S : Set (MvPolynomial (Fin m) κ))) ∧
      (∀ P ∈ S, P ∈ Submodule.span κ (Set.range G)) ∧
      ∀ i j, (G i).coeff (β j) = if i = j then 1 else 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, by simp, fun i => i.elim0⟩
  | insert P S _ ih =>
    obtain ⟨s, G, β, hmem, hspn, hpiv⟩ := ih
    have hsub : Submodule.span κ (S : Set (MvPolynomial (Fin m) κ)) ≤
        Submodule.span κ ((insert P S : Finset _) : Set (MvPolynomial (Fin m) κ)) :=
      Submodule.span_mono (by simp [Set.subset_insert])
    have hPmem : P ∈ Submodule.span κ ((insert P S : Finset _) : Set (MvPolynomial (Fin m) κ)) :=
      Submodule.subset_span (by simp)
    set P' := P - ∑ i, P.coeff (β i) • G i with hP'
    have hP'β : ∀ j, P'.coeff (β j) = 0 := by
      intro j
      simp only [hP', AddMonoidAlgebra.coeff_sub_apply, coeff_sum, AddMonoidAlgebra.coeff_smul_apply, hpiv, smul_eq_mul, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
    have hP'mem : P' ∈ Submodule.span κ ((insert P S : Finset _) : Set (MvPolynomial (Fin m) κ)) :=
      Submodule.sub_mem _ hPmem
        (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hsub (hmem i)))
    by_cases h0 : P' = 0
    · refine ⟨s, G, β, fun i => hsub (hmem i), ?_, hpiv⟩
      intro Q hQ
      rcases Finset.mem_insert.mp hQ with rfl | hQ
      · have : Q = ∑ i, Q.coeff (β i) • G i := by rw [← sub_eq_zero]; exact h0
        rw [this]
        exact Submodule.sum_mem _ fun i _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      · exact hspn Q hQ
    · obtain ⟨β', hβ'⟩ := ne_zero_iff.mp h0
      set c := P'.coeff β'
      set G' := c⁻¹ • P'
      have hG'β' : G'.coeff β' = 1 := by simp [G', c, inv_mul_cancel₀ hβ']
      have hG'β : ∀ j, G'.coeff (β j) = 0 := by intro j; simp [G', hP'β j]
      let Gn : Fin (s + 1) → MvPolynomial (Fin m) κ :=
        Fin.cons G' fun i => G i - (G i).coeff β' • G'
      let βn : Fin (s + 1) → (Fin m →₀ ℕ) := Fin.cons β' β
      have hGn_in : ∀ i, G i ∈ Submodule.span κ (Set.range Gn) := by
        intro i
        have : G i = Gn i.succ + (G i).coeff β' • Gn 0 := by simp [Gn]
        rw [this]
        exact Submodule.add_mem _ (Submodule.subset_span ⟨_, rfl⟩)
          (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      refine ⟨s + 1, Gn, βn, ?_, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · exact Submodule.smul_mem _ _ hP'mem
        · simp only [Gn, Fin.cons_succ]
          exact Submodule.sub_mem _ (hsub (hmem i))
            (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hP'mem))
      · intro Q hQ
        rcases Finset.mem_insert.mp hQ with rfl | hQ
        · have : Q = c • Gn 0 + ∑ i, Q.coeff (β i) • G i := by
            simp only [Gn, Fin.cons_zero, G', smul_smul, mul_inv_cancel₀ hβ', one_smul, hP',
              sub_add_cancel]
          rw [this]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
            (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hGn_in i))
        · exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hGn_in i) (hspn Q hQ)
      · intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
        · simp [Gn, βn, hG'β']
        · simp [Gn, βn, hG'β, (Fin.succ_ne_zero j).symm]
        · simp [Gn, βn, hG'β', (Fin.succ_ne_zero i)]
        · simp [Gn, βn, hG'β, hpiv, Fin.succ_inj]

structure ReducedEchelonBasis {κ : Type u} [Field κ] (J : Set (MvPolynomial (Fin m) κ)) where
  s : ℕ
  G : Fin s → MvPolynomial (Fin m) κ
  β : Fin s → (Fin m →₀ ℕ)
  mem : ∀ i, G i ∈ Submodule.span κ J
  spn : ∀ P ∈ J, P ∈ Submodule.span κ (Set.range G)
  piv : ∀ i j, (G i).coeff (β j) = if i = j then 1 else 0

theorem nonempty_reducedEchelonBasis {κ : Type u} [Field κ] (J : Set (MvPolynomial (Fin m) κ)) (hJ : BoundedTotalDegree J) :
    Nonempty (ReducedEchelonBasis J) := by
  obtain ⟨N, hN⟩ := hJ
  have hle : Submodule.span κ J ≤ restrictTotalDegree (Fin m) κ N :=
    Submodule.span_le.mpr fun G hG => (mem_restrictTotalDegree _ _ _).mpr (hN G hG)
  haveI : FiniteDimensional κ (Submodule.span κ J) := Submodule.finiteDimensional_of_le hle
  obtain ⟨S, hSf, hS⟩ := Submodule.fg_def.mp
    ((Submodule.fg_iff_finiteDimensional (Submodule.span κ J)).mpr inferInstance)
  obtain ⟨s, G, β, hmem, hspn, hpiv⟩ := exists_reducedEchelonFamily_of_finset hSf.toFinset
  rw [Set.Finite.coe_toFinset, hS] at hmem
  refine ⟨⟨s, G, β, hmem, fun P hP => ?_, hpiv⟩⟩
  have hP : P ∈ Submodule.span κ S := by rw [hS]; exact Submodule.subset_span hP
  exact Submodule.span_le.mpr (fun Q hQ => hspn Q (by simpa using hQ)) hP

end Desingularization.SemistableReduction.AnalyticFrames.BoundedLevelCurve
