import Foliation.Curves.GlobalStep.CommonDivisorValuationRing
import Foliation.Curves.GlobalStep.IdealClosureToModel

namespace Foliation.Curves.GlobalStep
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra Compat.Patching Statement.CompleteModels

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem exists_dominated_of_mem_nbl {V : Model k K} {c : IdealSheaf k K} {R'' : Subalgebra k K} (h : R'' ∈ normalizedBlowup V c) :
    ∃ R ∈ V, Dominates R'' R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := h
  exact ⟨R, hR, hdom⟩

theorem span_mulIdeal_eq_mul {R R'' : Subalgebra k K} (h : R ≤ R'') (I J : IdealSheaf k K) :
    Submodule.span R'' (mulIdeal I J R) = Submodule.span R'' (I R) * Submodule.span R'' (J R) := by
  have e1 := spanIn_over_larger_of_spanIn h {f | ∃ a ∈ I R, ∃ b ∈ J R, f = a * b}
  unfold mulIdeal
  rw [Submodule.span_mul_span]
  apply SetLike.coe_injective
  change spanIn R'' (spanIn R _) = spanIn R'' _
  rw [e1]
  unfold spanIn
  congr 2
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_mul]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩; exact ⟨a, ha, b, hb, rfl⟩

variable [Desingularization.PerfectBaseField k]

theorem principal_factors_of_principal_mulIdeal {R R'' : Subalgebra k K} (hloc : IsLocalSubalgebra R'') (h : R ≤ R'') (I J : IdealSheaf k K) {g : K} (hg : g ≠ 0)
    (hIJ : Submodule.span R'' (mulIdeal I J R) = Submodule.span R'' {g}) :
    (∃ a, a ≠ 0 ∧ Submodule.span R'' (I R) = Submodule.span R'' {a}) ∧
      ∃ b, b ≠ 0 ∧ Submodule.span R'' (J R) = Submodule.span R'' {b} := by
  rw [span_mulIdeal_eq_mul h] at hIJ
  have hJI : Submodule.span R'' (J R) * Submodule.span R'' (I R) = Submodule.span R'' {g} := by
    rw [mul_comm]; exact hIJ
  exact ⟨(ChartProperties.subalgebraSpectrumProperties k).princ_factor hloc hg hIJ, (ChartProperties.subalgebraSpectrumProperties k).princ_factor hloc hg hJI⟩

theorem principal_factor_of_principal_idealProdRange {R R'' : Subalgebra k K} (hloc : IsLocalSubalgebra R'') (h : R ≤ R'') (I : ℕ → IdealSheaf k K) :
    ∀ n, (∃ g, g ≠ 0 ∧ Submodule.span R'' (idealProdRange I n R) = Submodule.span R'' {g}) →
      ∀ j < n, ∃ e, e ≠ 0 ∧ Submodule.span R'' (I j R) = Submodule.span R'' {e}
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero j)
  | n + 1, ⟨g, hg, hgs⟩, j, hj => by
    obtain ⟨h1, h2⟩ := principal_factors_of_principal_mulIdeal hloc h _ _ hg hgs
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · exact principal_factor_of_principal_idealProdRange hloc h I n h1 j hj'
    · exact h2

end

section
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] {D : Derivation k K K} {X W V : Model k K}

theorem nbl_bracketInvariantIdeal_pullback_principal (hX : HasCoherentNonGoodLocus D X) (hW : IsPrincipalizingBlowupModel D X W) (hV : IsPreGood D X W V) {m : ℕ} {a : IdealSheaf k K}
    (ha : IsCosupportedInNonGoodLocus D X V a) {aK : ℕ → IdealSheaf k K} (hB : IsBracketPowerFamily D X W V m a aK) (k₀ : ℕ)
    {R'' : Subalgebra k K} (hR'' : R'' ∈ normalizedBlowup V (bracketInvariantIdeal aK k₀)) :
    ∃ R ∈ V, Dominates R'' R ∧ IsPoint R'' ∧ IsNormal R'' ∧
      (∀ J : IdealSheaf k K, IsCoherentIdeal V J → pullback V J R'' = spanIn R'' (J R)) ∧
      (∀ j ≤ k₀, ∃ e, e ≠ 0 ∧ Submodule.span R'' (aK j R) = Submodule.span R'' {e}) ∧
      ∃ n, n ≠ 0 ∧ Submodule.span R'' (bracketSumProdErase aK k₀ R) = Submodule.span R'' {n} := by
  have := perfectBaseField_of_charZero' k
  have hb := ChartProperties.subalgebraSpectrumProperties k
  obtain ⟨R, hR, hdom⟩ := exists_dominated_of_mem_nbl hR''
  have hWv := isVariety_of_isPrincipalizingBlowupModel hX.1 hW
  have hVv : IsNormalVariety V := (isVarietyOfIsOpen k) K V W hWv hV.1 ⟨R, hR⟩
  obtain ⟨hcZ, -, -⟩ := isCosupportedInNonGoodLocus_bracketInvariantIdeal_isCosupportedIn hV ha hB k₀
  obtain ⟨hnv, -, hprinc, -⟩ := (ChartProperties.normalizedBlowupChartDescription k).var hVv hcZ.1
  obtain ⟨A'', hA'', hR''A, -⟩ := (ChartProperties.normalVarietyProperties k).pt hnv hR''
  obtain ⟨hloc, hnorm, -⟩ := hb.pt ⟨A'', hA'', hR''A⟩
  have hpull : ∀ J : IdealSheaf k K, IsCoherentIdeal V J → pullback V J R'' = spanIn R'' (J R) :=
    fun J _ => (ChartProperties.idealSheafAxioms k).pull_at hVv hR hloc hdom
  obtain ⟨g, hg⟩ := hprinc R'' hR''
  rw [hpull _ hcZ.1] at hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    obtain ⟨A, hA, hRA, hAV⟩ := hV.1.2 R hR
    obtain ⟨S, -, -, ⟨s, hsS, hs0⟩, hSgen⟩ := hcZ.1 A hA hAV
    have h1 : s ∈ bracketInvariantIdeal aK k₀ R := by rw [hSgen R hRA]; exact Submodule.subset_span hsS
    have h2 : s ∈ spanIn R'' (bracketInvariantIdeal aK k₀ R) := Submodule.subset_span h1
    rw [hg] at h2
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 h2
    rw [smul_zero] at hr; exact hs0 hr.symm
  have hg' : Submodule.span R'' (bracketInvariantIdeal aK k₀ R) = Submodule.span R'' {g} := SetLike.coe_injective hg
  obtain ⟨⟨p, hp0, hp⟩, hnn⟩ := principal_factors_of_principal_mulIdeal hloc hdom.1 _ _ hg0 hg'
  refine ⟨R, hR, hdom, ⟨A'', hA'', hR''A⟩, hnorm, hpull, fun j hj => ?_, hnn⟩
  exact principal_factor_of_principal_idealProdRange hloc hdom.1 aK (k₀ + 1) ⟨p, hp0, hp⟩ j (Nat.lt_succ_iff.2 hj)

end
end Foliation.Curves.GlobalStep
