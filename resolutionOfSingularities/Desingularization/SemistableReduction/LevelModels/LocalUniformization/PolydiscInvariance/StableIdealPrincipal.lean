import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.StableIdealSpanPair
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators Pointwise
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Desingularization.SemistableReduction.TerminalPresentations.CubeTowers Submodule
universe u

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {A B : LocalizedFrame vk} {i : A.K →ₐ[k] B.K} {ι : Type} [Fintype ι]
  {v : ι → B.K} {N : ι → ℕ}

theorem exists_isStableIdeal_isPrincipalAt_div_mem (L : AlgebraicLemmas vk) (Fm : CubeFamilyProperties vk) (C : LogTaylorCalculus vk) (hMonomialQuotOfStableIdeals : BallFamilies.MonomialIsQuotientOfStableIdeals vk) (hc : IsCube A B i v N)
    {s : IdealSheaf vk A.K} (hs : A.IsStableIdeal s) {y : Subalgebra vk.integer A.K} (hy : y ∈ normalizedBlowup A.variety s) (S : Finset B.K)
    (hS : ∀ f ∈ S, ∃ a ∈ monomials A.boundaryIdeal y, ∃ b ∈ monomials A.boundaryIdeal y, ∃ n : ι → ℤ, f = i a / i b * ∏ t, v t ^ n t)
    (Q : Finset (B.K × B.K)) (hQ : ∀ q ∈ Q, q.1 ∈ S ∧ q.2 ∈ S) :
    ∃ I, B.IsStableIdeal I ∧ ∀ z : Subalgebra vk.integer B.K, CommutativeAlgebra.IsLocalSubalgebra z → (∃ R ∈ B.variety, Dominates z R) → Dominates z (y.map (i.restrictScalars vk.integer)) →
      (∃ T ⊆ monomials B.boundaryIdeal z, T.Finite ∧ T.Nonempty ∧ pullback B.variety I z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z T) ∧
      (IsPrincipalAt (pullback B.variety I) z → ∀ q ∈ Q, q.1 / q.2 ∈ z ∨ q.2 / q.1 ∈ z) := by
  classical
  revert hQ
  refine Finset.induction_on Q ?_ ?_
  · intro _
    refine ⟨B.unitIdeal, (C.see.st B).1, fun z hz ⟨R₁, h₁, hz1⟩ _ => ⟨⟨{1}, ?_, Set.finite_singleton _,
      Set.singleton_nonempty _, ?_⟩, fun _ q hq => by simp at hq⟩⟩
    · rw [Set.singleton_subset_iff]
      exact one_mem_monomials (boundaryIdeal_subset L hz h₁ hz1)
    · rw [L.idls.pull_at B.F.var h₁ hz hz1, span_singleton_one]
      exact span_coe_eq_of_le hz1.1
  · intro q Q _ ih hQ
    obtain ⟨I, hI, hIz⟩ := ih (fun q' hq' => hQ q' (Finset.mem_insert_of_mem hq'))
    obtain ⟨h1, h2⟩ := hQ q (Finset.mem_insert_self q Q)
    obtain ⟨P, hP, hPz⟩ := exists_isStableIdeal_pullback_eq_span_pair L Fm C hMonomialQuotOfStableIdeals hc hs hy (hS _ h1) (hS _ h2)
    refine ⟨idealMul P I, ((C.see.st B).2.2 _ _ hP hI).1, fun z hz hzB hzy => ?_⟩
    obtain ⟨R₁, h₁, hz1⟩ := hzB
    obtain ⟨⟨T, hTm, hTf, hTn, eT⟩, hpr⟩ := hIz z hz ⟨R₁, h₁, hz1⟩ hzy
    obtain ⟨g, h, hg, hh, eP, hgh, hhg⟩ := hPz z hz ⟨R₁, h₁, hz1⟩ hzy
    have eM : pullback B.variety (idealMul P I) z = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z (({g, h} : Set B.K) * T) := by
      rw [(L.idls.pull_ops (I := P) (J := I) B.F.var hz ⟨R₁, h₁, hz1⟩).1, idealMul_apply_of_eq_span eP eT]
    have hF2 : (({g, h} : Set B.K) * T).Finite :=
      Set.Finite.mul ((Set.finite_singleton h).insert g) hTf
    have hN2 : (({g, h} : Set B.K) * T).Nonempty :=
      Set.Nonempty.mul (Set.insert_nonempty g {h}) hTn
    refine ⟨⟨({g, h} : Set B.K) * T, ?_, hF2, hN2, eM⟩, ?_⟩
    · rintro _ ⟨x, hx, t, ht, rfl⟩
      rcases hx with e | e
      · rw [e]
        exact mul_mem_monomials hg (hTm ht)
      · rw [Set.mem_singleton_iff.1 e]
        exact mul_mem_monomials hh (hTm ht)
    · rintro ⟨w, hw⟩
      rw [eM] at hw
      have hw' : Submodule.span z ({g, h} : Set B.K) * Submodule.span z T = Submodule.span z {w} := by
        rw [span_mul_span]
        exact SetLike.coe_injective hw
      obtain ⟨t0, ht0⟩ := hTn
      have hw0 : w ≠ 0 := by
        rintro rfl
        have hmem : g * t0 ∈ Submodule.span z ({g, h} : Set B.K) * Submodule.span z T :=
          mul_mem_mul (subset_span (Set.mem_insert g _)) (subset_span ht0)
        rw [hw', Set.singleton_zero, span_zero, mem_bot] at hmem
        exact mul_ne_zero hg.2.1 (hTm ht0).2.1 hmem
      obtain ⟨a1, ha1, e1⟩ := L.base.princ_factor hz hw0 hw'
      obtain ⟨a2, -, e2⟩ := L.base.princ_factor hz hw0 (by rw [mul_comm]; exact hw')
      have prI' : IsPrincipalAt (pullback B.variety I) z :=
        ⟨a2, by rw [eT]; exact congrArg (fun M : Submodule z B.K => (M : Set B.K)) e2⟩
      have hgh' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z ({g, h} : Set B.K) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z {a1} :=
        congrArg (fun M : Submodule z B.K => (M : Set B.K)) e1
      obtain ⟨t, ht, -, et⟩ := L.base.gen_of_princ hz ha1 hgh'
      intro q' hq'
      rcases Finset.mem_insert.1 hq' with e | hq'
      · subst e
        rcases ht with e | e
        · have hmem : h ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z {t} := by
            rw [← et]
            exact mem_span_of_mem (Set.mem_insert_of_mem _ rfl)
          rw [e] at hmem
          obtain ⟨r, hr, e'⟩ := mem_span_singleton_iff_exists_eq_mul.1 hmem
          exact Or.inr (hgh r hr e')
        · have hmem : g ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span z {t} := by
            rw [← et]
            exact mem_span_of_mem (Set.mem_insert _ _)
          rw [Set.mem_singleton_iff.1 e] at hmem
          obtain ⟨r, hr, e'⟩ := mem_span_singleton_iff_exists_eq_mul.1 hmem
          exact Or.inl (hhg r hr e')
      · exact hpr prI' q' hq'
end
end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.StableIdealHomogeneousComponents
