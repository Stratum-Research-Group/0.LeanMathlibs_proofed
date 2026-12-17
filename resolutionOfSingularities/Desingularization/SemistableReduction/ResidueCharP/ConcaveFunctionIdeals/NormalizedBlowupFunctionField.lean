import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EquivariantBlowups.LogBlowupsAndGaussPoints
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.NormalizedBlowupLogCoordinates
import Desingularization.SemistableReduction.ResidueCharP.ConcaveFunctionIdeals.SemistableRefinement
import Desingularization.SemistableReduction.ResidueCharP.FunctionFieldForms.FieldFormProperties
open scoped NNReal BigOperators
namespace Desingularization.SemistableReduction.LevelIdeals
universe u

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {K : Type u} [Field K] [Algebra g.Eb K]

theorem exists_isAffineChart_of_mem {V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} (hV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V) {R : Subalgebra g.vE.integer K} (hR : R ∈ V) :
    ∃ A, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A ∧ R ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A ⊆ V := by
  obtain ⟨⟨sA, -, -, hch, hVeq⟩, -⟩ := hV
  have hR' := hR
  rw [hVeq] at hR'
  obtain ⟨A, hA, hRA⟩ := Set.mem_iUnion₂.1 hR'
  refine ⟨A, hch A hA, hRA, fun P hP => ?_⟩
  rw [hVeq]
  exact Set.mem_iUnion₂.2 ⟨A, hA, hP⟩

theorem isUnitIn_uniformizer_of_not_isVertical {R : Subalgebra g.vE.integer K} (h : ¬ IsVertical g R) : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R (algebraMap g.Eb K g.π) := by
  by_contra hn
  exact h ⟨algebraMap_uniformizer_mem g R, hn⟩

theorem one_mem_and_eq_self_of_not_isVertical (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (hV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V) (hJ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf V J)
    (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn V J (groundConstantIdealOnBase g K)) : ∀ R ∈ V, ¬ IsVertical g R → (1 : K) ∈ J R ∧ J R = (R : Set K) := by
  intro R hR hh
  obtain ⟨A, hA, hRA, hAV⟩ := exists_isAffineChart_of_mem hV hR
  obtain ⟨S, -, hSA, -, hS⟩ := hJ A hA hAV
  have hJR : J R = ((Submodule.span R S : Submodule R K) : Set K) := hS R hRA
  have hπ : algebraMap g.Eb K g.π ∈ groundConstantIdealOnBase g K R := Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨-, n, hn⟩ := hc R hR hπ
  have hn' : (algebraMap g.Eb K g.π) ^ n ∈ (Submodule.span R S : Submodule R K) := by
    have h1 : (algebraMap g.Eb K g.π) ^ n ∈ (Submodule.span R (J R) : Submodule R K) := hn
    rw [hJR, Submodule.span_eq] at h1
    exact h1
  obtain ⟨-, hπ0, hπi⟩ := isUnitIn_uniformizer_of_not_isVertical hh
  have h1 : (1 : K) ∈ (Submodule.span R S : Submodule R K) := by
    have h2 := (Submodule.span R S : Submodule R K).smul_mem (⟨_, R.pow_mem hπi n⟩ : R) hn'
    rw [Subalgebra.smul_def, smul_eq_mul, ← mul_pow, inv_mul_cancel₀ hπ0, one_pow] at h2
    exact h2
  refine ⟨by rw [hJR]; exact h1, ?_⟩
  rw [hJR]
  apply Set.Subset.antisymm
  · exact span_subset_subalgebra_of_subset R S (fun x hx => le_of_mem_spec hRA (hSA hx))
  · intro x hx
    have h2 := (Submodule.span R S : Submodule R K).smul_mem (⟨x, hx⟩ : R) h1
    rw [Subalgebra.smul_def, smul_eq_mul, mul_one] at h2
    exact h2

theorem mem_of_mem_normalizedBlowup_of_not_isVertical (V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K) (J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K) (hV : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsSeparatedVariety V) (hJ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCoherentIdealSheaf V J)
    (hc : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsCosupportedIn V J (groundConstantIdealOnBase g K)) : ∀ R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup V J, ¬ IsVertical g R' → R' ∈ V := by
  rintro R' ⟨R, hR, j, hj, hj0, A, hA, hR'A, hdom⟩ hh
  have hhR : ¬ IsVertical g R := fun hv => hh (hdom.2 hv)
  have hJR : J R = (R : Set K) := (one_mem_and_eq_self_of_not_isVertical V J hV hJ hc R hR hhR).2
  rw [hJR] at hA hj
  have hnorm : ∀ x : K, IsIntegral R x → x ∈ R := by
    intro x hx
    obtain ⟨B, hB, ⟨q, hq, rfl⟩, -⟩ := exists_isAffineChart_of_mem hV hR
    exact mem_localizationAt_of_isIntegral B hB.2.2 q hq x hx
  have hAR' : A ≤ R' := le_of_mem_spec hR'A
  have hjinv : j⁻¹ ∈ R' := by
    apply hAR'
    rw [hA]
    refine Algebra.subset_adjoin (isIntegral_algebraMap (R := Algebra.adjoin g.vE.integer ((R : Set K) ∪ (fun f => f / j) '' (R : Set K)))
      (A := K) (x := ⟨j⁻¹, Algebra.subset_adjoin (Or.inr ⟨1, R.one_mem, by simp⟩)⟩))
  have hjU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn R j := by
    by_contra hn
    exact (hdom.2 ⟨hj, hn⟩).2 ⟨hdom.1 hj, hj0, hjinv⟩
  have h1 : Algebra.adjoin g.vE.integer ((R : Set K) ∪ (fun f => f / j) '' (R : Set K)) = R := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro x (hx | ⟨f, hf, rfl⟩)
      · exact hx
      · show f / j ∈ R
        rw [div_eq_mul_inv]; exact R.mul_mem hf hjU.2.2
    · exact fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have h2 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalization R = R := by
    apply le_antisymm
    · exact Algebra.adjoin_le fun x hx => hnorm x hx
    · exact fun x hx => Algebra.subset_adjoin (isIntegral_algebraMap (R := R) (A := K) (x := (⟨x, hx⟩ : R)))
  rw [h1, h2] at hA
  subst hA
  obtain ⟨q, -, rfl⟩ := hR'A
  have : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.localizationAt A q = A := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro x (hx | ⟨b, hb, rfl⟩)
      · exact hx
      · by_cases hb0 : (b : K) = 0
        · rw [hb0, inv_zero]; exact A.zero_mem
        · have hbU : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn A (b : K) := by
            by_contra hn
            have h1 := hdom.2 ⟨b.2, hn⟩
            exact h1.2 ⟨h1.1, hb0, Algebra.subset_adjoin (Or.inr ⟨b, hb, rfl⟩)⟩
          exact hbU.2.2
    · exact hdom.1
  rw [this]; exact hR

theorem isFunctionField_of_isAffineChart {A : Subalgebra g.vE.integer K} (hA : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A) : IsFunctionField g K := by
  obtain ⟨⟨t, ht⟩, hfr, -⟩ := hA
  refine ⟨t, ?_⟩
  have hle : ∀ a ∈ A, a ∈ IntermediateField.adjoin g.Eb (t : Set K) := by
    intro a ha
    rw [← ht] at ha
    induction ha using Algebra.adjoin_induction with
    | mem x hx => exact IntermediateField.subset_adjoin _ _ hx
    | algebraMap r => exact (IntermediateField.adjoin g.Eb (t : Set K)).algebraMap_mem (r : g.Eb)
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha, b, hb, -, rfl⟩ := hfr x
  exact div_mem (hle a ha) (hle b hb)

theorem isFunctionField_of_equivariantVariety {j : ℕ} (F : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.EquivariantVarietyWithBoundary g.vE K j) : IsFunctionField g K := by
  obtain ⟨⟨s, -, ⟨A, hA⟩, hch, -⟩, -⟩ := F.var
  exact isFunctionField_of_isAffineChart (hch A hA)

theorem essFiniteType_of_isFunctionField (h : IsFunctionField g K) : Algebra.EssFiniteType g.Eb K := by
  obtain ⟨s, hs⟩ := h
  have h1 : Algebra.EssFiniteType g.Eb (⊤ : IntermediateField g.Eb K) := IntermediateField.essFiniteType_iff.2 ⟨s, hs⟩
  exact Algebra.EssFiniteType.of_surjective (IntermediateField.topEquiv (F := g.Eb) (E := K)).toAlgHom
    (IntermediateField.topEquiv (F := g.Eb) (E := K)).surjective

theorem nonempty_functionFieldForm (hX : FieldFormExists.{u}) (h : IsFunctionField g K) : Nonempty (FunctionFieldForm g K) := hX kk g K (essFiniteType_of_isFunctionField h)

theorem dominates_comp {R₁ R₂ R₃ : Subalgebra g.vE.integer K} (h : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R₃ R₂) (h' : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R₂ R₁) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R₃ R₁ := ⟨h'.1.trans h.1, h'.2.trans h.2⟩

theorem exists_dominates_of_mem_normalizedBlowup {X : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {J : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} {R' : Subalgebra g.vE.integer K}
    (h : R' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J) : ∃ R ∈ X, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R' R := by
  obtain ⟨R, hR, -, -, -, -, -, -, hdom⟩ := h
  exact ⟨R, hR, hdom⟩

theorem exists_dominates_of_mem_normalizedBlowup_normalizedBlowup {X V : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.ModelSpace g.vE K} {J m : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf g.vE K} (hVW : V ⊆ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup X J)
    {R'' : Subalgebra g.vE.integer K} (h : R'' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.normalizedBlowup V m) : ∃ R ∈ X, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.Dominates R'' R := by
  obtain ⟨R', hR', hd⟩ := exists_dominates_of_mem_normalizedBlowup h
  obtain ⟨R, hR, hd'⟩ := exists_dominates_of_mem_normalizedBlowup (hVW hR')
  exact ⟨R, hR, dominates_comp hd hd'⟩
end

end Desingularization.SemistableReduction.LevelIdeals
