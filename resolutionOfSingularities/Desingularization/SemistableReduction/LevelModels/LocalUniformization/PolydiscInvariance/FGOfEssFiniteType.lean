import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.AdjoinAlgebraicIndependent
open MvPolynomial
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundaryMonomials
universe u

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem fg_of_essFiniteType [Algebra.EssFiniteType k K] (K₀ : IntermediateField k K) : K₀.FG := by
  classical
  obtain ⟨sx, hx⟩ := exists_isTranscendenceBasis k K₀
  obtain ⟨sy, hy⟩ := exists_isTranscendenceBasis K₀ K
  have hu := hx.sumElim_comp hy
  have hfin : Finite (sy ⊕ sx) := finite_of_isTranscendenceBasis hu
  have hfx : Finite sx := Finite.of_injective (Sum.inr : sx → sy ⊕ sx) Sum.inr_injective
  set u := Sum.elim ((↑) : sy → K) (algebraMap K₀ K ∘ ((↑) : sx → K₀)) with hudef
  set L := IntermediateField.adjoin k (Set.range u) with hLdef
  have halg : Algebra.IsAlgebraic L K := hu.isAlgebraic_field
  have hess : Algebra.EssFiniteType L K := Algebra.EssFiniteType.of_comp k L K
  have hfinL : Module.Finite L K := Algebra.finite_of_essFiniteType_of_isAlgebraic
  set xs : sx → K := fun i => ((i : K₀) : K) with hxs
  set E := IntermediateField.adjoin k (Set.range xs) with hEdef
  have hEK : E ≤ K₀ := IntermediateField.adjoin_le_iff.2 (by rintro _ ⟨i, rfl⟩; exact (i : K₀).2)
  have hLE : L ≤ IntermediateField.adjoin k ((E : Set K) ∪ Set.range ((↑) : sy → K)) := by
    rw [hLdef, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i | i, rfl⟩
    · exact IntermediateField.subset_adjoin _ _ (Or.inr ⟨i, rfl⟩)
    · exact IntermediateField.subset_adjoin _ _ (Or.inl (IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩))
  let K₀' := IntermediateField.extendScalars hEK
  have hrank : Module.rank E K₀' ≤ Module.finrank L K := by
    apply rank_le
    intro s hs
    have hli : ∀ c : s → K, (∀ i, c i ∈ E) → ∑ i, c i * ((i : K₀') : K) = 0 → ∀ i, c i = 0 := by
      intro c hc h0
      have := Fintype.linearIndependent_iff.1 hs (fun i => ⟨c i, hc i⟩) (Subtype.ext (by
        simpa [Algebra.smul_def] using h0))
      intro i; exact congrArg Subtype.val (this i)
    have hLI : LinearIndependent L (fun i : s => ((i : K₀') : K)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      apply Subtype.ext
      exact eq_zero_of_sum_mul_eq_zero_of_algebraicIndependent (ι := s) (a := fun i : s => ((i : K₀') : K)) hEK hy.1 (fun i => (i : K₀').2) hli (fun i => (g i : K)) (fun i => hLE (g i).2)
        (by simpa [Algebra.smul_def] using hg) i
    simpa using hLI.fintype_card_le_finrank
  have : Module.Free E K₀' := Module.Free.of_divisionRing E K₀'
  have hfd : Module.Finite E K₀' :=
    Module.rank_lt_aleph0_iff.1 (lt_of_le_of_lt hrank Cardinal.natCast_lt_aleph0)
  obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := E) (M := K₀')
  have hxf : (Set.range xs).Finite := Set.finite_range xs
  refine ⟨hxf.toFinset ∪ S.image (fun z : K₀' => (z : K)), le_antisymm ?_ ?_⟩
  · rw [IntermediateField.adjoin_le_iff]
    intro z hz
    simp only [Finset.coe_union, Set.Finite.coe_toFinset, Finset.coe_image, Set.mem_union,
      Set.mem_image, Finset.mem_coe] at hz
    rcases hz with ⟨i, rfl⟩ | ⟨w, -, rfl⟩
    · exact (i : K₀).2
    · exact w.2
  · intro z hz
    have hET : E ≤ IntermediateField.adjoin k ((hxf.toFinset ∪ S.image (fun z : K₀' => (z : K)) : Finset K) : Set K) := by
      show IntermediateField.adjoin k (Set.range xs) ≤ _
      rw [IntermediateField.adjoin_le_iff]
      intro w hw
      apply IntermediateField.subset_adjoin
      simp only [Finset.coe_union, Set.Finite.coe_toFinset]
      exact Or.inl hw
    have hmem : (⟨z, hz⟩ : K₀') ∈ Submodule.span E (S : Set K₀') := by rw [hS]; exact Submodule.mem_top
    suffices key : ∀ w : K₀', w ∈ Submodule.span E (S : Set K₀') →
        (w : K) ∈ IntermediateField.adjoin k ((hxf.toFinset ∪ S.image (fun z : K₀' => (z : K)) : Finset K) : Set K) from
      key _ hmem
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      apply IntermediateField.subset_adjoin
      simp only [Finset.coe_union, Finset.coe_image, Set.mem_union, Set.mem_image, Finset.mem_coe]
      exact Or.inr ⟨w, hw, rfl⟩
    | zero => exact zero_mem _
    | add w₁ w₂ _ _ h₁ h₂ => exact add_mem h₁ h₂
    | smul e w _ h =>
      rw [IntermediateField.coe_smul, Algebra.smul_def]
      exact mul_mem (hET e.2) h

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.BoundaryMonomials
