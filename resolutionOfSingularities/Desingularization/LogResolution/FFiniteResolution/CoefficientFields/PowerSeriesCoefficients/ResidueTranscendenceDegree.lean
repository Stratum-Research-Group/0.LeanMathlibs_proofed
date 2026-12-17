import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.StableConvergentModels
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.AbhyankarInequality.RankTrdegRestrict
import Desingularization.LogResolution.AbhyankarInequality.AbhyankarInequality
open IntermediateField
open scoped NNReal

universe u

namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel

section
variable {Ω : Type u} [Field Ω] {w : Valuation Ω ℝ≥0}

theorem algebraicIndependentResidues_of_ringEquiv {k₁ k₂ : Subfield Ω} (e : k₁ ≃+* k₂) (ρ : ℝ≥0) (hρ : ρ < 1)
    (he : ∀ a : k₁, w (((e a : k₂) : Ω) - a) ≤ ρ) {m : ℕ} (y : Fin m → Ω) (hy : Desingularization.AlgebraicIndependentResidues k₁ w y) :
    Desingularization.AlgebraicIndependentResidues k₂ w y := by
  intro P hP
  have hy1 : ∀ i, w (y i) = 1 := fun i => by
    simpa using hy (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
  have hQ : MvPolynomial.map (e.symm : k₂ →+* k₁) P ≠ 0 := fun h0 =>
    hP (MvPolynomial.map_injective _ e.symm.injective (by rw [h0, map_zero]))
  have hQ1 := hy _ hQ
  have key : ∀ P : MvPolynomial (Fin m) k₂, w (MvPolynomial.aeval y P -
      MvPolynomial.aeval y (MvPolynomial.map (e.symm : k₂ →+* k₁) P)) ≤ ρ := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.map_C, MvPolynomial.aeval_C, MvPolynomial.aeval_C]
      have h := he (e.symm a)
      rw [RingEquiv.apply_symm_apply] at h
      exact h
    | add p q hp hq =>
      rw [map_add, map_add, map_add, add_sub_add_comm]
      exact (Valuation.map_add _ _ _).trans (max_le hp hq)
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X, ← sub_mul,
        map_mul, hy1 i, mul_one]
      exact hp
  rw [← hQ1]
  apply Valuation.map_eq_of_sub_lt
  rw [hQ1]
  exact (key P).trans_lt hρ

end

theorem rankResidueTrdegOfApproximation (Ω : Type u) [Field Ω] (w : Valuation Ω ℝ≥0) : RankResidueTrdegOfApproximation Ω w := by
  classical
  intro κ L hL
  have := hL.1
  have hw : Henselization.IsTrivialOn κ Ω w := fun c hc => hL.2.1 c hc
  obtain ⟨x, hxL, hx⟩ := Henselization.AbhyankarIndependence.exists_multiplicativelyIndependentValues_rationalRank_mem hw L
  obtain ⟨W, hWL, hW⟩ := Henselization.AbhyankarIndependence.exists_algebraicIndependentResidues_residueTrdeg_mem hw L
  have hW1 : ∀ i, w (W i) = 1 := fun i => by
    simpa using hW (MvPolynomial.X i) (MvPolynomial.X_ne_zero i)
  refine ⟨Finset.univ.image (fun i => (⟨x i, hxL i⟩ : L)) ∪
    Finset.univ.image (fun i => (⟨W i, hWL i⟩ : L)), ?_, ?_⟩
  · intro h0
    rcases Finset.mem_union.1 h0 with h | h
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
      exact hx.1 i (congrArg Subtype.val hi)
    · obtain ⟨i, -, hi⟩ := Finset.mem_image.1 h
      have : W i = 0 := congrArg Subtype.val hi
      have h1 := hW1 i
      rw [this, map_zero] at h1
      exact zero_ne_one h1
  intro κ' ι ρ' l hρ hι hT _ hcl happ
  have hw' : Henselization.IsTrivialOn κ' Ω w := fun c hc => hT c (by simpa using hc)
  have hmove : ∀ {m : ℕ} (y : Fin m → Ω), Desingularization.AlgebraicIndependentResidues κ w y → Desingularization.AlgebraicIndependentResidues κ' w y :=
    fun y hy => algebraicIndependentResidues_of_ringEquiv ι ρ' hρ hι y hy
  have hback : ∀ {m : ℕ} (y : Fin m → Ω), Desingularization.AlgebraicIndependentResidues κ' w y → Desingularization.AlgebraicIndependentResidues κ w y :=
    fun y hy => algebraicIndependentResidues_of_ringEquiv ι.symm ρ' hρ (fun b => by
      have h := hι (ι.symm b)
      rw [RingEquiv.apply_symm_apply, Valuation.map_sub_swap] at h
      exact h) y hy
  have hb := Henselization.AbhyankarIndependence.bddAbove_card_independent_values_residues hw L
  rw [Henselization.ResidueTrdegRationalRank.setOf_multiplicativelyIndependentValues_restrict_eq, Henselization.ResidueTrdegRationalRank.setOf_algebraicIndependentResidues_restrict_eq] at hb
  have hVS : Henselization.ResidueTrdegRationalRank.valueIndepCardSet w l ⊆ Henselization.ResidueTrdegRationalRank.valueIndepCardSet w L := by
    rintro m ⟨y, hyl, hy⟩
    refine Henselization.ResidueTrdegRationalRank.exists_multiplicativelyIndependentValues_mem_of_approx L y hy fun i => ?_
    obtain ⟨c, hc, h⟩ := hcl (y i) (hyl i) (w (y i))
      (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff w).mpr (hy.1 i)))
    exact ⟨c, Henselization.ResidueTrdegRationalRank.isIntegral_of_mem L hc, h⟩
  have hRS : Henselization.ResidueTrdegRationalRank.residueIndepCardSet w l ⊆ Henselization.ResidueTrdegRationalRank.residueIndepCardSet w L := by
    rintro m ⟨y, hyl, hy⟩
    refine Henselization.ResidueTrdegRationalRank.exists_algebraicIndependentResidues_mem_of_approx hw L y (hback y hy) fun i => ?_
    obtain ⟨c, hc, h⟩ := hcl (y i) (hyl i) 1 one_pos
    exact ⟨c, Henselization.ResidueTrdegRationalRank.isIntegral_of_mem L hc, h⟩
  have hr : Desingularization.rationalRank (Desingularization.restrict w L) ∈ Henselization.ResidueTrdegRationalRank.valueIndepCardSet w l := by
    refine Henselization.ResidueTrdegRationalRank.exists_multiplicativelyIndependentValues_mem_of_approx l x hx fun i => ?_
    obtain ⟨t, ht, h⟩ := happ ⟨x i, hxL i⟩ (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))
    exact ⟨t, Henselization.ResidueTrdegRationalRank.isIntegral_of_mem l ht, by rwa [Valuation.map_sub_swap]⟩
  have hs : Desingularization.residueTrdeg κ (Desingularization.restrict w L) ∈ Henselization.ResidueTrdegRationalRank.residueIndepCardSet w l := by
    refine Henselization.ResidueTrdegRationalRank.exists_algebraicIndependentResidues_mem_of_approx hw' l W (hmove W hW) fun i => ?_
    obtain ⟨t, ht, h⟩ := happ ⟨W i, hWL i⟩ (Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_univ i)))
    refine ⟨t, Henselization.ResidueTrdegRationalRank.isIntegral_of_mem l ht, ?_⟩
    rw [Valuation.map_sub_swap]
    simpa [hW1 i] using h
  refine ⟨le_antisymm ?_ ?_, le_antisymm ?_ ?_⟩
  · rw [Henselization.ResidueTrdegRationalRank.rationalRank_restrict_eq_sSup, Henselization.ResidueTrdegRationalRank.rationalRank_restrict_eq_sSup]
    exact Henselization.ResidueTrdegRationalRank.sSup_le_sSup_of_subset_of_bddAbove hVS hb.1
  · have := le_csSup (hb.1.mono hVS) hr
    rwa [← Henselization.ResidueTrdegRationalRank.rationalRank_restrict_eq_sSup] at this
  · rw [Henselization.ResidueTrdegRationalRank.residueTrdeg_restrict_eq_sSup, Henselization.ResidueTrdegRationalRank.residueTrdeg_restrict_eq_sSup]
    exact Henselization.ResidueTrdegRationalRank.sSup_le_sSup_of_subset_of_bddAbove hRS hb.2
  · have := le_csSup (hb.2.mono hRS) hs
    rwa [← Henselization.ResidueTrdegRationalRank.residueTrdeg_restrict_eq_sSup] at this

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel
