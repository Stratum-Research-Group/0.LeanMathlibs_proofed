import Desingularization.SemistableReduction.Patching.WeakRelativeExtension
import Desingularization.SemistableReduction.Patching.EquivalenceLocus
import Desingularization.SemistableReduction.Patching.SeeingModelInputs

namespace Desingularization.SemistableReduction.GermFamilies.GermFamily

open Set

theorem weakRelativeExtension_of_existsSeeingModelRel_zero (Ω : GermFamily) (X : Ω.Fr) (h : (Ω.G X).toGerm.ExistsPrincipalizingModelEquivOnSublevel 0) : Ω.WeakRelativeExtension X := by
  intro J a b x' x s₀ hx hs
  have hS : Desingularization.Patching.UniformizationData.IsSaturated (G := (Ω.G X).toGerm) (i := 0) univ :=
    ⟨isCompact_univ, fun _ _ => subset_univ _⟩
  have hW : Desingularization.Patching.UniformizationData.HasWalls (G := (Ω.G X).toGerm) univ 0 := by
    refine ⟨Fin.elim0, Fin.elim0, fun l => l.elim0, ?_⟩
    exact (linearIndependent_unique_iff (R := ℚ) (ι := Fin 1)
      (v := Fin.cons (1:ℝ) Fin.elim0)).2 (by simp [Fin.default_eq_zero])
  obtain ⟨⟨s, h1, h2⟩, -⟩ := h univ hS hW J ⟨a, b⟩ x' x s₀ hx (by
    intro w hw
    have hw' := hs w hw.2
    rw [interior_inter, interior_inter] at hw'
    exact ⟨hw'.1.1, hw'.1.2, hw'.2⟩)
  refine ⟨s, eq_univ_of_forall fun w => interior_subset (h1 (mem_univ w)), fun w hw => ?_⟩
  have hw2 := h2 (show w ∈ Desingularization.Patching.UniformizationData.sublevel (G := (Ω.G X).toGerm) (i := 0) univ ⟨a, b⟩ x' from
    ⟨mem_univ _, hw⟩)
  unfold Desingularization.Patching.PointwiseModelSystem.equivLocus
  rw [interior_inter]
  exact hw2

theorem weakRelativeExtensionOfInduction_of_fillsCube (Ω : GermFamily) (hfill : ∀ X D, (Ω.G X).GluingProperty → (Ω.G X).SliceGluingProperty → (Ω.G X).RationalRankLE D → (Ω.G X).LocalCubeCondition →
    (Ω.G X).ExtensionByVariable → (Ω.G X).IndependentValuesInterior → ∀ i k, i + 1 ≤ k → (Ω.G X).toGerm.FillsCube i k) : Ω.WeakRelativeExtensionOfInduction := by
  intro hB hLC hP hS2 hC hSt
  have key : ∀ n m j, ∀ X, Ω.n X = n → Ω.j X = j → Ω.cod X m → Ω.WeakRelativeExtension X := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ihj =>
    intro X hn hj hc
    have hL : Ω.WeakRelativeExtensionBelowCodim X m := fun Y m' h1 h2 h3 => ihm m' (by omega) _ Y (h1.trans hn) rfl h3
    have hS : Ω.WeakRelativeExtensionLexSmaller X m := by
      rintro Y (h | ⟨h1, h2, h3⟩)
      · exact ihn _ (hn ▸ h) _ _ Y rfl rfl (Ω.cod_dim Y)
      · exact ihj _ (hj ▸ h2) Y (h1.trans hn) rfl h3
    obtain ⟨g1, g2, g3⟩ := hB X
    have gs : (Ω.G X).toGerm.CanGlueStrong := by
      intro K φ b c s t q _ _ _ _ _ _ hq
      exact absurd hq (Ω.noPrinc X _ _ _ _)
    exact weakRelativeExtension_of_existsSeeingModelRel_zero Ω X (Desingularization.Patching.UniformizationData.existsSeeingModelOfInputs _ (Desingularization.Patching.PointwiseModelSystem.canGlue_of_gluingProperty g1) gs (Desingularization.Patching.PointwiseModelSystem.sliceExtension_of_sliceGluingProperty g2) _
      (Desingularization.Patching.PointwiseModelSystem.wallsEmptyAboveDim_of_rationalRankLE g3) (hC X m hc hS) (hP X m hc hL)
      (hfill X _ g1 g2 g3 (hLC X) (hS2 X m hc hL) (hSt X m hc hS)) 0).2
  exact fun X => key _ _ _ X rfl rfl (Ω.cod_dim X)

end Desingularization.SemistableReduction.GermFamilies.GermFamily
