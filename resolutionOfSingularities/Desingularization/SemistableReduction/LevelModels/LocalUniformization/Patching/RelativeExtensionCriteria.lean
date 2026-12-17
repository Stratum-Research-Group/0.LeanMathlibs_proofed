import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.ExtensionProperties
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.EquivalenceLocus
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Patching.GeometricInputs
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.FamilyOfValuationSpaces
open Set
theorem relativeExtensionProperty_of_existsSeeingStructureRelative (Ω : FamilyOfValuationSpaces) (X : Ω.Fr) (h : (Ω.G X).toGerm.ExistsSeeingStructureRelative 0) : Ω.RelativeExtensionProperty X := by
  intro J a b x' x s₀ hx hs
  have hS : ValuationSpaceTower.IsSaturatedCompact (G := (Ω.G X).toGerm) (i := 0) univ := ⟨isCompact_univ, fun _ _ => subset_univ _⟩
  have hW : ValuationSpaceTower.HasWalls (G := (Ω.G X).toGerm) univ 0 := by
    refine ⟨Fin.elim0, Fin.elim0, fun l => l.elim0, ?_⟩
    exact (linearIndependent_unique_iff (R := ℚ) (ι := Fin 1) (v := Fin.cons (1:ℝ) Fin.elim0)).2 (by simp [Fin.default_eq_zero])
  obtain ⟨⟨s, h1, h2⟩, -⟩ := h univ hS hW J ⟨a, b⟩ x' x s₀ hx (by
    intro w hw
    have := hs w hw.2
    rw [interior_inter, interior_inter] at this
    exact ⟨this.1.1, this.1.2, this.2⟩)
  refine ⟨s, eq_univ_of_forall fun w => interior_subset (h1 (mem_univ w)), fun w hw => ?_⟩
  have := h2 (show w ∈ ValuationSpaceTower.sublevelSet (G := (Ω.G X).toGerm) (i := 0) univ ⟨a, b⟩ x' from ⟨mem_univ _, hw⟩)
  unfold PointwiseModelSystem.equivalenceLocus
  rw [interior_inter]
  exact this

theorem relativeExtensionOfInduction_of_fillsCubeNearClass (Ω : FamilyOfValuationSpaces) (hfill : ∀ X D, (Ω.G X).GluingProperty → (Ω.G X).SlicingProperty → (Ω.G X).RationalRankLE D → (Ω.G X).LocallyCoversCube →
    (Ω.G X).ExistsExtensionToAddedVariable → (Ω.G X).RefinesOnHighRankLocus → ∀ i k, i + 1 ≤ k → (Ω.G X).toGerm.FillsCubeNearClass i k) : Ω.RelativeExtensionOfInduction := by
  intro hB hLC hP hS2 hC hSt
  have key : ∀ n m j, ∀ X, Ω.n X = n → Ω.j X = j → Ω.cod X m → Ω.RelativeExtensionProperty X := by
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
    have hL : Ω.ExtensionInLowerCodim X m := fun Y m' h1 h2 h3 => ihm m' (by omega) _ Y (h1.trans hn) rfl h3
    have hS : Ω.ExtensionForSmallerInvariants X m := by
      rintro Y (h | ⟨h1, h2, h3⟩)
      · exact ihn _ (hn ▸ h) _ _ Y rfl rfl (Ω.cod_dim Y)
      · exact ihj _ (hj ▸ h2) Y (h1.trans hn) rfl h3
    obtain ⟨g1, g2, g3⟩ := hB X
    have gs : (Ω.G X).toGerm.StrongGluingProperty := by
      intro K φ b c s t q _ _ _ _ _ _ hq
      exact absurd hq (Ω.noPrinc X _ _ _ _)
    exact relativeExtensionProperty_of_existsSeeingStructureRelative Ω X (ValuationSpaceTower.seeingFollowsFromGeometricInputs _ (PointwiseModelSystem.gluingProperty_toGerm g1) gs (PointwiseModelSystem.slicingProperty_toGerm g2) _
      (PointwiseModelSystem.emptyOfWallsGe_of_rationalRankLE g3) (hC X m hc hS) (hP X m hc hL)
      (hfill X _ g1 g2 g3 (hLC X) (hS2 X m hc hL) (hSt X m hc hS)) 0).2
  exact fun X => key _ _ _ X rfl rfl (Ω.cod_dim X)
end Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.FamilyOfValuationSpaces
