import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.RelativeExtension
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.PointwiseTowerGluing
import Desingularization.LogResolution.FFiniteResolution.PositiveCharacteristic.LocalPrincipalization.IdealsResolvedOfGeometricInputs
namespace Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.FrameFamily

open Set

theorem hasRelativeExtensionOnIrrationalWall_of_idealsResolved (Ω : FrameFamily) (X : Ω.Fr) (h : (Ω.G X).toGerm.IdealsResolvedOnWallsRelative 1) : Ω.HasRelativeExtensionOnIrrationalWall X := by
  intro a₀ b₀ x₀ hx₀ J a b x' x s₀ hx hs
  let φ : (Ω.G X).toGerm.QFunction 0 := ⟨a₀, b₀⟩
  let K : Set ((Ω.G X).toGerm.L 0) := {w | φ.log w = x₀}
  have hS : ValuationSpaceTower.IsSaturated (G := (Ω.G X).toGerm) (i := 0) K := by
    refine ⟨(isClosed_eq (((Ω.G X).toGerm.lg_cont _).sub ((Ω.G X).toGerm.lg_cont _))
      continuous_const).isCompact, fun w hw w' hw' => ?_⟩
    show (Ω.G X).toGerm.lg φ.num w' - (Ω.G X).toGerm.lg φ.den w' = x₀
    rw [hw' φ.num, hw' φ.den]
    exact hw
  have hW : ValuationSpaceTower.HasWalls (G := (Ω.G X).toGerm) K 1 := by
    refine ⟨fun _ => φ, fun _ => x₀, fun _ w hw => hw, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hg' : (g 0 : ℝ) + (g 1 : ℝ) * x₀ = 0 := by
      simpa [Fin.sum_univ_two, Rat.smul_def] using hg
    have h1 : g 1 = 0 := by
      by_contra h1
      have h1' : (g 1 : ℝ) ≠ 0 := by exact_mod_cast h1
      exact hx₀ ⟨-g 0 / g 1, by push_cast; field_simp; linarith⟩
    have h0 : g 0 = 0 := by
      rw [h1] at hg'
      exact_mod_cast (by simpa using hg' : (g 0 : ℝ) = 0)
    intro i
    fin_cases i
    exacts [h0, h1]
  obtain ⟨⟨s, h1, h2⟩, -⟩ := h K hS hW J ⟨a, b⟩ x' x s₀ hx (by
    intro w hw
    have := hs w hw.1 hw.2
    rw [interior_inter, interior_inter] at this
    exact ⟨this.1.1, this.1.2, this.2⟩)
  refine ⟨s, fun w hw₀ => ⟨h1 hw₀, fun hw => ?_⟩⟩
  have := h2 (show w ∈ ValuationSpaceTower.sublevelSet (G := (Ω.G X).toGerm) (i := 0) K ⟨a, b⟩ x' from ⟨hw₀, hw⟩)
  unfold PointwiseTower.equivalenceLocus
  rw [interior_inter]
  exact this

theorem relativeExtensionInductionPrinciple_of_fillsCubeNearClass (Ω : FrameFamily) (hfill : ∀ X D, (Ω.G X).GluingProperty → (Ω.G X).SliceGluing → (Ω.G X).RationalRankLe D → (Ω.G X).LocalCubeCharts →
    (Ω.G X).InterpolationAlongAdjoinedVariable → (Ω.G X).InteriorModelOfIndependentValues → ∀ i k, i + 2 ≤ k → (Ω.G X).toGerm.FillsCubeNearClass i k) : Ω.RelativeExtensionInductionPrinciple := by
  intro hB hLC hP hS2 hC hSt hRet
  have key : ∀ n m j, ∀ X, Ω.n X = n → Ω.j X = j → Ω.cod X m → Ω.HasRelativeExtension X := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ihn =>
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ihj =>
    intro X₀ hn₀ hj₀ hc₀
    refine hRet X₀ m hc₀ fun X hA hn hj hc => ?_
    replace hn := hn.trans hn₀
    have hL : Ω.RelativeExtensionInLowerCodim X m := fun Y m' h1 h2 h3 => ihm m' (by omega) _ Y (h1.trans hn) rfl h3
    have hS : Ω.RelativeExtensionForSmallerInvariants X m := by
      rintro Y (h | ⟨h1, h2, h3⟩)
      · exact ihn _ (hn ▸ h) _ _ Y rfl rfl (Ω.cod_dim Y)
      · exact ihj _ (by omega) Y (h1.trans hn) rfl h3
    obtain ⟨g1, g2, g3⟩ := hB X
    have gs : (Ω.G X).toGerm.StrongGluingProperty := by
      intro K φ b c s t q _ _ _ _ _ _ hq
      exact absurd hq (Ω.noPrinc X _ _ _ _)
    exact hasRelativeExtensionOnIrrationalWall_of_idealsResolved Ω X (ValuationSpaceTower.idealsResolvedOfGeometricInputs _ (PointwiseTower.gluingProperty_toGerm g1) gs (PointwiseTower.sliceGluing_toGerm g2) _
      (PointwiseTower.wallsEmptyOfDimLe_of_rationalRankLe g3) (hC X m hA hc hS) (hP X m hc hL)
      (hfill X _ g1 g2 g3 (hLC X hA) (hS2 X m hc hL) (hSt X m hc hS)) 1 le_rfl).2
  exact fun X => key _ _ _ X rfl rfl (Ω.cod_dim X)

end Desingularization.LogResolution.FFiniteRings.PDegree.CubeVariables.FrameFamily
