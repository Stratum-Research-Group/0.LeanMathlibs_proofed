import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.LocalNormalCrossings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.PrincipalComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.GoodPointsOfBlowup
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.isGoodAt_of_isSimpleNormalCrossingAt {X : Scheme.{u}} {ι : Type} {B : ι → Set X} {I : X.IdealSheafData} {x : X}
    (h12 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.IsSimpleNormalCrossingAt X B x)
    (h3 : ∃ (U : X.affineOpens) (f : Γ(X, U.1)), x ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(X, U.1) ∧ I.ideal U = Ideal.span {f})
    (h4 : ∀ x' : X, x' ⤳ x → x' ∈ (I.support : Set X) → ∃ n, x' ∈ B n) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalCrossingsAt X B I x := by
  obtain ⟨hr, m, z, hz, hd, hσ⟩ := h12
  exact ⟨hr, m, z, hz, hd, hσ, h3, h4⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.boundary_principal_on_blowup {p : ℕ} [Fact p.Prime] (hFlat : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.NormalizedBlowupFlatAndBoundaryNowhereDense.{u} p) {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s)
    (K : X.V.IdealSheafData) (hK : (K.support : Set X.V) ⊆ X.π.support) (W : Scheme.{u}) (ν : W ⟶ X.V)
    (hν : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K) (w : W) (hw : w ∈ ((X.π.comap ν).support : Set W)) :
    ∃ (U : W.affineOpens) (f : Γ(W, U.1)), w ∈ U.1 ∧ f ∈ nonZeroDivisors Γ(W, U.1) ∧
      (X.π.comap ν).ideal U = Ideal.span {f} := by
  have hz : ν.base w ∈ (X.π.support : Set X.V) := by
    rw [Scheme.IdealSheafData.support_comap] at hw
    exact hw
  obtain ⟨_, _, _, _, _, _, ⟨U, f, hzU, -, hU⟩, -⟩ := X.crs.2.2.2.2.2.2.2.2.2.2 _ hz
  have hnd := (hFlat s X K hK W ν hν).2
  obtain ⟨_, _, _, _, _, _, hN, _⟩ := hν
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.principal_comap_at X.π ν (fun x => (hN x).1) hnd w U f hzU hU

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.window_blowup_good_of {p : ℕ} [Fact p.Prime] (hLoc : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.WindowColorsLocallySnc.{u} p) (hFlat : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.NormalizedBlowupFlatAndBoundaryNowhereDense.{u} p)
    (hCol : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.WindowColorsClosedCover.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.WindowBlowupGood.{u} p := by
  intro s T hT Θ X J K hJ hA hK W ν hν w hw
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.isGoodAt_of_isSimpleNormalCrossingAt (hLoc s T hT Θ X J K hJ hA hK W ν hν w hw)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.boundary_principal_on_blowup hFlat X K hK.2.1 W ν hν w hw) ?_
  intro x' _ hx'
  rw [← (hCol s T hT Θ X J K hJ hA hK W ν hν).2] at hx'
  obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hx'
  exact ⟨m, hm⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.GoodPointsOfBlowup
