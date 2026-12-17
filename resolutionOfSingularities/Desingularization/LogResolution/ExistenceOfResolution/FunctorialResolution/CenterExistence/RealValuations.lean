import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.CenteredValuations
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.DenseIsomorphismLocus
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.Flatness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.NonvanishingIntegers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.RegularityOffCenter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowColors.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.ProjectiveModels.RegularLocalRingNormal
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.RealValuations
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NNReal

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.natCast_stalk_ne_zero {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (K : X.V.IdealSheafData) {W : Scheme.{u}} (ν : W ⟶ X.V)
    (hν : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K) (w : W) : ((p : ℕ) : W.presheaf.stalk w) ≠ 0 := by
  obtain ⟨-, -, -, hflat, hreg, -, -⟩ := X.crs
  have : Flat X.str := hflat
  have hdomV : ∀ x : X.V, IsDomain (X.V.presheaf.stalk x) := fun x => by
    have : IsRegularLocalRing (X.V.presheaf.stalk x) := hreg x
    exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.NormalizationAndResolution.regularLocalRingIsNormalDomain _).1
  have : IsReduced X.V := isReduced_of_isReduced_stalk _
  obtain ⟨D, hD, hDi⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.exists_dense_open_stalkMap_isIso hν
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.natCast_stalk_ne_zero_of_dense_iso ν p (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupFacts.natCast_stalk_ne_zero_of_flat p X.str) D hD
    (fun w hw => (hDi w hw).1) w

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.exists_real_valuation_at {s : ℕ} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s) (K : X.V.IdealSheafData) {W : Scheme.{u}} (ν : W ⟶ X.V)
    (hν : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup ν K) [IsLocallyNoetherian W] (U' : W.Opens) (w : W) (hw : w ∈ U') :
    ∃ wR : Valuation Γ(W, U') ℝ≥0, (∀ a, wR a ≤ 1) ∧ (∀ a, wR a < 1 ↔ w ∉ W.basicOpen a) ∧
      wR ((p : ℕ) : Γ(W, U')) ≠ 0 := by
  have hp := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.natCast_stalk_ne_zero X K ν hν w
  obtain ⟨B, b, ν', hb, hνb, hfin, hnorm, -⟩ := hν
  have : IsDomain (W.presheaf.stalk w) := (hnorm w).1
  obtain ⟨v, hv1, hv0, hvm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.exists_valuation_centered_local (W.presheaf.stalk w)
  let g : Γ(W, U') →+* FractionRing (W.presheaf.stalk w) :=
    (algebraMap (W.presheaf.stalk w) (FractionRing (W.presheaf.stalk w))).comp (W.presheaf.germ U' w hw).hom
  refine ⟨v.comap g, fun a => hv1 _, fun a => ?_, ?_⟩
  · rw [Valuation.comap_apply, Scheme.mem_basicOpen W a w hw]
    show v (algebraMap _ _ ((W.presheaf.germ U' w hw).hom a)) < 1 ↔ _
    rw [hvm, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  · rw [Valuation.comap_apply]
    intro h0
    have h1 := hv0 _ h0
    simp only [g, map_natCast] at h1
    exact hp (IsFractionRing.injective _ (FractionRing (W.presheaf.stalk w)) (by rw [map_natCast, map_zero]; exact h1))

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterExistence.RealValuations
