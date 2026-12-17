import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.EquivariantComparisonMap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.LocalWeights
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.RefinementOfStandardOpens
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.isUp_refine {X0 X : Scheme.{u}} {Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} {q : Er.EE ⟶ X0} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible)
    (f : X ⟶ Er.EE) (hu : c.IsWeightedOver Er q f) (U : X.affineOpens) (hU : U ∈ c.charts) (U0 : X0.affineOpens) (x : X)
    (hxU : x ∈ U.1) (hx0 : x ∈ f ⁻¹ᵁ (q ⁻¹ᵁ U0.1)) :
    ∃ U' ∈ c.charts, x ∈ U'.1 ∧ U'.1 ≤ U.1 ∧ U'.1 ≤ f ⁻¹ᵁ (q ⁻¹ᵁ U0.1) := by
  obtain ⟨U1, hU1, U0', -, hx1, hle⟩ := hu.1 x
  obtain ⟨U2, hU2, hx2, h2U, h21⟩ := hc.2.1 U hU U1 hU1 x hxU hx1
  have hx0' : q (f x) ∈ U0'.1 := hle hx1
  obtain ⟨g, hgU0, hxg⟩ :=
    U0'.2.exists_basicOpen_le (V := U0.1) ⟨q (f x), (show q (f x) ∈ U0.1 from hx0)⟩ hx0'
  have hle2 : U2.1 ≤ f ⁻¹ᵁ (q ⁻¹ᵁ U0'.1) := h21.trans hle
  let h : Γ(X, U2.1) := X.presheaf.map (homOfLE hle2).op (f.app _ (q.app U0'.1 g))
  have hh : h ∈ c.weight U2 0 := (hu.2 U0' U2 hU2 hle2).1 g
  have hD : X.basicOpen h = U2.1 ⊓ f ⁻¹ᵁ (q ⁻¹ᵁ X0.basicOpen g) := by
    rw [Scheme.basicOpen_res, Scheme.preimage_basicOpen, Scheme.preimage_basicOpen]
  refine ⟨X.affineBasicOpen h, hc.2.2.2.2.2 U2 hU2 0 h hh, ?_, ?_, ?_⟩
  · change x ∈ X.basicOpen h
    rw [hD]
    exact ⟨hx2, hxg⟩
  · exact (X.basicOpen_le h).trans h2U
  · intro y hy
    have hy' : y ∈ X.basicOpen h := hy
    rw [hD] at hy'
    exact hgU0 hy'.2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.pullback_comp_restrict {X Y Z : Scheme.{u}} (ι : Y ⟶ X) (f : X ⟶ Z) (O : Z.Opens) (z : Γ(Z, O))
    (V2 : X.Opens) (h2 : V2 ≤ f ⁻¹ᵁ O) (Vs V : Y.Opens) (hVs : Vs ≤ ι ⁻¹ᵁ V2) (hVsV : Vs ≤ V)
    (hle : V ≤ (ι ≫ f) ⁻¹ᵁ O) :
    Y.presheaf.map (homOfLE hVsV).op (Y.presheaf.map (homOfLE hle).op ((ι ≫ f).app O z)) =
      Y.presheaf.map (homOfLE hVs).op (ι.app V2 (X.presheaf.map (homOfLE h2).op (f.app O z))) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.presheaf_map_map]
  change ((ι ≫ f).appLE O Vs (hVsV.trans hle)) z = (f.appLE O V2 h2 ≫ ι.appLE V2 Vs hVs) z
  rw [Scheme.Hom.appLE_comp_appLE]

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CoactionCompatibility.RefinementOfStandardOpens
