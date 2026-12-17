import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModels.ComparisonRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfNormalCrossings.SncOfNormalCrossings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.LogCoordinateUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.ChartModelRing.ChartModelRing
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitsAtModelPoints.StalkUnits
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.Definitions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.GoodLocusPrincipality
open AlgebraicGeometry CategoryTheory Topology

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.exists_lift_to_chart_preimage {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    {V W : Scheme.{u}} (ν : W ⟶ V) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) [IsOpenImmersion χ.c] (j : χ.S →+* WittVector p O)
    (P' : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) ⟶ W) (hP : P' ≫ ν = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j) :
    ∃ Q : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})) ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TubeChartModels.chartPreimage ν χ,
      Q ≫ (ν ⁻¹ᵁ χ.c.opensRange).ι = P' := by
  have hrange : Set.range P'.base ⊆ Set.range (ν ⁻¹ᵁ χ.c.opensRange).ι.base := by
    rintro _ ⟨x, rfl⟩
    refine ⟨⟨P'.base x, ?_⟩, rfl⟩
    have hx : ν.base (P'.base x) = (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base x := by rw [← hP]; rfl
    show ν.base (P'.base x) ∈ χ.c.opensRange
    rw [hx, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint]
    exact ⟨_, rfl⟩
  exact ⟨IsOpenImmersion.lift (ν ⁻¹ᵁ χ.c.opensRange).ι P' hrange, IsOpenImmersion.lift_fac _ _ _⟩

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {S : Scheme.{u}} [IsIntegral S]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.ne_zero_of_goodLoc_generic (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) {ι : Type} (B : ι → Set S) (g : K)
    (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.IsSimpleNormalCrossingAt S B (genericPoint S)) (hU : ∀ y', _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (M.point y') g ↔ ∀ n, y' ∉ B n) : g ≠ 0 := by
  obtain ⟨-, m, z, -, hdim, σ, -, -⟩ := hG
  have hF : ringKrullDim (S.presheaf.stalk (genericPoint S)) = 0 :=
    @ringKrullDim_eq_zero_of_field S.functionField _
  rw [hF] at hdim
  have hm : m = 0 := by exact_mod_cast hdim.symm
  subst hm
  have hno : ∀ n, genericPoint S ∉ B n := fun n hn => (σ ⟨n, hn⟩).elim0
  exact ((hU _).mpr hno).2.1

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.isStrictNormalCrossingsPrincipal_of_goodLoc [IsNoetherianRing k] (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S k K) {ι : Type} (B : ι → Set S)
    (hB : ∀ n, IsClosed (B n)) (y : S) (hG : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupGoodPoints.IsSimpleNormalCrossingAt S B y) (f : Γ(S, ⊤)) (g : K) (hg0 : g ≠ 0)
    (hφ : ∀ y', M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y').hom (S.presheaf.germ ⊤ y' trivial f)) = g)
    (hU : ∀ y', _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (M.point y') g ↔ ∀ n, y' ∉ B n) (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K) (hπ : π (M.point y) = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn (M.point y) {g}) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsStrictNormalCrossingsPrincipal π (M.point y) := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  let U : S.affineOpens := ⟨V, hV⟩
  let f' : Γ(S, U.1) := (S.presheaf.map (homOfLE le_top : U.1 ⟶ ⊤).op).hom f
  have hgerm : S.presheaf.germ U.1 y hyV f' = S.presheaf.germ ⊤ y trivial f :=
    TopCat.Presheaf.germ_res_apply S.presheaf (homOfLE le_top : U.1 ⟶ ⊤) y hyV f
  haveI : Nonempty U.1 := ⟨⟨y, hyV⟩⟩
  have hnz : f' ∈ nonZeroDivisors Γ(S, U.1) := by
    apply mem_nonZeroDivisors_of_ne_zero
    intro h0
    apply hg0
    rw [← hφ y, ← hgerm]
    show M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField y).hom ((S.presheaf.germ U.1 y hyV).hom f')) = 0
    rw [h0, map_zero, map_zero, map_zero]
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SncOfNormalCrossings.snc_of_normal_crossings k K S M B y hG U f' hyV hnz ?_ π ?_
  · intro y' h
    rw [show (S.presheaf.germ U.1 y hyV).hom f' = (S.presheaf.germ ⊤ y trivial).hom f from hgerm,
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitsAtModelPoints.isUnit_stalkSpecializes_iff_exists_inverse_in_modelPoint k K S M y y' h, hφ y, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.exists_mul_eq_one_iff_isUnitIn (by rw [← hφ y']; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.mem_pt_toFunctionField M y' _), hU y']
    constructor
    · intro h'
      push Not at h'
      obtain ⟨n, hn⟩ := h'
      exact ⟨n, h.mem_closed (hB n) hn, hn⟩
    · rintro ⟨n, -, hn⟩ h'
      exact h' n hn
  · rw [hπ]
    congr 2
    rw [hgerm, hφ y]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TransverseColours.GoodLocusPrincipality
