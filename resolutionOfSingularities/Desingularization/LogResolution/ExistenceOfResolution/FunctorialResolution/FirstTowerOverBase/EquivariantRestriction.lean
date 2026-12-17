import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ChartCompositions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ChartPointsOnOpens
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.MoveEquivariance
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.SameUntiltPoints
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.EquivariantRestriction
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.isImagePoint_id_chartCompOpen {V W : Scheme.{u}} (ι : V ⟶ W) [IsOpenImmersion ι] (χW χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (jW : χW.S →+* WittVector p O) (j : χ.S →+* WittVector p O) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (𝟙 V) χW jW χ j) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (𝟙 W) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χW ι) jW (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ ι) j := by
  obtain ⟨h, e⟩ := h
  refine ⟨h, ?_⟩
  rw [Category.comp_id, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltPoint_chartCompOpen, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltPoint_chartCompOpen, ← e]
  simp only [Category.assoc, Category.id_comp]
  rfl

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.isStrict_chartCompOpen {V W : Scheme.{u}} (ι : V ⟶ W) [IsOpenImmersion ι] (π : W.IdealSheafData)
    (χW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (h : χW.IsStrict ((π.comap ι).comap (𝟙 V)) (fun _ : Unit => (((π.comap ι).comap (𝟙 V)).support : Set V))) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χW ι).IsStrict (π.comap (𝟙 W)) (fun _ : Unit => ((π.comap (𝟙 W)).support : Set W)) := by
  rw [Scheme.IdealSheafData.comap_id] at h ⊢
  obtain ⟨h1, h2⟩ := h
  refine ⟨?_, fun n => ?_⟩
  · show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap (χW.c ≫ ι)) = _
    rw [Scheme.IdealSheafData.comap_comp]
    exact h1
  · obtain ⟨L, hL, e⟩ := h2 n
    refine ⟨L, hL, ?_⟩
    show (χW.c ≫ ι).base ⁻¹' (π.support : Set W) = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp]
    rw [Scheme.IdealSheafData.support_comap] at e
    exact e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.equivariant_restrict_open {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V}
    (ι : X'.V ⟶ X.V) [IsOpenImmersion ι] (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X' ι) (hE : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant Bs X ρ (𝟙 X.V)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsMoveEquivariant Bs X' (ι ≫ ρ) (𝟙 X'.V) := by
  have hπ' : X'.π = X.π.comap ι := hM.1.2.1
  intro O _ _ _ Vp hAC hSF χ L γ hχ χ' L' γ' hχ' j j' hj hj' hmv
  obtain ⟨χB, LB, γB, jB, jB', hB, hoB, hjB, hjB', hP, hQ, hSC, hd⟩ := hmv
  have hmv' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsSmallBaseMove Vp Bs X ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ ι) j (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ' ι) j' := by
    refine ⟨χB, LB, γB, jB, jB', hB, hoB, hjB, hjB', (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.isImagePoint_comp_iff ι ρ χ j χB jB).1 hP,
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.isImagePoint_comp_iff ι ρ χ' j' χB jB').1 hQ, hSC, ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltIdealNorm_chartCompOpen, ← hπ']
    exact hd
  obtain ⟨w, hw, hw', hmono⟩ := hE O Vp hAC hSF (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ ι) L γ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.isStrictLayered_chartCompOpen hM hχ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ' ι) L' γ'
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.isStrictLayered_chartCompOpen hM hχ') j j' hj hj' hmv'
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hj.2
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.isLocalRing_quotient_distinguished Vp _ hj'.2
  set z := IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)})
  set z' := IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {j' (χ'.C.equation p)})
  have cen : ∀ (χ₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p) (j₀ : χ₀.S →+* WittVector p O) [IsLocalRing (WittVector p O ⧸ Ideal.span {j₀ (χ₀.C.equation p)})],
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsCenterOfLift (𝟙 X.V) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ₀ ι) j₀) w →
      ι.base ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ₀ j₀).base (IsLocalRing.closedPoint _)) = w := by
    intro χ₀ j₀ _ hc
    obtain ⟨P', hP', hcl⟩ := hc
    rw [Category.comp_id] at hP'
    rw [← hcl (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {j₀ (χ₀.C.equation p)}))
      (IsLocalRing.isClosed_singleton_closedPoint (WittVector p O ⧸ Ideal.span {j₀ (χ₀.C.equation p)})), hP', _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltPoint_chartCompOpen]
    rfl
  have e1 := cen χ j hw
  have e2 := cen χ' j' hw'
  have hinj := ι.isOpenEmbedding.injective
  refine ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).base z, ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j, Category.comp_id _, fun x hx => by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.eq_closedPoint_of_isClosed x hx]⟩,
    ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ' j', Category.comp_id _, fun x hx => by
      rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerStartOverBase.eq_closedPoint_of_isClosed x hx]; exact hinj (e2.trans e1.symm)⟩, ?_⟩
  intro χW hst jW jW' hjW hjW' hIW hIW' hSCW l hl
  rw [hπ'] at hst
  exact hmono (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χW ι) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.isStrict_chartCompOpen ι X.π χW hst) jW jW' hjW hjW' (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.isImagePoint_id_chartCompOpen ι χW χ jW j hIW)
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.isImagePoint_id_chartCompOpen ι χW χ' jW' j' hIW') hSCW l hl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.EquivariantRestriction
