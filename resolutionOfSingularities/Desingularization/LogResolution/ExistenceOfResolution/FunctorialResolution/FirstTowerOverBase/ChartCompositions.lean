import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.OverBaseConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBases
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.PointDescent.ImagePointComposition
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ChartCompositions
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen {V W : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (ι : V ⟶ W) [IsOpenImmersion ι] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p :=
  ⟨χ.n, χ.S, χ.C, χ.c ≫ ι, by have := χ.et; infer_instance⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.isStrictLayered_chartCompOpen {s : ℕ} {X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ι : X'.V ⟶ X.V} [IsOpenImmersion ι] (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X' ι)
    {χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X'.V p} {L : Fin s → Finset (Fin χ.n)} {γ : Fin χ.n → ℕ} (h : χ.IsStrictWithColours X' L γ) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ ι).IsStrictWithColours X L γ := by
  obtain ⟨⟨-, hπ, hB⟩, hT, hr, -⟩ := hM
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  refine ⟨h1, h2, h3, fun i => (h4 i).trans (by rw [hr]), ?_, ?_, h7, fun n => ⟨(h8 n).1, ?_⟩⟩
  · show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (X.π.comap (χ.c ≫ ι)) = _
    rw [Scheme.IdealSheafData.comap_comp, ← hπ]
    exact h5
  · show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (X.Tm.comap (χ.c ≫ ι)) = _
    rw [Scheme.IdealSheafData.comap_comp, ← hT]
    exact h6
  · show (χ.c ≫ ι).base ⁻¹' X.B n = _
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.preimage_comp, ← hB]
    exact (h8 n).2

section
variable {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltPoint_chartCompOpen {V W : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (ι : V ⟶ W) [IsOpenImmersion ι] (j : χ.S →+* WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ ι) j = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j ≫ ι := by
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint, Category.assoc]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.isImagePoint_comp_iff {V W B : Scheme.{u}} (ι : V ⟶ W) [IsOpenImmersion ι] (ρ : W ⟶ B) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j : χ.S →+* WittVector p O) (χB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart B p) (jB : χB.S →+* WittVector p O) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver (ι ≫ ρ) χ j χB jB ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointLiesOver ρ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ ι) j χB jB := by
  have a : ∀ (Z : Scheme.{u}) (f : Z ⟶ V), (f ≫ ι) ≫ ρ = f ≫ ι ≫ ρ := fun _ _ => Category.assoc _ _ _
  constructor
  · rintro ⟨h, e⟩
    refine ⟨h, ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltPoint_chartCompOpen]
    erw [a]
    exact e
  · rintro ⟨h, e⟩
    refine ⟨h, ?_⟩
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltPoint_chartCompOpen] at e
    erw [a] at e
    exact e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.untiltIdealNorm_chartCompOpen (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V W : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (ι : V ⟶ W) [IsOpenImmersion ι]
    (j : χ.S →+* WittVector p O) (J : W.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ ι) j J = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (J.comap ι) := by
  have e : J.comap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.chartCompOpen χ ι).c = (J.comap ι).comap χ.c := Scheme.IdealSheafData.comap_comp _ _ _
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm
  rw [e]
  rfl

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.isIso_restrict_of_range {V W : Scheme.{u}} (ι : V ⟶ W) [IsOpenImmersion ι] (U : W.Opens)
    (h : ∀ x ∈ (U : Set W), x ∈ Set.range ι.base) : IsIso (ι ∣_ U) := by
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  rw [eq_top_iff]
  rintro y -
  obtain ⟨x, hx⟩ := h y.1 y.2
  refine ⟨⟨x, show ι x ∈ (U : Set W) by rw [hx]; exact y.2⟩, ?_⟩
  exact Subtype.ext ((morphismRestrict_base_coe ι U _).trans hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.over_base_restrict_open {sB s : ℕ} {Bs : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowBase.{u} p sB} {X X' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.WindowData.{u} p s} {ρ : X.V ⟶ Bs.X.V}
    (hO : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X ρ) (ι : X'.V ⟶ X.V) [IsOpenImmersion ι] (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsWindowDataHom X X' ι)
    (hoff : ∀ x : X.V, ρ.base x ∉ (Bs.X.π.support : Set Bs.X.V) → x ∈ Set.range ι.base) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsOverBase Bs X' (ι ≫ ρ) := by
  obtain ⟨hs, hπ, ⟨UB, hUB, hiso⟩, JJ, Wm, m, ιm, hN, hsupp, hoi, hfac⟩ := hO
  obtain ⟨⟨-, hπ', -⟩, -, -, hstr⟩ := hM
  refine ⟨by rw [Category.assoc, hs, hstr], by rw [hπ', hπ, Scheme.IdealSheafData.comap_comp], ⟨UB, hUB, ?_⟩,
    JJ, Wm, m, ι ≫ ιm, hN, hsupp, inferInstance, by rw [Category.assoc, hfac]⟩
  have hι : IsIso (ι ∣_ ρ ⁻¹ᵁ UB) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.isIso_restrict_of_range ι _ fun x hx => hoff x (by
    have : ρ.base x ∈ (UB : Set Bs.X.V) := hx
    rw [hUB] at this
    exact this)
  rw [morphismRestrict_comp]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ hι hiso

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FirstTowerOverBase.ChartCompositions
