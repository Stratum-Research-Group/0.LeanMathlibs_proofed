import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.Comaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.QuotientNorms
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.UniquenessOfWindowIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.SeminormPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.EtalePushforward
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.pushAlongEtale {X Y : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) (f : Y ⟶ X) [Etale f] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p :=
  ⟨χ.n, χ.S, χ.C, χ.c ≫ f, by have := χ.et; infer_instance⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.chartIdealUntiltNorm_pushAlongEtale {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O)
    {X Y : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) (f : Y ⟶ X) [Etale f] (j : χ.S →+* WittVector p O) (K : X.IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.pushAlongEtale χ f) j K = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j (K.comap f) := by
  show sSup {r | ∃ s : χ.S, Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (K.comap (χ.c ≫ f)) ∧
    r = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) : ℝ)} = _
  rw [Scheme.IdealSheafData.comap_comp]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.isStrict_pushAlongEtale {X Y : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart Y p) (f : Y ⟶ X) [Etale f] (π : X.IdealSheafData) {ι : Type}
    (B : ι → Set X) (hs : χ.IsStrict (π.comap f) (fun n => f ⁻¹' B n)) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.pushAlongEtale χ f).IsStrict π B := by
  obtain ⟨h1, h2⟩ := hs
  refine ⟨?_, fun n => ?_⟩
  · show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (π.comap (χ.c ≫ f)) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) (∏ i, χ.C.coord i ^ χ.C.α i)} : Set _)
    rw [Scheme.IdealSheafData.comap_comp]
    exact h1
  · obtain ⟨L, hL, hLe⟩ := h2 n
    exact ⟨L, hL, hLe⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.isStrict_comap_comp {X Y Z : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart X p) (f : X ⟶ Y) (h : Y ⟶ Z) (π : Z.IdealSheafData)
    {ι : Type} (B : ι → Set Z) (hs : χ.IsStrict (π.comap (f ≫ h)) (fun n => (f ≫ h) ⁻¹' B n)) :
    χ.IsStrict ((π.comap h).comap f) (fun n => f ⁻¹' (h ⁻¹' B n)) := by
  obtain ⟨h1, h2⟩ := hs
  refine ⟨?_, fun n => ?_⟩
  · rw [Scheme.IdealSheafData.comap_comp] at h1
    exact h1
  · obtain ⟨L, hL, hLe⟩ := h2 n
    exact ⟨L, hL, hLe⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.untilt_point_move_domain {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots Vp)
    (hSF : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.SeminormEqEvalZMod Vp) {V W : Scheme.{u}} (π : V.IdealSheafData) {ι : Type} (B : ι → Set V) (χ₁ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (hs₁ : χ₁.IsStrict π B) (f : W ⟶ Spec (CommRingCat.of (χ₁.S ⧸ Ideal.span {χ₁.C.equation p}))) [Etale f]
    (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p) (hs : χ.IsStrict ((π.comap χ₁.c).comap f) (fun n => f ⁻¹' (χ₁.c ⁻¹' B n)))
    (j : χ.S →+* WittVector p O) (hj : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ j) :
    ∃ j₁ : χ₁.S →+* WittVector p O, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp χ₁ j₁ ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.SameUntiltPoint χ₁.asChartOfDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.pushAlongEtale χ f) j₁ j := by
  have hs' : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.pushAlongEtale χ f).IsStrict (π.comap χ₁.c) (fun n => χ₁.c ⁻¹' B n) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.isStrict_pushAlongEtale χ f _ _ hs
  have hj' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsChartUntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.pushAlongEtale χ f) j := hj
  obtain ⟨x, hsp, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.exists_center_mem_boundary Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.pushAlongEtale χ f) _ _ hs' j hj'
  have h₀ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((π.comap χ₁.c).comap χ₁.asChartOfDomain.c) =
      (Ideal.span {Ideal.Quotient.mk (Ideal.span {χ₁.asChartOfDomain.C.equation p}) (∏ i, χ₁.asChartOfDomain.C.coord i ^ χ₁.asChartOfDomain.C.α i)} : Set _) := by
    show _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec ((π.comap χ₁.c).comap (𝟙 _)) = _
    rw [Scheme.IdealSheafData.comap_id]
    exact hs₁.1
  have : IsOpenImmersion χ₁.asChartOfDomain.c := (inferInstance : IsOpenImmersion (𝟙 _))
  obtain ⟨j₁, hCh, hSame⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowIdealUniqueness.move_untilt_point Vp hAC hSF (π.comap χ₁.c) (fun n => χ₁.c ⁻¹' B n) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.pushAlongEtale χ f) hs' j hj'
    x hsp χ₁.asChartOfDomain ⟨(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.pushAlongEtale χ f) j).base x, rfl⟩ h₀
  exact ⟨j₁, hCh, hSame⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartGluingCompatibility.EtalePushforward
