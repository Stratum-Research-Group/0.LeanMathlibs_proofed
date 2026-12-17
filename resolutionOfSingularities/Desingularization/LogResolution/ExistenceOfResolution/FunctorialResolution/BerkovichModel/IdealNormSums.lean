import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.NormBound
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChartSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.IdealNormSums
open AlgebraicGeometry CategoryTheory

universe u

section

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.exists_add_of_mem_globalIdealOfSpec_sup {R : Type u} [CommRing R] (I I' : (Spec (CommRingCat.of R)).IdealSheafData) {x : R}
    (hx : x ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I ⊔ I')) : ∃ a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec I, ∃ b ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec I', x = a + b := by
  obtain ⟨y, hy, rfl⟩ := hx
  rw [SetLike.mem_coe, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply, Submodule.mem_sup] at hy
  obtain ⟨y₁, h₁, y₂, h₂, rfl⟩ := hy
  exact ⟨_, ⟨y₁, h₁, rfl⟩, _, ⟨y₂, h₂, rfl⟩, map_add _ _ _⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.globalIdealOfSpec_subset_sup {R : Type u} [CommRing R] (I I' : (Spec (CommRingCat.of R)).IdealSheafData) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec I ⊆ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (I ⊔ I') := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨y, ?_, rfl⟩
  rw [SetLike.mem_coe, Scheme.IdealSheafData.ideal_sup, Pi.sup_apply]
  exact Submodule.mem_sup_left hy

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.zero_mem_globalIdealOfSpec {R : Type u} [CommRing R] (I : (Spec (CommRingCat.of R)).IdealSheafData) :
    (0 : R) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec I :=
  ⟨0, Submodule.zero_mem _, map_zero _⟩

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNormSet (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (J : V.IdealSheafData) :
    Set ℝ :=
  {r | ∃ s : χ.S, Ideal.Quotient.mk _ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap χ.c) ∧ r = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) : ℝ)}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNormSet_bddAbove (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (J : V.IdealSheafData) : BddAbove (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNormSet Vp χ j J) := by
  refine ⟨1, ?_⟩
  rintro r ⟨s, -, rfl⟩
  exact_mod_cast _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ExponentModels.uNorm_le_one Vp _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNormSet_nonempty (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (J : V.IdealSheafData) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNormSet Vp χ j J).Nonempty :=
  ⟨_, 0, by rw [map_zero]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.zero_mem_globalIdealOfSpec _, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNorm_le_untiltIdealNorm (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (J : V.IdealSheafData) {s : χ.S} (hs : Ideal.Quotient.mk _ s ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.globalIdealOfSpec (J.comap χ.c)) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) : ℝ) ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J :=
  le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNormSet_bddAbove Vp χ j J) ⟨s, hs, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.map_mem_span_chart_equation {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) {d : χ.S}
    (hd : d ∈ Ideal.span {χ.C.equation p}) : j d ∈ Ideal.span {j (χ.C.equation p)} := by
  rw [Ideal.mem_span_singleton] at hd ⊢
  exact map_dvd j hd

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.untilt_ideal_norm_sup (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltIdealNormSup.{u} p := by
  intro V O _ _ _ Vp χ j hch J J'
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp (j (χ.C.equation p)) hch.2
  have hsup : (J ⊔ J').comap χ.c = J.comap χ.c ⊔ J'.comap χ.c := Scheme.IdealSheafData.comap_sup _ _ _
  apply le_antisymm
  · apply csSup_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNormSet_nonempty Vp χ j _)
    rintro r ⟨s, hs, rfl⟩
    rw [hsup] at hs
    obtain ⟨a, ha, b, hb, hab⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.exists_add_of_mem_globalIdealOfSpec_sup _ _ hs
    obtain ⟨s₁, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨s₂, rfl⟩ := Ideal.Quotient.mk_surjective b
    have hd : s - (s₁ + s₂) ∈ Ideal.span {χ.C.equation p} := by
      rw [← Ideal.Quotient.eq, map_add]; exact hab
    have hc : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s) = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s₁ + j s₂) := by
      apply hN.2.2.2.2.2.2.1
      rw [← map_add, ← map_sub]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.map_mem_span_chart_equation χ j hd
    rw [hc]
    calc (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s₁ + j s₂) : ℝ)
        ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s₁) : ℝ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j s₂)) := by
          exact_mod_cast hN.2.2.1 _ _
      _ ≤ max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltIdealNorm Vp χ j J') :=
          max_le_max (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNorm_le_untiltIdealNorm Vp χ j J ha) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNorm_le_untiltIdealNorm Vp χ j J' hb)
  · apply max_le
    · apply csSup_le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNormSet_bddAbove Vp χ j _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNormSet_nonempty Vp χ j _)
      rintro r ⟨s, hs, rfl⟩
      refine ⟨s, ?_, rfl⟩
      rw [hsup]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.globalIdealOfSpec_subset_sup _ _ hs
    · apply csSup_le_csSup (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNormSet_bddAbove Vp χ j _) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.untiltNormSet_nonempty Vp χ j _)
      rintro r ⟨s, hs, rfl⟩
      refine ⟨s, ?_, rfl⟩
      rw [hsup, sup_comm]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.globalIdealOfSpec_subset_sup _ _ hs

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BerkovichModel.IdealNormSums
