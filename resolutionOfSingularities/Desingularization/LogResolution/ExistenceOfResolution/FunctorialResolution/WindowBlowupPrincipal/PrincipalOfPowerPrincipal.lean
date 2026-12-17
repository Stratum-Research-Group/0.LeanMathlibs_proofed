import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupPrincipal.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.ChartDenominators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.Definitions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupPrincipal.PrincipalOfPowerPrincipal
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupPrincipal.locally_principal_of_power_principal {W : Scheme.{u}} (I : W.IdealSheafData) (w : W) (d : ℕ) (hd : 0 < d) (U : W.affineOpens)
    (g : Γ(W, U.1)) (hwU : w ∈ U.1) (hg : g ∈ nonZeroDivisors Γ(W, U.1)) (hI : I.ideal U ^ d = Ideal.span {g}) :
    ∃ (U' : W.affineOpens) (f : Γ(W, U'.1)), w ∈ U'.1 ∧ f ∈ nonZeroDivisors Γ(W, U'.1) ∧ I.ideal U' = Ideal.span {f} := by
  have htop := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.span_chartDenominators_eq_top (I.ideal U) d hd g hg hI
  obtain ⟨c, hc, hwc⟩ : ∃ c ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.chartDenominators (I.ideal U) d g, w ∈ W.basicOpen c := by
    by_contra hno
    push Not at hno
    have hz : w ∈ W.zeroLocus (U := U.1) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.chartDenominators (I.ideal U) d g) := by
      rw [Scheme.mem_zeroLocus_iff]; exact hno
    rw [← Scheme.zeroLocus_span, htop, Scheme.mem_zeroLocus_iff] at hz
    exact hz 1 Submodule.mem_top (by rw [Scheme.basicOpen_one]; exact hwU)
  obtain ⟨a', ha', b', hb', hab'⟩ := hc
  have := U.2.isLocalization_basicOpen c
  have hgS := IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers c) Γ(W, W.basicOpen c) hg
  obtain ⟨hmap, hnz⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.map_eq_span_of_chartDenominators (S := Γ(W, W.basicOpen c)) (I.ideal U) d g c a' b' hg hI
    hd ha' hb' hab' hgS
  refine ⟨W.affineBasicOpen c, _, hwc, hnz, ?_⟩
  rw [← I.map_ideal_basicOpen U c]
  exact hmap

end

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupPrincipal.window_ideal_principal_of_power_principal (p : ℕ) [Fact p.Prime] (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupPrincipal.WindowIdealPowerPrincipalOnBlowup.{u} p) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupRegularity.WindowIdealPrincipalOnBlowup.{u} p := by
  intro s T hT Θ X J K hJ hA hK W ν hν w hw
  obtain ⟨d, U, g, hd, hwU, hg, hI⟩ := h s T hT Θ X J K hJ hA hK W ν hν w hw
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupPrincipal.locally_principal_of_power_principal (J.comap ν) w d hd U g hwU hg hI

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowBlowupPrincipal.PrincipalOfPowerPrincipal
