import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.CompatibleModels
import Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.EquivarianceOverIntLocalizations.EquivarianceAtPrime
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.WittLocalization
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.isUnit_intCast_wittVector (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] (n : ℤ)
    (hn : IsUnit ((n : ZMod p))) : IsUnit ((n : WittVector p O)) := by
  have hZp : IsUnit ((n : ℤ_[p])) := by
    by_contra hnu
    have hmem : (n : ℤ_[p]) ∈ IsLocalRing.maximalIdeal ℤ_[p] := hnu
    rw [← PadicInt.ker_toZMod, RingHom.mem_ker, map_intCast] at hmem
    rw [hmem] at hn
    exact not_isUnit_zero hn
  have hW : IsUnit ((n : WittVector p (ZMod p))) := by
    have hmap := hZp.map (WittVector.equiv (p := p)).symm.toRingHom
    simpa using hmap
  have hfin := hW.map (WittVector.map (ZMod.castHom (dvd_refl p) O))
  simpa using hfin

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.intLocalizationToWitt (p : ℕ) [Fact p.Prime] (O : Type u) [CommRing O] [CharP O p] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* WittVector p O :=
  IsLocalization.lift (M := _root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (S := _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)
    (g := (Int.castRingHom (WittVector p O)).comp ULift.ringEquiv.toRingHom) (fun y => by
      obtain ⟨y, hy⟩ := y
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.isUnit_intCast_wittVector p O y.down hy)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.not_isUnit_of_isDistinguished {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
    (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ) : ¬ IsUnit ξ := by
  obtain ⟨a, w, ha, -, rfl⟩ := h
  intro hu
  have hu' := hu.map (WittVector.constantCoeff (p := p) (R := O))
  have hc : WittVector.constantCoeff (WittVector.teichmuller p a + (p : WittVector p O) * w) = a := by
    rw [map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero]
    simp [WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  rw [hc] at hu'
  obtain ⟨b, hb⟩ := hu'.exists_right_inv
  have h1 : Vp.v a * Vp.v b = 1 := by rw [← map_mul, hb, map_one]
  have h2 : Vp.v b ≤ 1 := Vp.le_one b
  have hlt : Vp.v a * Vp.v b < 1 := by
    calc Vp.v a * Vp.v b ≤ Vp.v a := mul_le_of_le_one_right zero_le h2
      _ < 1 := ha
  rw [h1] at hlt
  exact lt_irrefl _ hlt

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.StableEquivariance.WittLocalization
