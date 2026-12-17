import Desingularization.FunctorialResolution.CanonicalBlowupTower.IsoLocus
import Desingularization.FunctorialResolution.CanonicalBlowupTower.MaximalPoints
import Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.LocalStages
import Desingularization.HironakaResolution.Blowup.AffineBlowup
import Desingularization.HironakaResolution.Blowup.AffineBlowupCartier
import Desingularization.HironakaResolution.Blowup.AffineBlowupUniversal
import Desingularization.HironakaResolution.Blowup.BlowupBasic
import Desingularization.HironakaResolution.Blowup.BlowupExistence
import Desingularization.HironakaResolution.Blowup.BlowupIntegral
import Desingularization.HironakaResolution.Blowup.BlowupIsoOffCenter
import Desingularization.HironakaResolution.Blowup.BlowupOpenCover
import Desingularization.HironakaResolution.Blowup.BlowupProper
import Desingularization.HironakaResolution.Blowup.BlowupProperties
import Desingularization.HironakaResolution.BlowupUniversalProperty
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.TowerOfBlowups
namespace Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.BlowupProperties
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.isBlowupAlong_of_isBlowup {X X' : Scheme.{u}} {π : X' ⟶ X} {I : X.IdealSheafData} (h : _root_.Desingularization.Blowup.IsBlowupAlongIdealSheaf π I) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsBlowupAlong π I := h

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.exists_not_mem_support_of_isLocallyPrincipal {T : Scheme.{u}} (I : T.IdealSheafData) (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsLocallyPrincipalNonZeroDivisor I)
    (t : T) : ∃ t' : T, t' ∉ I.support := by
  by_contra h
  push Not at h
  obtain ⟨U, f, htU, hf, hI⟩ := hC t
  have hU : IsAffineOpen U.1 := U.2
  have hfI : f ∈ I.ideal U := by rw [hI]; exact Ideal.subset_span rfl
  have hbot : PrimeSpectrum.basicOpen f = ⊥ := by
    rw [← hU.fromSpec_preimage_basicOpen]
    refine eq_bot_iff.mpr fun P hP => absurd hP ?_
    intro hP
    have hPU : hU.fromSpec P ∈ U.1 := by
      have := hU.range_fromSpec
      rw [Set.ext_iff] at this
      exact (this _).mp (Set.mem_range_self P)
    have hz := (Scheme.IdealSheafData.mem_support_iff_of_mem hPU).mp (h _)
    exact (Scheme.mem_zeroLocus_iff _ _ _).mp hz f hfI hP
  obtain ⟨n, hn⟩ := (PrimeSpectrum.basicOpen_eq_bot_iff f).mp hbot
  have h0 : (0 : Γ(T, U.1)) ∈ nonZeroDivisors Γ(T, U.1) := hn ▸ pow_mem hf n
  have h1 : (1 : Γ(T, U.1)) = 0 := by simpa using (mem_nonZeroDivisors_iff.mp h0).1 1 (by simp)
  have h2 : (1 : T.presheaf.stalk t) = 0 := by
    have := congrArg (T.presheaf.germ U.1 t htU).hom h1
    rwa [map_one, map_zero] at this
  exact one_ne_zero h2

theorem _root_.Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.blowup_integral_noetherian_maximal_points {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (hI : (I.support : Set X) ≠ Set.univ) :
    IsIntegral (_root_.Desingularization.Blowup.blowup I) ∧ IsLocallyNoetherian (_root_.Desingularization.Blowup.blowup I) ∧
      ∀ z : _root_.Desingularization.Blowup.blowup I, _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.IsMaximalPoint z → _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.IsMaximalPoint (_root_.Desingularization.Blowup.blowup.proj I z) := by
  have hb := _root_.Desingularization.Blowup.blowup.isBlowupAlongIdealSheaf_proj I
  obtain ⟨hint, Ω, -, hd, hiso⟩ := _root_.Desingularization.Blowup.isIntegral_and_exists_dense_isIso_restrict X _ (_root_.Desingularization.Blowup.blowup.proj I) I hb hI
  have : LocallyOfFiniteType (_root_.Desingularization.Blowup.blowup.proj I) := _root_.Desingularization.Blowup.locallyOfFiniteType_of_isBlowupAlongIdealSheaf hb
  have hln : IsLocallyNoetherian (_root_.Desingularization.Blowup.blowup I) :=
    LocallyOfFiniteType.isLocallyNoetherian (_root_.Desingularization.Blowup.blowup.proj I)
  refine ⟨hint, hln, fun z hz => ?_⟩
  have hzΩ : z ∈ _root_.Desingularization.Blowup.blowup.proj I ⁻¹ᵁ Ω :=
    _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.mem_of_isMaximalPoint_of_mem_closure (_root_.Desingularization.Blowup.blowup.proj I ⁻¹ᵁ Ω).isOpen hz
      (by rw [hd.closure_eq]; trivial)
  exact _root_.Desingularization.FunctorialResolution.CanonicalBlowupTower.isMaximalPoint_of_isIso_restrict _ Ω hzΩ hz

end

end Desingularization.FunctorialResolution.PositiveCharacteristic.ExceptionalColorInvariance.BlowupProperties
