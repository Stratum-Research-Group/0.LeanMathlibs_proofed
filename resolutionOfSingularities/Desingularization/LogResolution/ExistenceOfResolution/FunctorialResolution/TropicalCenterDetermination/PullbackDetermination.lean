import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DeterminationConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.RegularStalksAndZeroLoci
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.AffineLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.CenterUniqueness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.IsTropicalFunction.TropicalFunctions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.ResidueEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.ResidueFields
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.TropicalValues
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.HomDetermination
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.PrimeIdealSets
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.PullbackDetermination
open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.localInt_ringHom_ext {S : Type u} [CommRing S] (p : ℕ) [Fact p.Prime] (f g : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* S) : f = g := by
  apply IsLocalization.ringHom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p)
  have h : ((f.comp (algebraMap _ _)).comp ULift.ringEquiv.symm.toRingHom : ℤ →+* S) =
      (g.comp (algebraMap _ _)).comp ULift.ringEquiv.symm.toRingHom := Subsingleton.elim _ _
  ext x
  have := congrArg (fun k : ℤ →+* S => k x.down) h
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.toSpecLocalInt_ext {X : Scheme.{u}} (p : ℕ) [Fact p.Prime] (f g : X ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) :
    f = g := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).inv]
  ext1
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.localInt_ringHom_ext p _ _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isNoetherian_rootedSetup {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) : IsNoetherian E.EE := by
  have : IsNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :=
    IsLocalization.isNoetherianRing (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm)
  have : IsLocallyNoetherian E.EE := by
    have := E.lft
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.isLocallyNoetherian_of_locallyOfFiniteType_noetherian E.s
  have : CompactSpace E.EE := by
    have := E.qc
    exact QuasiCompact.compactSpace_of_compactSpace E.s
  exact ⟨⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.specializes_of_tropical {W : Scheme.{u}} {φ : W.IdealSheafData → ENNReal} {w c : W}
    (hw : ∀ K : W.IdealSheafData, φ K = ⊤ ↔ w ∈ K.support) (hc : ∀ K : W.IdealSheafData, φ K ≠ 0 ↔ c ∈ K.support) :
    w ⤳ c := by
  rw [specializes_iff_forall_open]
  intro O hO hcO
  by_contra hwO
  let O' : W.Opens := ⟨O, hO⟩
  have h1 : w ∈ (Scheme.IdealSheafData.vanishingIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.complementCloseds O')).support := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.support_vanishingIdeal]; exact hwO
  have h2 := (hc _).mp (by rw [(hw _).mpr h1]; exact ENNReal.top_ne_zero)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.support_vanishingIdeal] at h2
  exact h2 hcO

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.ennreal_add_right_cancel {x y B A : ENNReal} (hB : B ≠ ⊤) (h1 : x + B = A) (h2 : y + B = A) : x = y := by
  apply le_antisymm
  · exact (ENNReal.add_le_add_iff_right hB).mp (by rw [h1, h2])
  · exact (ENNReal.add_le_add_iff_right hB).mp (by rw [h1, h2])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropical_eq_of_eq_on_pullbacks (p : ℕ) [Fact p.Prime] : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCentreDetermines.{u} p := by
  intro E W ρ hρ φ φ' hφ hφ' hag w c c' hwD hw hw' hc hc'
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.isNoetherian_of_isModelMap E ρ hρ
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isNoetherian_rootedSetup E
  have hρP := hρ.1
  have : Mono (ρ ∣_ E.EE.basicOpen E.boundaryFunction) := hρ.2
  have hcc : ρ c = ρ c' := by
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalPoints.eq_of_mem_support_iff
    intro J
    have e1 : c ∈ (J.comap ρ).support ↔ ρ c ∈ J.support := by
      rw [Scheme.IdealSheafData.support_comap]; exact Iff.rfl
    have e2 : c' ∈ (J.comap ρ).support ↔ ρ c' ∈ J.support := by
      rw [Scheme.IdealSheafData.support_comap]; exact Iff.rfl
    rw [← e1, ← e2, ← hc, ← hc', hag]
  have hsurj : Function.Surjective (ρ.residueFieldMap w).hom :=
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.residueFieldMap_bijective_of_mono_restrict ρ (E.EE.basicOpen E.boundaryFunction) w hwD).2
  obtain ⟨_, ⟨V0, hV0, rfl⟩, hyV, -⟩ :=
    E.EE.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (ρ c)) isOpen_univ
  let V : E.EE.affineOpens := ⟨V0, hV0⟩
  have hcV : c ∈ ρ ⁻¹ᵁ V.1 := hyV
  have hcV' : c' ∈ ρ ⁻¹ᵁ V.1 := by show ρ c' ∈ V.1; rw [← hcc]; exact hyV
  obtain ⟨_, ⟨U0, hU0, rfl⟩, hcU, hUV⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open hcV (ρ ⁻¹ᵁ V.1).isOpen
  obtain ⟨_, ⟨U1, hU1, rfl⟩, hcU', hUV'⟩ := W.isBasis_affineOpens.exists_subset_of_mem_open hcV' (ρ ⁻¹ᵁ V.1).isOpen
  let U : W.affineOpens := ⟨U0, hU0⟩
  let U' : W.affineOpens := ⟨U1, hU1⟩
  have hwU : w ∈ U.1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.specializes_of_tropical hw hc).mem_open U0.isOpen hcU
  have hwU' : w ∈ U'.1 := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.specializes_of_tropical hw' hc').mem_open U1.isOpen hcU'
  have hxV : ρ w ∈ V.1 := hUV hwU
  have hT := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.isTropicalFunction_tropicalPullback ρ hφ hc hw V U hUV hcU hwU hxV hsurj
  have hTeq' : ∀ a, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback φ ρ V a = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalPullback φ' ρ V a := fun a => hag _
  have hm := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.evaluation_mem_valuationSubring ρ hφ hc hw V U hUV hcU hwU hxV hsurj hT (fun _ => rfl)
  have hm' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.evaluation_mem_valuationSubring ρ hφ' hc' hw' V U' hUV' hcU' hwU' hxV hsurj hT hTeq'
  have hcc' : c = c' := by
    have : IsSeparated (ρ ≫ E.s) := by have := E.sep; infer_instance
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.center_unique_of_separated (ρ ≫ E.s) U U' hcU hwU hcU' hwU' hT.valuationSubring (fun f g => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.toSpecLocalInt_ext p f g) hm hm'
  subst hcc'
  have htv : ∀ s : Γ(W, U.1), _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ U s = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue φ' U s := by
    intro s
    obtain ⟨a, b, hb, h⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.exists_fraction_evaluation ρ w hsurj V hxV U.1 hUV hwU s
    have hb' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.residueEval ρ w V hxV b ≠ 0 := by
      show (ρ.residueFieldMap w).hom ((E.EE.evaluation V.1 (ρ w) hxV).hom b) ≠ 0
      rw [map_ne_zero]
      exact (Scheme.evaluation_ne_zero_iff_mem_basicOpen _ _ _ _).mpr hb
    have r1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_add_tropicalPullback ρ hφ hc hw V U hUV hcU hwU s a b h
    have r2 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropicalValue_add_tropicalPullback ρ hφ' hc' hw' V U hUV hcU hwU s a b h
    rw [← hTeq', ← hTeq'] at r2
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.ennreal_add_right_cancel (hT.ne_top_of_map_ne_zero hb') r1 r2
  have hbot : ∀ ψ : W.IdealSheafData → ENNReal, (∀ K : W.IdealSheafData, ψ K = ⊤ ↔ w ∈ K.support) → ψ ⊥ = ⊤ :=
    fun ψ h => (h ⊥).mpr (by rw [Scheme.IdealSheafData.support_bot]; trivial)
  funext K
  have hnoeth : IsNoetherianRing Γ(W, U.1) := IsLocallyNoetherian.component_noetherian U
  obtain ⟨S, hS⟩ := (IsNoetherian.noetherian (K.ideal U) : (K.ideal U).FG)
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropical_eq_inf_of_span hφ hc U hcU (hbot φ hw) S hS.symm, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.tropical_eq_inf_of_span hφ' hc' U hcU (hbot φ' hw') S hS.symm]
  exact Finset.inf_congr rfl fun s _ => htv s

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TropicalCenterDetermination.PullbackDetermination
