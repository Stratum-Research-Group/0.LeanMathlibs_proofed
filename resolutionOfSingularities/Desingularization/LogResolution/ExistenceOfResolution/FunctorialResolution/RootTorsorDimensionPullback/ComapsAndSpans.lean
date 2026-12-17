import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetExponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PullbackConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowDataFromRootedSetup.RootedIdeals
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ComapsAndSpans
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.localIntegers_ringHom_ext {A : Type u} [CommRing A] (a b : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p →+* A) : a = b := by
  have h : ∀ c : ULift.{u} ℤ →+* A, c = (Int.castRingHom A).comp ULift.ringEquiv.toRingHom := by
    intro c
    ext x
    obtain ⟨n⟩ := x
    change c (n : ULift.{u} ℤ) = _
    simp only [map_intCast]
    rfl
  exact IsLocalization.ringHom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.intPrimeToSubmonoid.{u} p) ((h _).trans (h _).symm)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.spec_localIntegers_hom_ext {X : Scheme.{u}} (f g : X ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))) : f = g :=
  ext_to_Spec (CommRingCat.hom_ext (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.localIntegers_ringHom_ext _ _))

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.withCodim (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (c : ℕ) (hc : 1 ≤ c) (h : (Er.I.support : Set Er.EE) = ∅) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p :=
  { Er with
    c := c
    c_pos := hc
    pure := fun x hx _ => by
      exfalso
      have hx' : x ∈ (Er.I.support : Set Er.EE) := hx
      rw [h] at hx'
      exact hx' }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.exists_rootTorsor (hUP1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExistsRootTorsorAndLift.{u} p) (hCU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.CodimEqOfRootTorsor.{u} p) (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (r0 : ℕ) (hr : 1 ≤ r0) :
    ∃ (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ E.EE) (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))),
      Er.r0 = r0 ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E Er q t := by
  obtain ⟨Er, q, t, hr0, hup, -⟩ := hUP1.1 E r0 hr
  by_cases hne : (Er.I.support : Set Er.EE).Nonempty
  · exact ⟨Er, q, t, hr0, hup, hCU E Er q t hup hne⟩
  · have he : (Er.I.support : Set Er.EE) = ∅ := Set.not_nonempty_iff_eq_empty.1 hne
    exact ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.withCodim Er E.c E.c_pos he, q, t, hr0, hup, rfl⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.codim_eq_or_eq_top (hCM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.CodimEqOfRootedSetupHom.{u} p) {Er Er' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} (f' : Er'.EE ⟶ Er.EE)
    (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom (E := Er) (E' := Er') f') : Er'.c = Er.c ∨ Er'.I = ⊤ := by
  by_cases hne : (Er'.I.support : Set Er'.EE).Nonempty
  · exact Or.inl (hCM Er Er' f' hf hne)
  · right
    rw [← Scheme.IdealSheafData.support_eq_bot_iff]
    ext1
    exact Set.not_nonempty_iff_eq_empty.1 hne

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.span_unit_mul {R : Type*} [CommRing R] {v x : R} (hv : IsUnit v) :
    Ideal.span {v * x} = Ideal.span {x} :=
  Ideal.span_singleton_mul_left_unit hv x

section
variable (hPC : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.PrincipalIdealSheafComap.{u}) {Er Er' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p} (f' : Er'.EE ⟶ Er.EE)
  (hf : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootedSetupHom (E := Er) (E' := Er') f')
include hPC hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.comap_boundaryIdeal : Er.boundaryIdeal.comap f' = Er'.boundaryIdeal := by
  obtain ⟨v, hv, he⟩ := hf.2.2.1
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryIdeal _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction
  rw [hPC, he, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.span_unit_mul hv]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.comap_span_rootParameter : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er.T'})).comap f' =
    Scheme.IdealSheafData.ofIdealTop (Ideal.span {Er'.T'}) := by
  obtain ⟨v, hv, he⟩ := hf.2.1
  rw [hPC, he, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.span_unit_mul hv]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.comap_rootIdealPow (N : ℕ) : (Er.paramPowIdeal N).comap f' = Er'.paramPowIdeal N := by
  obtain ⟨v, hv, he⟩ := hf.2.2.1
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.paramPowIdeal _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.boundaryFunction
  rw [hPC, map_pow, he, mul_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.span_unit_mul (hv.pow _)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.comap_interiorIdealPow (N : ℕ) : (Er.idealSupParamPow N).comap f' = Er'.idealSupParamPow N := by
  have h := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.comap_rootIdealPow hPC f' hf N
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.paramPowIdeal at h
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.idealSupParamPow
  rw [Scheme.IdealSheafData.comap_sup, h, hf.2.2.2]

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootTorsorDimensionPullback.ComapsAndSpans
