import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.ActionCondition
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.LaurentEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.LaurentShear
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.RestrictionCompatibility
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorsorConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TorusActionConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.ActionOfCoaction
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.eq_of_primeIdealOf_eq {Y : Scheme.{u}} {V : Y.Opens} (hV : IsAffineOpen V) {x y : Y} (hx : x ∈ V) (hy : y ∈ V)
    (h : (hV.primeIdealOf ⟨x, hx⟩).asIdeal = (hV.primeIdealOf ⟨y, hy⟩).asIdeal) : x = y := by
  have e1 := hV.fromSpec_primeIdealOf ⟨x, hx⟩
  have e2 := hV.fromSpec_primeIdealOf ⟨y, hy⟩
  have : hV.primeIdealOf ⟨x, hx⟩ = hV.primeIdealOf ⟨y, hy⟩ := PrimeSpectrum.ext h
  rw [this] at e1
  exact e1.symm.trans e2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.comap_primeIdealOf_appLE {Y Z : Scheme.{u}} (g : Y ⟶ Z) {U : Z.Opens} (hU : IsAffineOpen U) {P : Y.Opens}
    (hP : IsAffineOpen P) (e : P ≤ g ⁻¹ᵁ U) {x : Y} (hx : x ∈ P) :
    (hP.primeIdealOf ⟨x, hx⟩).asIdeal.comap (g.appLE U P e).hom = (hU.primeIdealOf ⟨g x, e hx⟩).asIdeal :=
  congrArg PrimeSpectrum.asIdeal (IsAffineOpen.comap_primeIdealOf_appLE U hU P hP e hx)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.primeIdealOf_isoSpec_inv_apply {Y : Scheme.{u}} {P : Y.Opens} (hP : IsAffineOpen P) (q : Spec Γ(Y, P)) :
    hP.primeIdealOf (hP.isoSpec.inv q) = q := by
  have e : (hP.isoSpec.inv ≫ hP.isoSpec.hom) q = q := by rw [Iso.inv_hom_id]; rfl
  rw [Scheme.Hom.comp_apply] at e
  exact e

variable {X W : Scheme.{u}} (pr : W ⟶ X) (τ : Γ(W, ⊤)ˣ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.exists_action_of_coaction_of_isGm (hGm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTrivialTorusTorsor pr τ) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible) :
    ∃ act : W ⟶ X, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.IsTorusActionOf c pr act τ := by
  obtain ⟨act, hact⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.exists_glue_of_isRestrictionCompatible pr τ hGm c hc c.coaction (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.coaction_isRestrictionCompatible c hc)
  obtain ⟨act', hact'⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.exists_glue_of_isRestrictionCompatible pr τ hGm c hc _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.inverse_coaction_isRestrictionCompatible c hc)
  have key : ∀ U ∈ c.charts, act ⁻¹ᵁ U.1 ≤ pr ⁻¹ᵁ U.1 := by
    intro U hU w hw
    change act w ∈ U.1 at hw
    change pr w ∈ U.1
    obtain ⟨V, hV, hwV⟩ := hc.1 (pr w)
    obtain ⟨hVa, eVa⟩ := hact V hV
    obtain ⟨hVb, eVb⟩ := hact' V hV
    have hawV : act w ∈ V.1 := hVa hwV
    obtain ⟨W', hW', hw', hW'U, -⟩ := hc.2.1 U hU V hV (act w) hw hawV
    suffices h' : pr w ∈ W'.1 from hW'U h'
    obtain ⟨hPa, hbij⟩ := hGm V
    have hc3 := hc.2.2.1 V hV
    have hc4 := hc.2.2.2.1 V hV
    let E := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurentEvaluation pr τ V
    let eE := RingEquiv.ofBijective E hbij
    let σ : Γ(W, pr ⁻¹ᵁ V.1) →+* Γ(W, pr ⁻¹ᵁ V.1) := (E.comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear (c.coaction V))).comp eE.symm.toRingHom
    have hσE : ∀ x, σ (E x) = E (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear (c.coaction V) x) := fun x => by
      simp only [σ, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
      rw [show E x = eE x from rfl, RingEquiv.symm_apply_apply]
    let Qw := hPa.primeIdealOf ⟨w, hwV⟩
    let y : (pr ⁻¹ᵁ V.1).toScheme := hPa.isoSpec.inv (PrimeSpectrum.comap σ Qw)
    have hy : (hPa.primeIdealOf ⟨y.1, y.2⟩).asIdeal = Qw.asIdeal.comap σ :=
      congrArg PrimeSpectrum.asIdeal (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.primeIdealOf_isoSpec_inv_apply hPa _)
    have hpr : (pr.appLE V.1 (pr ⁻¹ᵁ V.1) le_rfl).hom = E.comp C := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.projection_appLE_eq (τ := τ) V
    have hA : (act.appLE V.1 (pr ⁻¹ᵁ V.1) hVa).hom = E.comp (c.coaction V) := by rw [eVa]; rfl
    have hB : (act'.appLE V.1 (pr ⁻¹ᵁ V.1) hVb).hom =
        E.comp ((invert : LaurentPolynomial Γ(X, V.1) ≃ₐ[Γ(X, V.1)] _).toRingEquiv.toRingHom.comp (c.coaction V)) := by
      rw [eVb]; rfl
    have e1 : pr y.1 = act w := by
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.eq_of_primeIdealOf_eq V.2 (le_rfl (a := pr ⁻¹ᵁ V.1) y.2) hawV ?_
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.comap_primeIdealOf_appLE pr V.2 hPa le_rfl y.2, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.comap_primeIdealOf_appLE act V.2 hPa hVa hwV, hy, hpr, hA, Ideal.comap_comap]
      congr 1
      ext a
      simp only [RingHom.comp_apply]
      rw [hσE]
      exact congrArg E (RingHom.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear_comp_C (c.coaction V)) a)
    have e2 : act' y.1 = pr w := by
      refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.eq_of_primeIdealOf_eq V.2 (hVb y.2) hwV ?_
      rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.comap_primeIdealOf_appLE act' V.2 hPa hVb y.2, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.comap_primeIdealOf_appLE pr V.2 hPa le_rfl hwV, hy, hB, hpr, Ideal.comap_comap]
      congr 1
      ext a
      simp only [RingHom.comp_apply]
      rw [hσE]
      exact congrArg E (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.shear_invert_coaction _ hc3 hc4 a)
    have hyW : y.1 ∈ pr ⁻¹ᵁ W'.1 := by
      change pr y.1 ∈ W'.1
      rw [e1]; exact hw'
    rw [← e2]
    exact (hact' W' hW').1 hyW
  refine ⟨act, fun U hU => ?_⟩
  obtain ⟨hle, eU⟩ := hact U hU
  have h : act ⁻¹ᵁ U.1 = pr ⁻¹ᵁ U.1 := le_antisymm (key U hU) hle
  refine ⟨h, (hGm U).1, (hGm U).2, fun f => ?_⟩
  have := congrArg (fun g => g.hom f) eU
  exact this

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.ActionOfCoaction
