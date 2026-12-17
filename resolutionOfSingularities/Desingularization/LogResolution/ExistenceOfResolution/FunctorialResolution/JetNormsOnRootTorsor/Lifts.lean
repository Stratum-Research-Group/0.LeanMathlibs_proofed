import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.UntiltPointImages
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.NormSets
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowDataSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.Lifts
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.sub_mem_span_of_mk_eq {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) {a b : χ.S}
    (h : Ideal.Quotient.mk (Ideal.span {χ.C.equation p}) a = Ideal.Quotient.mk _ b) :
    j a - j b ∈ Ideal.span {j (χ.C.equation p)} := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton'] at h
  obtain ⟨c, hc⟩ := h
  rw [Ideal.mem_span_singleton']
  exact ⟨j c, by rw [← map_sub, ← hc, map_mul]⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.functionNorm_eq_of_lift (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O)
    (f : Γ(V, ⊤)) (Tl : χ.S) (h : χ.IsLiftOfSection f Tl) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm Vp χ j f = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.functionUntiltNorm
  have : {r | ∃ Tl' : χ.S, χ.IsLiftOfSection f Tl' ∧ r = _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl')} =
      {_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm Vp (j (χ.C.equation p)) (j Tl)} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨Tl', h', rfl⟩
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UntiltQuotientNorm.norm_congr_mod
      apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.sub_mem_span_of_mk_eq χ j
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart.IsLiftOfSection at h h'
      rw [← h, ← h']
    · rintro rfl
      exact ⟨Tl, h, rfl⟩
  rw [this, csSup_singleton]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.exists_lift {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (f : Γ(V, ⊤)) : ∃ Tl : χ.S, χ.IsLiftOfSection f Tl := by
  obtain ⟨Tl, hTl⟩ := Ideal.Quotient.mk_surjective
    ((Scheme.ΓSpecIso (CommRingCat.of (χ.S ⧸ Ideal.span {χ.C.equation p}))).hom (χ.c.appTop f))
  exact ⟨Tl, hTl.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.untiltPoint_global_section_eq_of_lift {V : Scheme.{u}} (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p) (j : χ.S →+* WittVector p O) (f : Γ(V, ⊤)) (Tl : χ.S)
    (h : χ.IsLiftOfSection f Tl) :
    (Scheme.ΓSpecIso (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))).hom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint χ j).appTop f) =
      Ideal.Quotient.mk _ (j Tl) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.untiltPoint
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality,
    CommRingCat.comp_apply]
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart.IsLiftOfSection at h
  rw [h]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.sub_mem_span_of_isImage {W V : Scheme.{u}} (ρ : W ⟶ V) (χ' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart W p) (j' : χ'.S →+* WittVector p O) (χ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.EtaleLogChart V p)
    (j : χ.S →+* WittVector p O) (hI : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsUntiltPointImage ρ χ' j' χ j) (f : Γ(V, ⊤)) (Tl : χ.S) (Tl' : χ'.S)
    (h : χ.IsLiftOfSection f Tl) (h' : χ'.IsLiftOfSection (ρ.appTop f) Tl') :
    j Tl - j' Tl' ∈ Ideal.span {j (χ.C.equation p)} := by
  obtain ⟨hs, he⟩ := hI
  have e1 := congrArg (fun g => (Scheme.ΓSpecIso (CommRingCat.of (WittVector p O ⧸ Ideal.span {j (χ.C.equation p)}))).hom
    (g.appTop f)) he
  simp only at e1
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.untiltPoint_global_section_eq_of_lift χ j f Tl h, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, ← CommRingCat.comp_apply,
    Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.untiltPoint_global_section_eq_of_lift χ' j' _ Tl' h'] at e1
  rw [← Ideal.Quotient.eq]
  rw [← e1]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.rootTorsor_pulls_back_boundary_equation (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (Er : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootedSetup.{u} p) (q : Er.EE ⟶ E.EE)
    (t : Er.EE ⟶ Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.RootTorsorRing.{u} p))) (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOf E Er q t) : q.appTop E.T = Er.boundaryFunction := by
  obtain ⟨hP, hT', hw, -, -⟩ := hU
  have e := congrArg (fun g => g.appTop ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))).inv
    Polynomial.X)) hP.w
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at e
  have h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine E).appTop ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))).inv Polynomial.X) = E.T := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.paramToAffineLine
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
    have hn := congrArg (fun g => g Polynomial.X) (congrArg (fun g => (ConcreteCategory.hom g : _ → _))
      (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (Polynomial.eval₂RingHom
        ((Scheme.ΓSpecIso (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))).inv ≫ E.s.appTop).hom E.T))))
    rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hn
    rw [← hn, Scheme.toSpecΓ_appTop]
    simp only [CommRingCat.hom_ofHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    exact CategoryTheory.Iso.inv_hom_id_apply (Scheme.ΓSpecIso Γ(E.EE, ⊤)) E.T
  have h2 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap p Er.r0).appTop ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)))).inv Polynomial.X) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 0 ^ Er.r0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord p 1 := by
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootPowerMap _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorCoord
    rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    simp only [CommRingCat.hom_ofHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
    rw [map_mul (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk.{u} p), map_pow (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.rootTorsorMk.{u} p)]
    rw [map_mul, map_pow]
  rw [h1, h2] at e
  rw [e, map_mul, map_pow, ← hT', ← hw]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.Lifts
