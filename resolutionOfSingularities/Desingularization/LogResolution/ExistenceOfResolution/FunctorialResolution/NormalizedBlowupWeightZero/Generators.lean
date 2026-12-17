import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.Lifts
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.NormalizationToSubscheme
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.CoactionGenerators
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.GeneratedSubring
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.RootedGrading
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.TwistedRingMap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.MonomialSections
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.RootedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstructionSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.Generators
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.generator_weight_zero (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (hUp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E D.Er D.q D.t) (U : E.EE.affineOpens)
    (hU : IsAffineOpen (D.q ⁻¹ᵁ U.1)) (g : Γ(E.EE, U.1)) (a : ℕ) (b : ℤ) (hab : (a : ℤ) - (D.Er.r0 : ℤ) * b = 0) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection D.Er D.q (U := ⟨D.q ⁻¹ᵁ U.1, hU⟩) rfl g a b ∈ (D.q.app U.1).hom.range := by
  have hr := D.Er.r0_pos
  have hb : 0 ≤ b := by
    by_contra hneg
    push Not at hneg
    have : (D.Er.r0 : ℤ) * b < 0 := mul_neg_of_pos_of_neg (by exact_mod_cast hr) hneg
    omega
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hb
  have ha : a = D.Er.r0 * n := by exact_mod_cast (by linarith : (a : ℤ) = (D.Er.r0 : ℤ) * n)
  subst ha
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generator_eq]
  have hqT : D.q.appTop E.T = D.Er.T' ^ D.Er.r0 * D.Er.w := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.JetNormsOnRootTorsor.rootTorsor_pulls_back_boundary_equation E D.Er D.q D.t hUp.1]; rfl
  refine ⟨g * E.EE.presheaf.map (homOfLE le_top).op E.T ^ n, ?_⟩
  rw [map_mul, map_pow, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.app_restrict_top, hqT, zpow_natCast, Units.val_pow_eq_pow_val,
    IsUnit.unit_spec, map_mul, mul_pow, map_pow, map_pow]
  rw [← pow_mul, mul_assoc]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.appLE_eq_pullback (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (U : E.EE.affineOpens) (V : D.Nu.Opens) (h : V ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient D ⁻¹ᵁ U.1)
    (y : Γ(E.EE, U.1)) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient D).appLE U.1 V h y =
      D.Nu.presheaf.map (homOfLE h).op ((D.ν ≫ D.Er.I.subschemeι).app (D.q ⁻¹ᵁ U.1) (D.q.app U.1 y)) := by
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.weight_zero_mem_range (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatum κ E) (hUp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.IsRootTorsorOfSameCodim E D.Er D.q D.t)
    (hHom : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.torsorGrading D.Er D.q) D.gN (D.ν ≫ D.Er.I.subschemeι)) (U : E.EE.affineOpens) (V : D.Nu.affineOpens)
    (hV : V.1 = (D.ν ≫ D.Er.I.subschemeι) ⁻¹ᵁ (D.q ⁻¹ᵁ U.1)) (hVs : V ∈ D.gN.St) [GradedRing (D.gN.wt V)]
    (x : Γ(D.Er.EE, D.q ⁻¹ᵁ U.1)) :
    (DirectSum.decompose (D.gN.wt V) (D.Nu.presheaf.map (homOfLE hV.le).op
      ((D.ν ≫ D.Er.I.subschemeι).app (D.q ⁻¹ᵁ U.1) x)) 0 : Γ(D.Nu, V.1)) ∈
      ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient D).appLE U.1 V.1 hV.le).hom.range := by
  have := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.isAffineHom_and_surjective hUp).1
  have hU : IsAffineOpen (D.q ⁻¹ᵁ U.1) := U.2.preimage D.q
  let φ : Γ(D.Er.EE, D.q ⁻¹ᵁ U.1) →+ Γ(D.Nu, V.1) := AddMonoidHom.mk' (fun x =>
    (DirectSum.decompose (D.gN.wt V) (D.Nu.presheaf.map (homOfLE hV.le).op
      ((D.ν ≫ D.Er.I.subschemeι).app (D.q ⁻¹ᵁ U.1) x)) 0 : Γ(D.Nu, V.1))) (fun x y => by
        simp only [map_add, DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add])
  have key : AddSubgroup.closure (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.generators D.Er D.q U hU) ≤
      ((((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.normalizationToAmbient D).appLE U.1 V.1 hV.le).hom.range).toAddSubgroup.comap φ) := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨g, a, b, rfl⟩
    have hmem : D.Nu.presheaf.map (homOfLE hV.le).op ((D.ν ≫ D.Er.I.subschemeι).app (D.q ⁻¹ᵁ U.1)
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection D.Er D.q (U := ⟨D.q ⁻¹ᵁ U.1, hU⟩) rfl g a b)) ∈
        D.gN.wt V ((a : ℤ) - (D.Er.r0 : ℤ) * b) :=
      hHom.2 ⟨D.q ⁻¹ᵁ U.1, hU⟩ ⟨U, rfl⟩ V hVs hV.le ((a : ℤ) - (D.Er.r0 : ℤ) * b) _
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightGrading.monomialSection_mem_weight D.Er D.q (U := ⟨D.q ⁻¹ᵁ U.1, hU⟩) rfl g a b _ rfl)
    simp only [SetLike.mem_coe, AddSubgroup.mem_comap, Subring.mem_toAddSubgroup, φ, AddMonoidHom.mk'_apply]
    by_cases hl : (a : ℤ) - (D.Er.r0 : ℤ) * b = 0
    · rw [hl] at hmem
      rw [DirectSum.decompose_of_mem_same _ hmem]
      obtain ⟨y, hy⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.generator_weight_zero D hUp U hU g a b hl
      refine ⟨y, ?_⟩
      rw [← hy]
      exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.appLE_eq_pullback D U V.1 hV.le y
    · rw [DirectSum.decompose_of_mem_ne _ hmem hl]
      exact Subring.zero_mem _
  exact key (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RootedSetupGrading.mem_generatedSubring hUp U hU x)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupWeightZero.Generators
