import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.FlatNonZeroDivisors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.NodeChartCover.NodeChartCovers
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.IdealComap
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.GlobalQuotients
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.NonZeroDivisorGerms
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.EtaleUnitRelation
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

open scoped nonZeroDivisors

universe u

section

open Scheme.IdealSheafData in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.exists_local_quotient_of_comap_span_eq {X F : Scheme.{u}} (t : Γ(X, ⊤)) (a b : F ⟶ X)
    (hab : (ofIdealTop (Ideal.span {t})).comap a = (ofIdealTop (Ideal.span {t})).comap b) (pt : F) :
    ∃ (W : F.Opens) (_ : pt ∈ W) (c : Γ(F, W)),
      (F.presheaf.map (homOfLE le_top : W ⟶ ⊤).op).hom (a.appTop t) =
        c * (F.presheaf.map (homOfLE le_top : W ⟶ ⊤).op).hom (b.appTop t) := by
  obtain ⟨Ua, hUa⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_affineOpen_mem (a pt)
  obtain ⟨Ub, hUb⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNeighborhoods.exists_affineOpen_mem (b pt)
  obtain ⟨_, ⟨V, hV, rfl⟩, hptV, hVle⟩ := F.isBasis_affineOpens.exists_subset_of_mem_open
    (show pt ∈ a ⁻¹ᵁ Ua.1 ⊓ b ⁻¹ᵁ Ub.1 from ⟨hUa, hUb⟩) (a ⁻¹ᵁ Ua.1 ⊓ b ⁻¹ᵁ Ub.1).isOpen
  have hVa : V ≤ a ⁻¹ᵁ Ua.1 := hVle.trans inf_le_left
  have hVb : V ≤ b ⁻¹ᵁ Ub.1 := hVle.trans inf_le_right
  have ha := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.ideal_comap_of_le (ofIdealTop (Ideal.span {t})) a Ua ⟨V, hV⟩ hVa
  have hb := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.FlatPullback.ideal_comap_of_le (ofIdealTop (Ideal.span {t})) b Ub ⟨V, hV⟩ hVb
  have heq := congrArg (fun J : F.IdealSheafData => J.ideal ⟨V, hV⟩) hab
  simp only at heq
  rw [ha, hb, ofIdealTop_ideal, ofIdealTop_ideal, Ideal.map_map, Ideal.map_map, Ideal.map_span,
    Ideal.map_span, Set.image_singleton, Set.image_singleton] at heq
  have hra : ∀ (c : F ⟶ X) (U : X.affineOpens) (hc : V ≤ c ⁻¹ᵁ U.1),
      ((c.appLE U.1 V hc).hom.comp (X.presheaf.map (homOfLE le_top : U.1 ⟶ ⊤).op).hom) t =
        (F.presheaf.map (homOfLE le_top : V ⟶ ⊤).op).hom (c.appTop t) := by
    intro c U hc
    rw [← CommRingCat.hom_comp, Scheme.Hom.map_appLE]
    rfl
  rw [hra a Ua hVa, hra b Ub hVb] at heq
  have hmem : (F.presheaf.map (homOfLE le_top : V ⟶ ⊤).op).hom (a.appTop t) ∈
      Ideal.span {(F.presheaf.map (homOfLE le_top : V ⟶ ⊤).op).hom (b.appTop t)} := by
    rw [← heq]; exact Ideal.subset_span rfl
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
  exact ⟨V, hptV, c, hc.symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.coord_zero_mul_coord_one_eq_natCast (p : ℕ) [Fact p.Prime] (R : ℕ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0 * _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1 = ((p : ℕ) : Γ(_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R, ⊤)) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord
  rw [← map_mul, ← map_mul]
  have h : Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1) -
      MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))}) (MvPolynomial.X (Sum.inr (0 : Fin 2)) *
        MvPolynomial.X (Sum.inr (1 : Fin 2)) : MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) =
      Ideal.Quotient.mk _ (MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) := by
    rw [Ideal.Quotient.eq]; exact Ideal.subset_span rfl
  have h2 : Ideal.Quotient.mk (Ideal.span {(MvPolynomial.X (Sum.inr 0) * MvPolynomial.X (Sum.inr 1) -
      MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p))}) (MvPolynomial.C ((p : ℕ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) :
        MvPolynomial (Fin R ⊕ Fin 2) (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p)) = ((p : ℕ) : _) := by
    rw [← map_natCast (Ideal.Quotient.mk _) p]
    congr 1
  rw [h]
  erw [h2]
  exact map_natCast _ p

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.eq_zero_of_mul_nonZeroDivisor_germs {F : Scheme.{u}} (y : Γ(F, ⊤))
    (hy : ∀ x : F, (F.presheaf.germ ⊤ x trivial).hom y ∈ (F.presheaf.stalk x)⁰) (g : Γ(F, ⊤))
    (hg : y * g = 0) : g = 0 := by
  apply _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.eq_zero_of_restrict_mul_nonZeroDivisor_germs y hy ⊤ g
  have : (F.presheaf.map (homOfLE le_top : (⊤ : F.Opens) ⟶ ⊤).op).hom y = y := by
    rw [show (homOfLE le_top : (⊤ : F.Opens) ⟶ ⊤) = 𝟙 _ from rfl, op_id, F.presheaf.map_id]; rfl
  rw [this]; exact hg

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.exists_unit_relating_coordinates_of_etale {p : ℕ} [Fact p.Prime] (E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p) (R : ℕ) (e : E.EE ⟶ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R)
    (he : IsOpenImmersion e) (heT : e.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) = E.T) (F : Scheme.{u})
    (a b : F ⟶ E.I.subscheme) (ha : Etale a) (hb : Etale b)
    (hab : (Scheme.IdealSheafData.ofIdealTop (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.restrictedParameter E})).comap a =
      (Scheme.IdealSheafData.ofIdealTop (Ideal.span {_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.restrictedParameter E})).comap b) :
    ∃ v : Γ(F, ⊤), IsUnit v ∧
      (a ≫ E.I.subschemeι ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) =
        v * (b ≫ E.I.subschemeι ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) ∧
      v * (a ≫ E.I.subschemeι ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1) =
        (b ≫ E.I.subschemeι ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1) := by
  have hT : ∀ c : F ⟶ E.I.subscheme,
      (c ≫ E.I.subschemeι ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) = c.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.restrictedParameter E) := by
    intro c
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply, CommRingCat.comp_apply, heT]
    rfl
  have hnz : ∀ (c : F ⟶ E.I.subscheme) [Flat c] (x : F),
      (F.presheaf.germ ⊤ x trivial).hom (c.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.restrictedParameter E)) ∈ (F.presheaf.stalk x)⁰ :=
    fun c _ x => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.germ_app_top_mem_nonZeroDivisors_of_flat c _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.germ_subscheme_mem_nonZeroDivisors E.I E.T E.torsionFree) x
  have : Flat a := inferInstance
  have : Flat b := inferInstance
  obtain ⟨v, hv⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.exists_global_quotient_of_local_quotients (a.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.restrictedParameter E)) (b.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.restrictedParameter E))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.eq_zero_of_restrict_mul_nonZeroDivisor_germs _ (hnz b)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.exists_local_quotient_of_comap_span_eq _ a b hab)
  obtain ⟨w, hw⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.exists_global_quotient_of_local_quotients (b.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.restrictedParameter E)) (a.appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EtaleNodeCharts.restrictedParameter E))
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.eq_zero_of_restrict_mul_nonZeroDivisor_germs _ (hnz a)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.exists_local_quotient_of_comap_span_eq _ b a hab.symm)
  have hvw : v * w = 1 := by
    have h0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.eq_zero_of_mul_nonZeroDivisor_germs _ (hnz a) (v * w - 1) (by
      linear_combination (-1 : Γ(F, ⊤)) * hv - v * hw)
    exact sub_eq_zero.mp h0
  have hp : ∀ c : F ⟶ E.I.subscheme, (c ≫ E.I.subschemeι ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 0) *
      (c ≫ E.I.subschemeι ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1) = ((p : ℕ) : Γ(F, ⊤)) := by
    intro c
    rw [← map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.coord_zero_mul_coord_one_eq_natCast, map_natCast]
  refine ⟨v, isUnit_iff_exists_inv.mpr ⟨w, hvw⟩, by rw [hT, hT]; exact hv, ?_⟩
  have h0 := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.eq_zero_of_mul_nonZeroDivisor_germs _ (hnz b)
    (v * (a ≫ E.I.subschemeι ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1) - (b ≫ E.I.subschemeι ≫ e).appTop (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.coord p R 1))
    (by
      have e1 := hp a
      have e2 := hp b
      rw [hT, hv] at e1
      rw [hT] at e2
      linear_combination e1 - e2)
  exact sub_eq_zero.mp h0

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnitTwistedNodeCharts.EtaleUnitRelation
