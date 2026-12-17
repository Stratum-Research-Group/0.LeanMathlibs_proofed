import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.LaurentEvaluation
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.LaurentShear
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.LocalMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.TorsorConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.TorusActionConditions
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.RestrictionCompatibility
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits LaurentPolynomial

universe u

section

variable {X W : Scheme.{u}} (pr : W ⟶ X) (τ : Γ(W, ⊤)ˣ)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.unit_restrict {O O' : W.Opens} (h : O' ≤ O) :
    Units.map ((W.presheaf.map (homOfLE h).op).hom : Γ(W, O) →* Γ(W, O')) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ O) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit τ O' := by
  ext
  simp only [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TowerCoactions.restrictUnit, Units.coe_map, MonoidHom.coe_coe]
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.projection_app_naturality {U U' : X.Opens} (h : U' ≤ U) (hpre : pr ⁻¹ᵁ U' ≤ pr ⁻¹ᵁ U) (a : Γ(X, U)) :
    W.presheaf.map (homOfLE hpre).op (pr.app U a) = pr.app U' (X.presheaf.map (homOfLE h).op a) := by
  have e : pr.app U ≫ W.presheaf.map (homOfLE hpre).op = X.presheaf.map (homOfLE h).op ≫ pr.app U' := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map, Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE]
  exact congrArg (fun g => g.hom a) e

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.evaluation_restrict_monomial (U U' : X.affineOpens) (h : U'.1 ≤ U.1) (hpre : pr ⁻¹ᵁ U'.1 ≤ pr ⁻¹ᵁ U.1)
    (a : Γ(X, U.1)) (l : ℤ) :
    W.presheaf.map (homOfLE hpre).op (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurentEvaluation pr τ U (C a * T l)) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurentEvaluation pr τ U' (C (X.presheaf.map (homOfLE h).op a) * T l) := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurentEvaluation, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurentEvaluation, eval₂_C_mul_T, eval₂_C_mul_T, map_mul, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.projection_app_naturality pr h hpre, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.unit_restrict τ hpre, ← map_zpow, Units.coe_map]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.evaluation_restrict (U U' : X.affineOpens) (h : U'.1 ≤ U.1) (hpre : pr ⁻¹ᵁ U'.1 ≤ pr ⁻¹ᵁ U.1)
    (P : LaurentPolynomial Γ(X, U.1)) :
    W.presheaf.map (homOfLE hpre).op (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurentEvaluation pr τ U P) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurentEvaluation pr τ U' (P.coeff.sum fun l a => C (X.presheaf.map (homOfLE h).op a) * T l) := by
  conv_lhs => rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurent_sum_C_mul_T P]
  rw [map_finsuppSum, map_finsuppSum, map_finsuppSum]
  exact Finsupp.sum_congr fun l _ => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.evaluation_restrict_monomial pr τ U U' h hpre _ l

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.sum_coeff_map_eq {A B : Type u} [CommRing A] [CommRing B] (r : A →+* B) (P : LaurentPolynomial A)
    (Q : LaurentPolynomial B) (hQ : ∀ l, Q.coeff l = r (P.coeff l)) :
    (P.coeff.sum fun l a => C (r a) * T l) = Q := by
  have e : Q.coeff = P.coeff.mapRange r (map_zero r) :=
    Finsupp.ext fun l => by rw [Finsupp.mapRange_apply]; exact hQ l
  conv_rhs => rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurent_sum_C_mul_T Q, e]
  rw [Finsupp.sum_mapRange_index]
  intro l; simp

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.IsRestrictionCompatible (S : Set X.affineOpens) (α : ∀ U : X.affineOpens, Γ(X, U.1) →+* LaurentPolynomial Γ(X, U.1)) :
    Prop :=
  ∀ U ∈ S, ∀ V ∈ S, ∀ h : V.1 ≤ U.1, ∀ (f : Γ(X, U.1)) (l : ℤ),
    (α V (X.presheaf.map (homOfLE h).op f)).coeff l = X.presheaf.map (homOfLE h).op ((α U f).coeff l)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.evaluation_comp_restrict {S : Set X.affineOpens} (α : ∀ U : X.affineOpens, Γ(X, U.1) →+* LaurentPolynomial Γ(X, U.1))
    (hα : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.IsRestrictionCompatible S α) (U : X.affineOpens) (hU : U ∈ S) (V : X.affineOpens) (hV : V ∈ S) (h : V.1 ≤ U.1)
    (hpre : pr ⁻¹ᵁ V.1 ≤ pr ⁻¹ᵁ U.1) :
    CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurentEvaluation pr τ U).comp (α U)) ≫ W.presheaf.map (homOfLE hpre).op =
      X.presheaf.map (homOfLE h).op ≫ CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurentEvaluation pr τ V).comp (α V)) := by
  ext f
  simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom]
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.evaluation_restrict pr τ U V h hpre, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.sum_coeff_map_eq _ _ _ (fun l => hα U hU V hV h f l)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.exists_glue_of_isRestrictionCompatible (hGm : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionLift.IsTrivialTorusTorsor pr τ) (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible)
    (α : ∀ U : X.affineOpens, Γ(X, U.1) →+* LaurentPolynomial Γ(X, U.1)) (hα : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.IsRestrictionCompatible c.charts α) :
    ∃ g : W ⟶ X, ∀ U ∈ c.charts, ∃ h : pr ⁻¹ᵁ U.1 ≤ g ⁻¹ᵁ U.1,
      g.appLE U.1 (pr ⁻¹ᵁ U.1) h = CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurentEvaluation pr τ U).comp (α U)) := by
  obtain ⟨g, hg⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.exists_glue_of_compatible (ι := {U : X.affineOpens // U ∈ c.charts}) (fun i => pr ⁻¹ᵁ i.1.1)
    (fun i => (hGm i.1).1) (fun i => i.1.1) (fun i => i.1.2)
    (fun i => CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.laurentEvaluation pr τ i.1).comp (α i.1)))
    (fun w => by
      obtain ⟨U, hU, hw⟩ := hc.1 (pr w)
      exact ⟨⟨U, hU⟩, hw⟩)
    (fun i j w hi hj => by
      obtain ⟨V, hV, hw, h1, h2⟩ := hc.2.1 i.1 i.2 j.1 j.2 (pr w) hi hj
      exact ⟨⟨V, hV⟩, hw, fun x hx => h1 hx, fun x hx => h2 hx, h1, h2,
        _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.evaluation_comp_restrict pr τ α hα i.1 i.2 V hV h1 _, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.evaluation_comp_restrict pr τ α hα j.1 j.2 V hV h2 _⟩)
  exact ⟨g, fun U hU => hg ⟨U, hU⟩⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.coaction_isRestrictionCompatible (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.IsRestrictionCompatible c.charts c.coaction :=
  fun U hU V hV h f l => hc.2.2.2.2.1 U hU V hV h f l

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.inverse_coaction_isRestrictionCompatible (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.IsRestrictionCompatible c.charts (fun U => (invert : LaurentPolynomial Γ(X, U.1) ≃ₐ[Γ(X, U.1)] _).toRingEquiv.toRingHom.comp
      (c.coaction U)) := by
  intro U hU V hV h f l
  simp only [RingHom.comp_apply]
  change (invert _).coeff l = _
  erw [invert_apply, invert_apply]
  exact hc.2.2.2.2.1 U hU V hV h f (-l)

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TorusActionGluing.RestrictionCompatibility
