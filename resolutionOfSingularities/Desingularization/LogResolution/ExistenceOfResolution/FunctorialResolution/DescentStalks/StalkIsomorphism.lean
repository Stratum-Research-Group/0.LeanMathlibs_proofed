import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.BoundaryParameter.PulledBackParameter
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentDataPullback.QuasiCompactness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.WeightZeroStalks
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.BoundaryParameterGerm
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.SpecialFiberInput
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.StalkIsomorphism
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.exists_stalk_equiv_weight_zero {p : ℕ} [Fact p.Prime] {κ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TowerConstants} {E : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.EmbeddedSetup.{u} p} (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.DescentDatumWithBlowup κ E) (hOK : X.D.gY.IsGradedCover)
    (qb : X.FS ⟶ X.D.Fb) (x : X.FS) (hinj : Function.Injective (qb.stalkMap x))
    (hR : Set.range (qb.stalkMap x) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.weightZeroStalk X x)
    (U : X.D.U.Ifff.subscheme.affineOpens) (hU : U ∈ X.D.gY.St) (hx : x ∈ X.σ ⁻¹ᵁ U.1)
    (hfr : ∀ s : X.FS.presheaf.stalk x, ∃ a b : Γ(X.D.U.Ifff.subscheme, U.1),
      X.FS.presheaf.germ (X.σ ⁻¹ᵁ U.1) x hx (X.σ.app U.1 b) ≠ 0 ∧
        s * X.FS.presheaf.germ (X.σ ⁻¹ᵁ U.1) x hx (X.σ.app U.1 b) =
          X.FS.presheaf.germ (X.σ ⁻¹ᵁ U.1) x hx (X.σ.app U.1 a))
    {K' K'' : Type u} [Field K'] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K'] [Field K''] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K'']
    [Algebra K' K''] [IsScalarTower (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K' K''] {T'' : K''} {E' : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K''}
    {c f : K'} {R R'' : Subalgebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K''} {e : X.FS.presheaf.stalk x ≃+* R''}
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.IsToroidalCoverData X x T'' E' c f R R'' e) :
    ∃ ε : X.D.Fb.presheaf.stalk (qb.base x) ≃+* _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') R'',
      ∀ t, algebraMap K' K'' (ε t : K') = ((e ((qb.stalkMap x) t) : R'') : K'') := by
  let F1 : X.D.Fb.presheaf.stalk (qb.base x) →+* R'' := e.toRingHom.comp (qb.stalkMap x).hom
  have hF1 : Function.Injective F1 := e.injective.comp hinj
  let j : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') R'' →+* R'' :=
    (((IsScalarTower.toAlgHom (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) K' K'').comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') R'').val).codRestrict R''
      (fun y => y.2)).toRingHom
  have hjv : ∀ y, ((j y : R'') : K'') = algebraMap K' K'' (y : K') := fun y => rfl
  have hj : Function.Injective j := by
    intro y y' h
    apply Subtype.ext
    apply (algebraMap K' K'').injective
    rw [← hjv, ← hjv, h]
  have hrange : F1.range = j.range := by
    ext r
    constructor
    · rintro ⟨t, rfl⟩
      have hm : (qb.stalkMap x) t ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.weightZeroStalk X x := hR ▸ ⟨t, rfl⟩
      obtain ⟨y, hy⟩ := (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.mem_weightZeroStalk_iff X hOK x U hU hx hfr hD _).1 hm
      have hyR : y ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K') R'' := by
        show algebraMap K' K'' y ∈ R''
        rw [← hy]
        exact (e _).2
      exact ⟨⟨y, hyR⟩, Subtype.ext (by rw [hjv]; exact hy.symm)⟩
    · rintro ⟨y, rfl⟩
      have hm : e.symm (j y) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.weightZeroStalk X x :=
        (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.mem_weightZeroStalk_iff X hOK x U hU hx hfr hD _).2 ⟨y, by rw [RingEquiv.apply_symm_apply, hjv]⟩
      rw [← hR] at hm
      obtain ⟨t, ht⟩ := hm
      refine ⟨t, ?_⟩
      show e ((qb.stalkMap x) t) = j y
      rw [ht, RingEquiv.apply_symm_apply]
  let ε1 := RingEquiv.ofBijective F1.rangeRestrict
    ⟨fun a b h => hF1 (congrArg Subtype.val h), RingHom.rangeRestrict_surjective F1⟩
  let ε2 := RingEquiv.ofBijective j.rangeRestrict
    ⟨fun a b h => hj (congrArg Subtype.val h), RingHom.rangeRestrict_surjective j⟩
  refine ⟨ε1.trans ((RingEquiv.subringCongr hrange).trans ε2.symm), fun t => ?_⟩
  have h2 : j (ε2.symm ((RingEquiv.subringCongr hrange) (ε1 t))) = F1 t := by
    have := congrArg Subtype.val (ε2.apply_symm_apply ((RingEquiv.subringCongr hrange) (ε1 t)))
    exact this
  rw [← hjv]
  exact congrArg Subtype.val h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.descentStalkIso_of_quotient_map_stalk_fraction (p : ℕ) [Fact p.Prime] (hM : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.QuotientMapExists.{u} p) (hQ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.QuotientStalkMap.{u} p)
    (hF : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.StalkIsFractionOfChartSections.{u} p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.SpecialFiberToroidal.DescentStalkIso.{u} p := by
  intro Tr κ δ E X hX z hz
  have hOK : X.D.gY.IsGradedCover := hX.2.2.1.1.2.2.2.2.2.2.2.2.1
  obtain ⟨qb, hqb⟩ := hM Tr κ δ E X hX
  obtain ⟨x, rfl, hxT, hinj, hR⟩ := hQ Tr κ δ E X hX qb hqb z hz
  obtain ⟨U, hU, hx, hfr⟩ := hF Tr κ δ E X hX x
  refine ⟨x, hxT, ?_⟩
  intro K' K'' _ _ _ _ _ _ T'' E' c f R R'' e hD
  obtain ⟨ε, hε⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.exists_stalk_equiv_weight_zero X hOK qb x hinj hR U hU hx hfr hD
  refine ⟨ε, ?_⟩
  apply (algebraMap K' K'').injective
  rw [hε, ← _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.germ_boundaryParameter_eq_stalkMap X qb hqb x]
  exact hD.2.2.2.1

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentStalks.StalkIsomorphism
