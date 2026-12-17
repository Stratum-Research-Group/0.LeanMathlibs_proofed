import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.Defs
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.FunctionFieldModel
import Desingularization.LogResolution.ResolutionOverIntegers.ResolutionOverPerfectFields.ResolutionOverBases
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.LiftsToOpens
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.mem_of_preimage_eq_top {X : Scheme.{u}} {R : Type u} [CommRing R] (g : Spec (CommRingCat.of R) ⟶ X)
    {U : X.Opens} (hU : g ⁻¹ᵁ U = ⊤) (x : Spec (CommRingCat.of R)) : g.base x ∈ U := by
  have : x ∈ g ⁻¹ᵁ U := by rw [hU]; trivial
  exact this

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.sectionValue_eq {X : Scheme.{u}} (Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) {ξ : WittVector p O}
    [IsLocalRing (WittVector p O ⧸ Ideal.span {ξ})]
    (g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {ξ})) ⟶ X) (U : X.Opens) (hU : g ⁻¹ᵁ U = ⊤)
    (f : Γ(X, U)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue Vp g U hU f = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) ((Scheme.stalkClosedPointTo g).hom
      (X.presheaf.germ U (g.base (IsLocalRing.closedPoint _)) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.mem_of_preimage_eq_top g hU _) f)) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionValue
  congr 1
  have := Scheme.germ_stalkClosedPointTo g U (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.mem_of_preimage_eq_top g hU _)
  have h2 := congrArg (fun φ => (CommRingCat.Hom.hom φ) f) this
  simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h2
  rw [h2]
  simp only [Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, eqToIso.hom, CommRingCat.hom_comp,
    RingHom.comp_apply]
  congr 3

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.mem_of_isRealPoint {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf]
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
    {M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf}
    {g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ X} (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedPoint M P g) (x) :
    g.base x ∈ Uc := by
  obtain ⟨U, hUle, hU, -⟩ := hR.2 1 P.R.one_mem
  exact hUle (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.mem_of_preimage_eq_top g hU x)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToOpen {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf]
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
    {M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf}
    {g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ X} (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedPoint M P g) :
    Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ (Uc : Scheme.{u}) :=
  IsOpenImmersion.lift Uc.ι g (by rintro _ ⟨x, rfl⟩; rw [Scheme.Opens.range_ι]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.mem_of_isRealPoint hR x)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToOpen_comp {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf]
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
    {M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf}
    {g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ X} (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedPoint M P g) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.liftToOpen hR ≫ Uc.ι = g :=
  IsOpenImmersion.lift_fac _ _ _

def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.DominatesAt {S : Scheme.{u}} [IsIntegral S] {Kf : Type u} [Field Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf]
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} (M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel S (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf)
    (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf) [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})]
    (h : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ S) : Prop :=
  ∀ a : S.presheaf.stalk (h.base (IsLocalRing.closedPoint (WittVector p O ⧸ Ideal.span {P.ξ}))),
    ∃ hm : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField _).hom a) ∈ P.R,
      P.η ⟨_, hm⟩ = algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp P.ξ) (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp P.ξ) ((Scheme.stalkClosedPointTo h).hom a)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.dominatesAt_of_isRealPoint {X : Scheme.{u}} {Uc : X.Opens} [IsIntegral Uc] {Kf : Type u} [Field Kf]
    [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf] [Algebra (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) (WittVector p O)] {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O}
    {M : _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.FunctionFieldModel Uc (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf} {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp (_root_.Desingularization.LogResolution.ExistenceOfResolution.intLocalizationAtPrime.{u} p) Kf} [IsLocalRing (WittVector p O ⧸ Ideal.span {P.ξ})]
    {g : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ X} (hR : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.IsRealizedPoint M P g)
    (gU : Spec (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})) ⟶ (Uc : Scheme.{u}))
    (hgU : gU ≫ Uc.ι = g) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.DominatesAt M P gU := by
  subst hgU
  intro a
  obtain ⟨a', ha'⟩ : ∃ a', (Uc.ι.stalkMap _).hom a' = a :=
    ⟨(inv (Uc.ι.stalkMap _)).hom a, by rw [← CommRingCat.comp_apply, IsIso.inv_hom_id]; rfl⟩
  subst ha'
  obtain ⟨U0, hx0, f0, hf0⟩ := X.presheaf.exists_germ_eq a'
  subst hf0
  let x := gU.base (IsLocalRing.closedPoint (CommRingCat.of (WittVector p O ⧸ Ideal.span {P.ξ})))
  have hxU : Uc.ι.base x ∈ U0 ⊓ Uc := ⟨hx0, x.2⟩
  have hres : (X.presheaf.germ U0 (Uc.ι.base x) hx0).hom f0 =
      (X.presheaf.germ (U0 ⊓ Uc) (Uc.ι.base x) hxU).hom
        ((X.presheaf.map (homOfLE inf_le_left).op).hom f0) := by
    rw [← CommRingCat.comp_apply, X.presheaf.germ_res]
  rw [hres]
  set f := (X.presheaf.map (homOfLE (inf_le_left : U0 ⊓ Uc ≤ U0)).op).hom f0
  have hU : (gU ≫ Uc.ι) ⁻¹ᵁ (U0 ⊓ Uc) = ⊤ := Scheme.preimage_eq_top_of_closedPoint_mem _ hxU
  have hxU' : x ∈ Uc.ι ⁻¹ᵁ (U0 ⊓ Uc) := hxU
  have hgen : genericPoint Uc ∈ Uc.ι ⁻¹ᵁ (U0 ⊓ Uc) :=
    ((genericPoint_spec Uc).mem_open_set_iff (Uc.ι ⁻¹ᵁ (U0 ⊓ Uc)).isOpen).mpr ⟨x, trivial, hxU'⟩
  obtain ⟨hm, heq⟩ := hR.1 (U0 ⊓ Uc) inf_le_right hU hgen f
  have hK : M.φ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField x).hom ((Uc.ι.stalkMap x).hom ((X.presheaf.germ (U0 ⊓ Uc) (Uc.ι.base x) hxU).hom f))) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M (U0 ⊓ Uc) hgen f := by
    rw [Scheme.Hom.germ_stalkMap_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.stalkToFunctionField, ← CommRingCat.comp_apply]
    have e := TopCat.Presheaf.germ_stalkSpecializes (Uc : Scheme.{u}).presheaf hxU'
      ((genericPoint_spec (Uc : Scheme.{u})).specializes (Set.mem_univ x))
    rw [e]
    rfl
  refine ⟨hK ▸ hm, ?_⟩
  have hV := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.sectionValue_eq Vp (gU ≫ Uc.ι) (U0 ⊓ Uc) hU f
  rw [Scheme.stalkClosedPointTo_comp] at hV
  have e2 : P.η ⟨_, hK ▸ hm⟩ = P.η ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.RealizedChartPoints.sectionToFunctionField M (U0 ⊓ Uc) hgen f, hm⟩ := congrArg P.η (Subtype.ext hK)
  rw [e2, heq, hV]
  rfl

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.CenterLifting.LiftsToOpens
