import Foliation.AllRanks.Global.Assembly.ReductionHypothesisFree
import Foliation.AllRanks.Global.Assembly.RegularLocalizationFormallySmooth

noncomputable section

universe u

namespace Foliation.AllRanks.Global.Assembly

open AlgebraicGeometry CategoryTheory

def RegularLocalizationIsFormallySmooth : Prop :=
  ∀ (K : Type u) [Field K] [PerfectField K] (A : Type u) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    (p : Ideal A) [p.IsPrime] [IsRegularLocalRing (Localization.AtPrime p)],
    Algebra.FormallySmooth K (Localization.AtPrime p)

theorem regularPointIsSmooth_of_regularLocalizationIsFormallySmooth (hLoc : RegularLocalizationIsFormallySmooth.{u}) : RegularPointIsSmooth.{u} := by
  intro k _ _ _ X f _ x hreg
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  have hU : IsAffineOpen (⊤ : (Spec (.of k)).Opens) := isAffineOpen_top _
  have hVU : V ≤ f ⁻¹ᵁ ⊤ := by simp
  have hft := f.finiteType_appLE hU hV hVU
  algebraize [(f.appLE ⊤ V hVU).hom]
  rw [Scheme.Hom.mem_smoothLocus, formallySmooth_stalkMap_iff ⊤ hU V hV hVU hxV]
  let e : Γ(Spec (.of k), ⊤) ≃+* k := (Scheme.ΓSpecIso (.of k)).commRingCatIsoToRingEquiv
  let : Field Γ(Spec (.of k), ⊤) := (e.isField (Field.toIsField k)).toField
  haveI : CharZero Γ(Spec (.of k), ⊤) := charZero_of_injective_ringHom (f := e.symm.toRingHom) e.symm.injective
  haveI : IsRegularLocalRing (Localization.AtPrime (hV.primeIdealOf ⟨x, hxV⟩).asIdeal) := by
    letI : Algebra Γ(X, V) (X.presheaf.stalk x) := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨x, hxV⟩
    haveI : IsLocalization.AtPrime (X.presheaf.stalk x) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal :=
      hV.isLocalization_stalk ⟨x, hxV⟩
    exact IsRegularLocalRing.of_ringEquiv (R := X.presheaf.stalk x)
      (IsLocalization.algEquiv (hV.primeIdealOf ⟨x, hxV⟩).asIdeal.primeCompl (X.presheaf.stalk x)
        (Localization.AtPrime (hV.primeIdealOf ⟨x, hxV⟩).asIdeal)).toRingEquiv
  exact hLoc Γ(Spec (.of k), ⊤) Γ(X, V) (hV.primeIdealOf ⟨x, hxV⟩).asIdeal

theorem regularPointIsSmooth_holds : RegularPointIsSmooth.{u} :=
  regularPointIsSmooth_of_regularLocalizationIsFormallySmooth (fun K _ _ A _ _ _ p _ _ => formallySmooth_localization_of_isRegularLocalRing K A p)

end Foliation.AllRanks.Global.Assembly

end
