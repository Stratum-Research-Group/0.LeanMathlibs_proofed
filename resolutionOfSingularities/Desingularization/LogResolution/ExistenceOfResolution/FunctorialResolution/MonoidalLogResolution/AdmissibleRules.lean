import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRules
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.OrderRules
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Mathlib.RingTheory.RegularLocalRing.Defs
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.AdmissibleRules
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal_eq_top_of_isUnit (R : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRule.{u}) (hR : R.IsAdmissible) (V : Scheme.{u}) (f : Γ(V, ⊤)) (x : V)
    (hu : IsUnit (V.presheaf.germ ⊤ x trivial f)) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkIdeal R V f x = ⊤ := by
  have hone : ∀ m : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x, m = 1 := by
    rintro ⟨m, n, hm⟩
    have h1 : Associates.mk (V.presheaf.germ ⊤ x trivial f) = 1 := Associates.mk_eq_one.mpr hu
    rw [h1, one_pow] at hm
    have : m = 1 := Associates.isUnit_iff_eq_one m |>.mp (isUnit_of_dvd_one hm)
    subst this
    rfl
  have hz : (1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x) ∈ R.centerSet (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x) :=
    hR.2.2.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.boundaryType V f) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x) ⟨1, fun m => by rw [hone m, mul_one]⟩
  rw [Ideal.eq_top_iff_one]
  refine Ideal.subset_span ⟨by rw [Associates.mk_one]; exact (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.stalkBoundaryMonoid V f x).one_mem, ?_⟩
  convert hz using 1
  exact Subtype.ext Associates.mk_one

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.admissibleMonoidalRuleExists_of (h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.MonoidalRuleOfOrderRuleAdmissible.{u}) (h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.AdmissibleOrderRuleExists.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.AdmissibleMonoidalRuleExists.{u} := by
  obtain ⟨O, hO⟩ := h2
  exact ⟨O.toMonoidalRule, h1 O hO⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.MonoidalLogResolution.AdmissibleRules
