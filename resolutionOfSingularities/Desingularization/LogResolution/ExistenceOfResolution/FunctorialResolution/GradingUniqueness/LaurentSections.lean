import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.EvaluationAtT
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.LaurentReducedness
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.ReducedSpectra
import Mathlib.RingTheory.LocalProperties.Reduced
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections
open AlgebraicGeometry CategoryTheory Opposite

universe u

section

@[reassoc]
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.spec_map_fromSpec_eq {Y : Scheme.{u}} {W1 W2 : Y.Opens} (h1 : IsAffineOpen W1) (h2 : IsAffineOpen W2) (h : W2 ≤ W1)
    {M : CommRingCat.{u}} (μ : Γ(Y, W1) ⟶ M) (lam : Γ(Y, W2) ⟶ M) (hμ : Y.presheaf.map (homOfLE h).op ≫ lam = μ) :
    Spec.map μ ≫ h1.fromSpec = Spec.map lam ≫ h2.fromSpec := by
  rw [← hμ, Spec.map_comp, Category.assoc, IsAffineOpen.map_fromSpec]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.spec_localization_reduced_and_char_ne_zero {n : ℕ} {X' : Scheme.{u}} [IsReduced X'] (hn : ∀ x : X', ((n : ℕ) : X'.presheaf.stalk x) ≠ 0)
    {W : X'.Opens} (hW : IsAffineOpen W) (c : AddMonoidAlgebra Γ(X', W) ℤ) :
    IsReduced (Spec (CommRingCat.of (Localization.Away c))) ∧
      ∀ z : Spec (CommRingCat.of (Localization.Away c)),
        ((n : ℕ) : (Spec (CommRingCat.of (Localization.Away c))).presheaf.stalk z) ≠ 0 := by
  have h0 : _root_.IsReduced (AddMonoidAlgebra Γ(X', W) ℤ) := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.laurent_isReduced
  have h1 : _root_.IsReduced (CommRingCat.of (Localization.Away c)) :=
    inferInstanceAs (_root_.IsReduced (Localization.Away c))
  have hnz : ∀ x : CommRingCat.of (Localization.Away c),
      (n : CommRingCat.of (Localization.Away c)) * x = 0 → x = 0 :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.localization_eq_zero_of_natCast_mul c n (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.laurent_eq_zero_of_natCast_mul n (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.eq_zero_of_natCast_mul_eq_zero hW n hn))
  refine ⟨inferInstance, fun z => ?_⟩
  refine _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousNeighborhoods.natCast_stalk_ne_zero_of_nonZeroDivisor (isAffineOpen_top _) n (fun x hx => ?_) z trivial
  let E := Scheme.ΓSpecIso (CommRingCat.of (Localization.Away c))
  have : E.hom x = 0 := hnz _ (by rw [← map_natCast E.hom.hom n, ← map_mul, hx, map_zero])
  rw [← CommRingCat.inv_hom_apply E x, this, map_zero]

section
variable {X X' : Scheme.{u}}

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections (V' : X'.affineOpens) := AddMonoidAlgebra Γ(X', V'.1) ℤ

abbrev _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway (V' : X'.affineOpens) (f : Γ(X', V'.1)) := Localization.Away (AddMonoidAlgebra.single 0 f : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.isUnit_single_zero_in_localization (V' : X'.affineOpens) (f : Γ(X', V'.1)) :
    IsUnit (((algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f)).comp AddMonoidAlgebra.singleZeroRingHom) f) :=
  IsLocalization.Away.algebraMap_isUnit (AddMonoidAlgebra.single 0 f : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V')

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.basicOpenToLaurentLocalization (V' : X'.affineOpens) (f : Γ(X', V'.1)) : Γ(X', X'.basicOpen f) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f :=
  haveI := V'.2.isLocalization_basicOpen f
  IsLocalization.Away.lift (S := Γ(X', X'.basicOpen f)) f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.isUnit_single_zero_in_localization V' f)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.basicOpenToLaurentLocalization_restrict (V' : X'.affineOpens) (f : Γ(X', V'.1)) (b : Γ(X', V'.1)) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.basicOpenToLaurentLocalization V' f (X'.presheaf.map (homOfLE (X'.basicOpen_le f)).op b) =
      algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f) (AddMonoidAlgebra.single 0 b) := by
  have := V'.2.isLocalization_basicOpen f
  exact IsLocalization.lift_eq _ b

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.chartMapFromCoaction (e : X' ⟶ X) (V' : X'.affineOpens) (ρ' : Γ(X', V'.1) →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V') (f : Γ(X', V'.1)) :
    Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f)) ⟶ X :=
  Spec.map (CommRingCat.ofHom ((algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f)).comp ρ')) ≫ V'.2.fromSpec ≫ e

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.chartMapFromTarget (e : X' ⟶ X) (V' : X'.affineOpens) (f : Γ(X', V'.1)) (U : X.affineOpens)
    (hf : X'.basicOpen f ≤ e ⁻¹ᵁ U.1) (ρU : Γ(X, U.1) →+* AddMonoidAlgebra Γ(X, U.1) ℤ) :
    Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f)) ⟶ X :=
  Spec.map (CommRingCat.ofHom ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.evalAtT (algebraMap (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections V') (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSectionsAway V' f))).comp
    ((AddMonoidAlgebra.mapRingHom ℤ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.basicOpenToLaurentLocalization V' f).comp (e.appLE U.1 (X'.basicOpen f) hf).hom)).comp ρU))) ≫
    U.2.fromSpec

end

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingUniqueness.LaurentSections
