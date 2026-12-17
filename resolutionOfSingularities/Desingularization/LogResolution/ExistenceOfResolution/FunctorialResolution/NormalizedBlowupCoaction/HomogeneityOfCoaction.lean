import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.LaurentCoactions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.HomogeneityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.CoactionOfGrading
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.HomogeneityOfCoaction
open AlgebraicGeometry CategoryTheory

universe u

section

section
variable {W : Scheme.{u}} {gW : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading W} (hg : gW.IsGradedCover)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOfGrading_weight {U : W.affineOpens} (hU : U ∈ gW.St) (l : ℤ) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOfGrading gW hg).weight U l = gW.wt U l := by
  ext f
  exact ⟨fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.mem_of_coactionMap_eq_single hg hU h, fun h => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap_of_mem hg hU h⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOfGrading_ok : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOfGrading gW hg).IsAdmissible := by
  refine ⟨hg.1, hg.2.1, fun U hU f => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap_counit hg hU f, fun U hU f l => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap_of_mem hg hU (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coeff_coactionMap_mem hg hU f l),
    ?_, ?_⟩
  · intro U hU V hV h f l
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coeff_coactionMap_transfer hg (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap gW hg U) (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap_counit hg hU) (fun a m => _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap_of_mem hg hU (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coeff_coactionMap_mem hg hU a m)) hV
      (W.presheaf.map (homOfLE h).op).hom.toAddMonoidHom
      (fun a m ha => hg.2.2.2.1 U hU V hV h m a (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.mem_of_coactionMap_eq_single hg hU ha)) f l
  · intro U hU l f hf
    exact hg.2.2.2.2 U hU l f (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.mem_of_coactionMap_eq_single hg hU hf)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOfGrading_isHom {X : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible) (f : W ⟶ X) (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.ExponentDescent.Grading.IsEquivariant c.toGrading gW f) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction.IsEquivariant c (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionOfGrading gW hg) f := by
  refine ⟨h.1, ?_⟩
  intro U hU U' hU' hle s l
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coeff_coactionMap_transfer hg (c.coaction U) (hc.2.2.1 U hU) (hc.2.2.2.1 U hU) hU'
    ((W.presheaf.map (homOfLE hle).op).hom.toAddMonoidHom.comp (f.app U.1).hom.toAddMonoidHom)
    (fun a m ha => h.2 U hU U' hU' hle m a ha) s l

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coeff_coactionMap_mem_map {A : Type u} [CommRing A] (ρA : A →+* LaurentPolynomial A)
    (hcu : ∀ a, (ρA a).coeff.sum (fun _ x => x) = a)
    (hca : ∀ a l, ρA ((ρA a).coeff l) = AddMonoidAlgebra.single l ((ρA a).coeff l))
    {V : W.affineOpens} (hV : V ∈ gW.St) (φ : A →+* Γ(W, V.1))
    (hφ : ∀ a m, ρA a = AddMonoidAlgebra.single m a → φ a ∈ gW.wt V m)
    (J : Ideal A) (hJ : ∀ a ∈ J, ∀ l, (ρA a).coeff l ∈ J) :
    ∀ z ∈ Ideal.map φ J, ∀ l : ℤ, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap gW hg V z).coeff l ∈ Ideal.map φ J := by
  intro z hz
  refine Submodule.span_induction (p := fun z _ => ∀ l : ℤ, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coactionMap gW hg V z).coeff l ∈ Ideal.map φ J)
    ?_ ?_ ?_ ?_ hz
  · rintro _ ⟨a, ha, rfl⟩ l
    have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.coeff_coactionMap_transfer hg ρA hcu hca hV φ.toAddMonoidHom hφ a l
    simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe] at this
    rw [this]
    exact Ideal.mem_map_of_mem φ (hJ a ha l)
  · intro l; simp
  · intro x y _ _ hx hy l
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact add_mem (hx l) (hy l)
  · intro a x _ hx l
    classical
    rw [smul_eq_mul, map_mul, AddMonoidAlgebra.coeff_mul]
    unfold Finsupp.sum
    refine Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ => ?_
    dsimp only
    split_ifs
    · exact Ideal.mul_mem_left _ _ (hx j)
    · exact zero_mem _

end

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.isHomogeneousIdeal_of_isHomog {X : Scheme.{u}} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.DescentGrading.LaurentCoaction X) (hc : c.IsAdmissible) (K : X.IdealSheafData) (hK : c.IsHomogeneousIdeal K) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIntegralClosure.IsHomogeneousIdeal c.toGrading K := by
  intro U hU k hk
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.eq_sum_coeff_of_counit (c.coaction U) (hc.2.2.1 U hU) k]
  refine Ideal.sum_mem _ fun m _ => Ideal.subset_span ⟨hK U hU k hk m, m, hc.2.2.2.1 U hU k m⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupCoaction.HomogeneityOfCoaction
