import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.Definitions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.RegularSystemsOfParameters
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.EtaleLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowData
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.GradedSncFrames
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.MonomialNormalCrossingsModPrime
open AlgebraicGeometry CategoryTheory

universe u

section

variable {p : ℕ} [Fact p.Prime]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.ringSncAt_monomial_quotient_prime {n : ℕ} {S : Type u} [CommRing S] (C : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart n S) (tb : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.Tilt p S)
    (Q : Ideal (S ⧸ Ideal.span {((p : ℕ) : S)})) [Q.IsPrime] :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsSncAtPrime Q (Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (∏ i, C.coord i ^ C.α i)) := by
  classical
  let a : Fin n → Localization.AtPrime Q := fun i =>
    algebraMap (S ⧸ Ideal.span {((p : ℕ) : S)}) (Localization.AtPrime Q)
      (Ideal.Quotient.mk _ (C.coord i))
  let I : Finset (Fin n) :=
    C.xs.filter fun i => Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord i) ∈ Q
  let e := I.equivFin
  let ι : Fin I.card → Fin n := fun l => (e.symm l).1
  have hι : Function.Injective ι := fun l l' h => e.symm.injective (Subtype.ext h)
  have hmemI : ∀ l, ι l ∈ I := fun l => (e.symm l).2
  refine ⟨_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isRegularLocalRing_localization C tb Q, I.card, fun l => a (ι l), fun l => C.α (ι l), ?_, ?_, ?_⟩
  · exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.TiltStrictNormalCrossings.isPartOfRegularSystemOfParameters_localization C Q ι hι fun l => (Finset.mem_filter.1 (hmemI l)).2
  · exact fun l => C.α_pos _ (Finset.mem_filter.1 (hmemI l)).1
  · have hprod : algebraMap (S ⧸ Ideal.span {((p : ℕ) : S)}) (Localization.AtPrime Q)
        (Ideal.Quotient.mk _ (∏ i, C.coord i ^ C.α i))
          = (∏ i ∈ I, a i ^ C.α i) * ∏ i ∈ Iᶜ, a i ^ C.α i := by
      rw [Finset.prod_mul_prod_compl, map_prod, map_prod]
      simp [a]
    have hu : IsUnit (∏ i ∈ Iᶜ, a i ^ C.α i) := by
      refine Finset.prod_induction _ IsUnit (fun _ _ h h' => h.mul h') isUnit_one
        fun i hi => ?_
      by_cases hx : i ∈ C.xs
      · have hnot : Ideal.Quotient.mk (Ideal.span {((p : ℕ) : S)}) (C.coord i) ∉ Q := fun h =>
          (Finset.mem_compl.1 hi) (Finset.mem_filter.2 ⟨hx, h⟩)
        exact ((IsLocalization.AtPrime.isUnit_to_map_iff _ Q _).2 hnot).pow _
      · rw [C.α_zero i hx, pow_zero]
        exact isUnit_one
    have hI : ∏ i ∈ I, a i ^ C.α i = ∏ l, a (ι l) ^ C.α (ι l) := by
      rw [← Finset.prod_coe_sort I]
      exact (Equiv.prod_comp e.symm (fun i : I => a i ^ C.α i)).symm
    rw [hprod, hI, Ideal.span_singleton_mul_right_unit hu]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.snc_monomial_modulo_prime : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.SncModuloPrime.{u} p := by
  intro s X χ L γ tb Jb _ _ Q _
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.ringSncAt_monomial_quotient_prime χ.C tb Q

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ChartModelRing.MonomialNormalCrossingsModPrime
