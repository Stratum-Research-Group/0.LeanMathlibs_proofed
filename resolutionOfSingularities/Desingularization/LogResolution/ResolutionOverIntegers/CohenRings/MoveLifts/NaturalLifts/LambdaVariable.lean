import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.HomogeneousInverse
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.NaturalLifts.HomogeneousExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.TransitionMatrices.SpecialFiberCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses

open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u w

namespace LocalTranslationGrading

open MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] {j : ℕ} {W : Type} [AddCommGroup W]
  (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (r' : ℕ) (𝒜 : (Fin j → ℤ) → AddSubgroup S) [SetLike.GradedMonoid 𝒜] (wS : (Fin j → ℤ) →+ W)
  (wL : Fin n ⊕ Fin r' → W)

noncomputable abbrev lambdaVar (v : Fin n ⊕ Fin r') : TorsorCoordRing p C r' :=
  algebraMap _ _ (X v : MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C))

theorem algebraMap_quotientPMonomial_mk (s : S) :
    algebraMap (QuotientPMonomial p C) (TorsorCoordRing p C r') (Ideal.Quotient.mk _ s) = ofChartRing (p := p) (r' := r') C s := by
  rw [IsScalarTower.algebraMap_apply (QuotientPMonomial p C) (MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)) (TorsorCoordRing p C r'),
    MvPolynomial.algebraMap_eq]

theorem ofChartRing_mem_homogeneousSubgroup {l : Fin j → ℤ} {s : S} (hs : s ∈ 𝒜 l) : ofChartRing (p := p) (r' := r') C s ∈ homogeneousSubgroup p C r' 𝒜 wS wL (wS l) :=
  AddSubgroup.subset_closure ⟨l, s, 0, 0, hs, fun _ _ => rfl, by simp, by simp⟩

theorem lambdaVar_mem_homogeneousSubgroup (v : Fin n ⊕ Fin r') : lambdaVar (p := p) C r' v ∈ homogeneousSubgroup p C r' 𝒜 wS wL (wL v) := by
  classical
  refine AddSubgroup.subset_closure ⟨0, 1, Pi.single v 1, 0, SetLike.GradedOne.one_mem, fun _ _ => rfl, ?_, ?_⟩
  · simp only [map_zero, zero_add, Pi.zero_apply, Nat.cast_zero, sub_zero]
    rw [Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ v) h)]
    simp
  · simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, ofChartRing, map_one, one_mul]
    rw [Finset.prod_eq_single v (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ v) h)]
    simp

theorem mem_homogeneousSubgroup_neg_of_lambdaVar_mul_eq_one (v : Fin n ⊕ Fin r') (hv : ∀ i, v = Sum.inl i → i ∈ C.xs) {μ : TorsorCoordRing p C r'}
    (hμ : lambdaVar (p := p) C r' v * μ = 1) : μ ∈ homogeneousSubgroup p C r' 𝒜 wS wL (-wL v) := by
  classical
  refine AddSubgroup.subset_closure ⟨0, 1, 0, Pi.single v 1, SetLike.GradedOne.one_mem, fun i hi => ?_, ?_, ?_⟩
  · rw [Pi.single_apply, if_neg]; rintro rfl; exact hi (hv i rfl)
  · simp only [map_zero, zero_add, Pi.zero_apply, Nat.cast_zero, zero_sub]
    rw [Finset.sum_eq_single v (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ v) h)]
    simp
  · simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, ofChartRing, map_one]
    rw [Finset.prod_eq_single v (fun b _ hb => by simp [hb]) (fun h => absurd (Finset.mem_univ v) h)]
    simp only [Pi.single_eq_same, pow_one]; rw [mul_comm]; exact hμ

theorem isUnit_lambdaVar (v : Fin n ⊕ Fin r') (hv : ∀ i, v = Sum.inl i → i ∈ C.xs) : IsUnit (lambdaVar (p := p) C r' v) := by
  refine isUnit_of_dvd_unit (map_dvd _ ?_) (IsLocalization.Away.algebraMap_isUnit (S := TorsorCoordRing p C r')
    ((∏ i ∈ C.xs, MvPolynomial.X (Sum.inl i)) * ∏ e : Fin r', MvPolynomial.X (Sum.inr e) :
      MvPolynomial (Fin n ⊕ Fin r') (QuotientPMonomial p C)))
  rcases v with i | e
  · exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ (hv i rfl)) _
  · exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_univ e)) _

end

end LocalTranslationGrading

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses
