import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousPiece
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.GradedChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData

open AddMonoidAlgebra

universe u

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S}
  {R : Type u} [CommRing R] {πI : Ideal R} {E : ChartOfAffine C R πI}
  {G : Type} [AddCommGroup G] [DecidableEq G]
  {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R] {𝒜 : G → σ} [GradedRing 𝒜] (H : HomogeneousChartData E G 𝒜)

variable (C) in
def quotientToDefiningQuotient (M : ℕ) : QuotientDefiningMonomialPow C M →+* QuotientPow C M ⧸ definingIdeal C M :=
  Ideal.Quotient.lift _ (Ideal.Quotient.lift _ ((Ideal.Quotient.mk (definingIdeal C M)).comp (Ideal.Quotient.mk (C.completionIdeal ^ M))) (by
    intro a ha
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp only [RingHom.comp_apply]
    rw [mul_comm, Ideal.Quotient.eq_zero_iff_mem]
    exact mk_definingEquation_mul_mem_definingIdeal C M y)) (by
    intro a ha
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [← map_mul]
    simp only [Ideal.Quotient.lift_mk, RingHom.comp_apply, map_mul, mk_monomial_pow_eq_zero, map_zero, mul_zero])

theorem map_completionIdeal_pow_le_span_monomial_pow (M : ℕ) : (C.completionIdeal ^ M).map (Ideal.Quotient.mk (Ideal.span {C.definingEquation p})) ≤
    Ideal.span {Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) (C.monomial ^ M)} := by
  have h1 : C.completionIdeal.map (Ideal.Quotient.mk (Ideal.span {C.definingEquation p})) ≤ Ideal.span {Ideal.Quotient.mk _ C.monomial} := by
    rw [Ideal.map_le_iff_le_comap]
    show Ideal.span {(p : S), C.monomial} ≤ _
    rw [Ideal.span_le]
    intro x hx
    rw [SetLike.mem_coe, Ideal.mem_comap]
    rcases hx with rfl | rfl
    · have : Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) (p : S) = Ideal.Quotient.mk _ (C.monomial * C.g) := by
        rw [Ideal.Quotient.eq]; exact Ideal.mem_span_singleton_self _
      rw [this, map_mul]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
    · exact Ideal.mem_span_singleton_self _
  rw [Ideal.map_pow, map_pow, ← Ideal.span_singleton_pow]
  exact Ideal.pow_right_mono h1 M

theorem quotientToDefiningQuotient_injective (M : ℕ) : Function.Injective (quotientToDefiningQuotient C M) := by
  rw [injective_iff_map_eq_zero]
  intro q hq
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
  have h1 : Ideal.Quotient.mk (C.completionIdeal ^ M) s ∈ definingIdeal C M := Ideal.Quotient.eq_zero_iff_mem.1 hq
  obtain ⟨f, hf, c, hc, rfl⟩ := Submodule.mem_sup.1 (mem_span_definingEquation_sup_of_mk_mem_definingIdeal M h1)
  rw [Ideal.Quotient.eq_zero_iff_mem, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hf, zero_add]
  exact map_completionIdeal_pow_le_span_monomial_pow M (Ideal.mem_map_of_mem _ hc)

variable (C G) in
def coeffQuotient (M : ℕ) : QuotientPowGroupAlgebra C G M ⧸ definingIdealGroupAlgebra C G M →+* AddMonoidAlgebra (QuotientPow C M ⧸ definingIdeal C M) G :=
  Ideal.Quotient.lift _ (mapRingHom G (Ideal.Quotient.mk (definingIdeal C M))) (by
    intro x hx
    ext k
    simp only [coeff_mapRingHom, coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (coeff_mem_definingIdeal M hx k))

theorem coeffQuotient_groupAlgebraLift (M : ℕ) (x : AddMonoidAlgebra (QuotientDefiningMonomialPow C M) G) : coeffQuotient C G M (groupAlgebraLift C G M x) = mapRingHom G (quotientToDefiningQuotient C M) x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy =>
    rw [(groupAlgebraLift C G M).map_add, (coeffQuotient C G M).map_add, hx, hy,
      (mapRingHom G (quotientToDefiningQuotient C M)).map_add]
  | single m q =>
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
    rw [groupAlgebraLift_single_mk, coeffQuotient, Ideal.Quotient.lift_mk, mapRingHom_single, mapRingHom_single]
    rfl

theorem coeff_coaction (r : R) (l : G) : (coaction 𝒜 r).coeff l = (DirectSum.decompose 𝒜 r l : R) := by
  induction r using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | homogeneous m =>
    rw [coaction_of_mem 𝒜 m.2, coeff_single, Finsupp.single_apply]
    split_ifs with h
    · subst h; rw [DirectSum.decompose_of_mem_same 𝒜 m.2]
    · rw [DirectSum.decompose_of_mem_ne 𝒜 m.2 h]
  | add x y hx hy => rw [map_add, coeff_add, Finsupp.add_apply, hx, hy, DirectSum.decompose_add,
      DirectSum.add_apply, AddMemClass.coe_add]

theorem exists_homogeneous_sub_eq_monomial_pow_mul (M : ℕ) {l : G} {s : S} (hs : s ∈ homogeneousPiece H l) :
    ∃ a : R, a ∈ 𝒜 l ∧ ∃ y : S, Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) s - E.ι a =
      Ideal.Quotient.mk _ (C.monomial ^ M * y) := by
  obtain ⟨r, hr⟩ := toQuotientMonomialPow_surjective E M (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ s))
  have hρ : liftCoaction H M s = single l (Ideal.Quotient.mk _ s) := (mem_homogeneousPiece_iff_forall_mk_mem_weightPiece H).1 hs M
  have h1 : toGroupAlgebraQuotient E G 𝒜 H.hπ M s = coactionQuotient E G 𝒜 M r := toGroupAlgebraQuotient_eq_coactionQuotient E G 𝒜 H.hπ M r s hr.symm
  have h2 : toGroupAlgebraQuotient E G 𝒜 H.hπ M s = Ideal.Quotient.mk (definingIdealGroupAlgebra C G M) (single l (Ideal.Quotient.mk _ s)) := by
    rw [← mk_liftCoaction, hρ]
  have h3 := congrArg (coeffQuotient C G M) (h1.symm.trans h2)
  simp only [coactionQuotient, RingHom.comp_apply, coeffQuotient_groupAlgebraLift] at h3
  rw [coeffQuotient, Ideal.Quotient.lift_mk, mapRingHom_single] at h3
  have h4 := congrArg (fun f => f.coeff l) h3
  simp only [coeff_mapRingHom, coeff_single, Finsupp.single_eq_same] at h4
  have h5 : toQuotientMonomialPow C E M ((coaction 𝒜 r).coeff l) = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ s) := quotientToDefiningQuotient_injective M h4
  refine ⟨(coaction 𝒜 r).coeff l, by rw [coeff_coaction]; exact SetLike.coe_mem _, ?_⟩
  simp only [toQuotientMonomialPow, RingHom.comp_apply] at h5
  have h6 := Ideal.Quotient.eq.1 h5.symm
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.1 h6
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective c
  exact ⟨y, by rw [← hc, map_mul, mul_comm]⟩

end

end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
