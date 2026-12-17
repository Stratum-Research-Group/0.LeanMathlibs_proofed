import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.GroupAlgebraCoaction
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FrobeniusLiftSetting.StrictLogChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.FormalEtaleLifts.FormalEtaleLiftCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.AdicFormallyEtaleLifting.PAdicPBasisLifting
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData

open AddMonoidAlgebra

universe u

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] (C : StrictLogChart p n S)
  {R : Type u} [CommRing R] {πI : Ideal R} (E : ChartOfAffine C R πI)
  (G : Type) [AddCommGroup G] [DecidableEq G]
  {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R] (𝒜 : G → σ) [GradedRing 𝒜]

abbrev QuotientPow (M : ℕ) : Type u := S ⧸ C.completionIdeal ^ M
abbrev QuotientPowGroupAlgebra (M : ℕ) : Type u := AddMonoidAlgebra (QuotientPow C M) G
def chartIdeal (M : ℕ) : Ideal (QuotientPow C M) := C.completionIdeal.map (Ideal.Quotient.mk _)
def definingIdeal (M : ℕ) : Ideal (QuotientPow C M) := (Ideal.span {C.definingEquation p}).map (Ideal.Quotient.mk _)
def chartIdealGroupAlgebra (M : ℕ) : Ideal (QuotientPowGroupAlgebra C G M) := (chartIdeal C M).map (algebraMap (QuotientPow C M) (QuotientPowGroupAlgebra C G M))
def definingIdealGroupAlgebra (M : ℕ) : Ideal (QuotientPowGroupAlgebra C G M) := (definingIdeal C M).map (algebraMap (QuotientPow C M) (QuotientPowGroupAlgebra C G M))
abbrev QuotientDefiningMonomialPow (M : ℕ) : Type u :=
  (S ⧸ Ideal.span {C.definingEquation p}) ⧸ Ideal.span {Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) (C.monomial ^ M)}
def toQuotientMonomialPow (M : ℕ) : R →+* QuotientDefiningMonomialPow C M := (Ideal.Quotient.mk _).comp E.ι

theorem monomial_mem_completionIdeal : C.monomial ∈ C.completionIdeal := Ideal.subset_span (by simp)
theorem natCast_mem_completionIdeal : (p : S) ∈ C.completionIdeal := Ideal.subset_span (by simp)
theorem definingEquation_mem_completionIdeal : C.definingEquation p ∈ C.completionIdeal := by
  unfold StrictLogChart.definingEquation
  exact sub_mem (natCast_mem_completionIdeal C) (Ideal.mul_mem_right _ _ (monomial_mem_completionIdeal C))

theorem completionIdeal_fg : C.completionIdeal.FG := by
  classical
  exact ⟨{(p : S), C.monomial}, by simp [StrictLogChart.completionIdeal]⟩

theorem chartIdeal_pow_eq_bot (M : ℕ) : chartIdeal C M ^ M = ⊥ := by
  rw [chartIdeal, ← Ideal.map_pow, Ideal.map_quotient_self]

theorem definingIdeal_le_chartIdeal (M : ℕ) : definingIdeal C M ≤ chartIdeal C M :=
  Ideal.map_mono ((Ideal.span_singleton_le_iff_mem _).2 (definingEquation_mem_completionIdeal C))

theorem natCast_mem_chartIdeal (M : ℕ) : (p : QuotientPow C M) ∈ chartIdeal C M := by
  have := Ideal.mem_map_of_mem (Ideal.Quotient.mk (C.completionIdeal ^ M)) (natCast_mem_completionIdeal C)
  rw [chartIdeal]
  simpa using this

theorem formalEtaleTarget_chartIdealGroupAlgebra (M : ℕ) : FormalEtaleTarget p (chartIdealGroupAlgebra C G M) (definingIdealGroupAlgebra C G M) :=
  formalEtaleTarget_map_of_pow_eq_bot p (chartIdeal C M) (definingIdeal C M) M ((completionIdeal_fg C).map _) (chartIdeal_pow_eq_bot C M) (natCast_mem_chartIdeal C M) (definingIdeal_le_chartIdeal C M)

theorem definingIdealGroupAlgebra_le_chartIdealGroupAlgebra (M : ℕ) : definingIdealGroupAlgebra C G M ≤ chartIdealGroupAlgebra C G M := Ideal.map_mono (definingIdeal_le_chartIdeal C M)

theorem mk_monomial_pow_eq_zero (M : ℕ) : Ideal.Quotient.mk (C.completionIdeal ^ M) (C.monomial ^ M) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.pow_mem_pow (monomial_mem_completionIdeal C) M)

theorem algebraMap_mem_definingIdealGroupAlgebra {M : ℕ} {b : QuotientPow C M} (hb : b ∈ definingIdeal C M) : algebraMap (QuotientPow C M) (QuotientPowGroupAlgebra C G M) b ∈ definingIdealGroupAlgebra C G M :=
  Ideal.mem_map_of_mem _ hb

theorem mk_definingEquation_mul_mem_definingIdeal (M : ℕ) (s : S) : Ideal.Quotient.mk (C.completionIdeal ^ M) (C.definingEquation p * s) ∈ definingIdeal C M :=
  Ideal.mem_map_of_mem _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

variable {C}

theorem toQuotientMonomialPow_surjective (M : ℕ) : Function.Surjective (toQuotientMonomialPow C E M) := by
  intro q
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
  obtain ⟨r, y, hr⟩ := (E.modπ M).1 s
  refine ⟨r, ?_⟩
  simp only [toQuotientMonomialPow, RingHom.comp_apply]
  rw [Ideal.Quotient.eq, ← neg_sub, Ideal.neg_mem_iff, hr, map_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)

theorem mem_pow_of_toQuotientMonomialPow_eq_zero (M : ℕ) {r : R} (hr : toQuotientMonomialPow C E M r = 0) : r ∈ πI ^ M := by
  simp only [toQuotientMonomialPow, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem] at hr
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hr
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
  refine (E.modπ M).2 r ⟨y, ?_⟩
  rw [← ha, map_mul, mul_comm]

theorem toQuotientMonomialPow_pow_eq_zero (M : ℕ) {h : R} (hh : h ∈ πI) : toQuotientMonomialPow C E M (h ^ M) = 0 := by
  have h1 : E.ι h ∈ Ideal.span {Ideal.Quotient.mk (Ideal.span {C.definingEquation p}) C.monomial} := by
    rw [← E.hπ]; exact Ideal.mem_map_of_mem _ hh
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 h1
  simp only [toQuotientMonomialPow, RingHom.comp_apply]
  rw [Ideal.Quotient.eq_zero_iff_mem, E.ι.map_pow h M, ← hb, mul_pow]
  exact Ideal.mul_mem_left _ _ (by rw [← map_pow]; exact Ideal.mem_span_singleton_self _)

variable (C)

def definingQuotientToGroupAlgebra (M : ℕ) : S ⧸ Ideal.span {C.definingEquation p} →+* QuotientPowGroupAlgebra C G M ⧸ definingIdealGroupAlgebra C G M :=
  Ideal.Quotient.lift _ ((Ideal.Quotient.mk (definingIdealGroupAlgebra C G M)).comp
    ((algebraMap (QuotientPow C M) (QuotientPowGroupAlgebra C G M)).comp (Ideal.Quotient.mk (C.completionIdeal ^ M)))) (by
    intro a ha
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    simp only [RingHom.comp_apply]
    rw [Ideal.Quotient.eq_zero_iff_mem, mul_comm]
    exact algebraMap_mem_definingIdealGroupAlgebra C G (mk_definingEquation_mul_mem_definingIdeal C M y))

def quotientToGroupAlgebra (M : ℕ) : QuotientDefiningMonomialPow C M →+* QuotientPowGroupAlgebra C G M ⧸ definingIdealGroupAlgebra C G M :=
  Ideal.Quotient.lift _ (definingQuotientToGroupAlgebra C G M) (by
    intro a ha
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [map_mul, ← map_mul]
    simp only [definingQuotientToGroupAlgebra, Ideal.Quotient.lift_mk, RingHom.comp_apply, map_mul, mk_monomial_pow_eq_zero, map_zero, mul_zero])

theorem quotientToGroupAlgebra_mk (M : ℕ) (s : S) : quotientToGroupAlgebra C G M (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ s)) =
    Ideal.Quotient.mk (definingIdealGroupAlgebra C G M) (algebraMap (QuotientPow C M) (QuotientPowGroupAlgebra C G M) (Ideal.Quotient.mk _ s)) := rfl

def character (M : ℕ) : Multiplicative G →* QuotientPowGroupAlgebra C G M ⧸ definingIdealGroupAlgebra C G M :=
  (Ideal.Quotient.mk (definingIdealGroupAlgebra C G M) : QuotientPowGroupAlgebra C G M →+* _).toMonoidHom.comp (AddMonoidAlgebra.of (QuotientPow C M) G)

def groupAlgebraLift (M : ℕ) : AddMonoidAlgebra (QuotientDefiningMonomialPow C M) G →+* QuotientPowGroupAlgebra C G M ⧸ definingIdealGroupAlgebra C G M :=
  AddMonoidAlgebra.liftNCRingHom (quotientToGroupAlgebra C G M) (character C G M) (fun _ _ => Commute.all _ _)

theorem groupAlgebraLift_single_mk (M : ℕ) (l : G) (s : S) :
    groupAlgebraLift C G M (single l (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ s))) =
      Ideal.Quotient.mk (definingIdealGroupAlgebra C G M) (single l (Ideal.Quotient.mk _ s)) := by
  simp only [groupAlgebraLift, liftNCRingHom_single, quotientToGroupAlgebra_mk, character, MonoidHom.comp_apply, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_coe, AddMonoidAlgebra.of_apply, toAdd_ofAdd, ← map_mul]
  congr 1
  rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, single_mul_single, zero_add, mul_one]
  rfl

variable {C}

variable (hπ : ∃ h : R, πI = Ideal.span {h} ∧ ∃ w : G, h ∈ 𝒜 w)

def coactionQuotient (M : ℕ) : R →+* QuotientPowGroupAlgebra C G M ⧸ definingIdealGroupAlgebra C G M := (groupAlgebraLift C G M).comp ((mapRingHom G (toQuotientMonomialPow C E M)).comp (coaction 𝒜))

include hπ in
theorem coactionQuotient_eq_zero_of_mem_ker (M : ℕ) (r : R) (hr : r ∈ RingHom.ker (toQuotientMonomialPow C E M)) : coactionQuotient E G 𝒜 M r = 0 := by
  obtain ⟨h, hh, w, hw⟩ := hπ
  have h1 := mem_pow_of_toQuotientMonomialPow_eq_zero E M hr
  rw [hh, Ideal.span_singleton_pow] at h1
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 h1
  have h2 : toQuotientMonomialPow C E M (h ^ M) = 0 := toQuotientMonomialPow_pow_eq_zero E M (by rw [hh]; exact Ideal.mem_span_singleton_self h)
  simp only [coactionQuotient, RingHom.comp_apply, map_mul, coaction_of_mem 𝒜 (SetLike.pow_mem_graded M hw), mapRingHom_single, h2,
    single_zero, mul_zero, map_zero]

include hπ in
def toGroupAlgebraQuotient (M : ℕ) : S →+* QuotientPowGroupAlgebra C G M ⧸ definingIdealGroupAlgebra C G M :=
  ((Ideal.Quotient.lift (RingHom.ker (toQuotientMonomialPow C E M)) (coactionQuotient E G 𝒜 M) (coactionQuotient_eq_zero_of_mem_ker E G 𝒜 hπ M)).comp
    (RingHom.quotientKerEquivOfSurjective (toQuotientMonomialPow_surjective E M)).symm.toRingHom).comp
    ((Ideal.Quotient.mk _).comp (Ideal.Quotient.mk _))

theorem toGroupAlgebraQuotient_eq_coactionQuotient (M : ℕ) (r : R) (s : S) (hs : Ideal.Quotient.mk _ (Ideal.Quotient.mk _ s) = toQuotientMonomialPow C E M r) :
    toGroupAlgebraQuotient E G 𝒜 hπ M s = coactionQuotient E G 𝒜 M r := by
  simp only [toGroupAlgebraQuotient, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, hs]
  have : (RingHom.quotientKerEquivOfSurjective (toQuotientMonomialPow_surjective E M)).symm (toQuotientMonomialPow C E M r) = Ideal.Quotient.mk _ r := by
    rw [RingEquiv.symm_apply_eq]; rfl
  rw [this, Ideal.Quotient.lift_mk]

theorem toGroupAlgebraQuotient_of_homogeneous (M : ℕ) {l : G} {a : R} (ha : a ∈ 𝒜 l) {s : S} (hs : Ideal.Quotient.mk _ s = E.ι a) :
    toGroupAlgebraQuotient E G 𝒜 hπ M s = Ideal.Quotient.mk (definingIdealGroupAlgebra C G M) (single l (Ideal.Quotient.mk _ s)) := by
  rw [toGroupAlgebraQuotient_eq_coactionQuotient E G 𝒜 hπ M a s (by simp only [toQuotientMonomialPow, RingHom.comp_apply, hs])]
  simp only [coactionQuotient, RingHom.comp_apply, coaction_of_mem 𝒜 ha, mapRingHom_single]
  have : toQuotientMonomialPow C E M a = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ s) := by simp only [toQuotientMonomialPow, RingHom.comp_apply, hs]
  rw [this, groupAlgebraLift_single_mk]

theorem toGroupAlgebraQuotient_definingEquation (M : ℕ) : toGroupAlgebraQuotient E G 𝒜 hπ M (C.definingEquation p) = 0 := by
  simp only [toGroupAlgebraQuotient, RingHom.comp_apply]
  rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero, map_zero, map_zero]

end

end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
