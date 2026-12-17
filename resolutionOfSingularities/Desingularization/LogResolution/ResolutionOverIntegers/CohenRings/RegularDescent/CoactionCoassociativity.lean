import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.HomogeneousChartData
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData

open AddMonoidAlgebra

universe u

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S}
  {R : Type u} [CommRing R] {πI : Ideal R} {E : ChartOfAffine C R πI}
  {G : Type} [AddCommGroup G] [DecidableEq G]
  {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R] {𝒜 : G → σ} [GradedRing 𝒜] (H : HomogeneousChartData E G 𝒜)

variable (C G) in
abbrev IteratedGroupAlgebra (M : ℕ) : Type u := AddMonoidAlgebra (QuotientPowGroupAlgebra C G M) G

variable (C G) in
def comultiplication (M : ℕ) : QuotientPowGroupAlgebra C G M →+* IteratedGroupAlgebra C G M :=
  AddMonoidAlgebra.liftNCRingHom (algebraMap (QuotientPow C M) (IteratedGroupAlgebra C G M))
    ((AddMonoidAlgebra.of (QuotientPowGroupAlgebra C G M) G) *
      ((algebraMap (QuotientPowGroupAlgebra C G M) (IteratedGroupAlgebra C G M) : QuotientPowGroupAlgebra C G M →+* IteratedGroupAlgebra C G M).toMonoidHom.comp (AddMonoidAlgebra.of (QuotientPow C M) G)))
    (fun _ _ => Commute.all _ _)

theorem comultiplication_single (M : ℕ) (l : G) (b : QuotientPow C M) :
    comultiplication C G M (single l b) = single l (single l b) := by
  simp [comultiplication, AddMonoidAlgebra.coe_algebraMap, single_mul_single]

theorem coeff_comultiplication (M : ℕ) (f : QuotientPowGroupAlgebra C G M) (l : G) : (comultiplication C G M f).coeff l = single l (f.coeff l) := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, coeff_add, Finsupp.add_apply, hx, hy, coeff_add, Finsupp.add_apply, single_add]
  | single m b =>
    rw [comultiplication_single, coeff_single, coeff_single, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · simp

variable (C G) in
def definingIdealIterated (M : ℕ) : Ideal (IteratedGroupAlgebra C G M) := (definingIdeal C M).map (algebraMap (QuotientPow C M) (IteratedGroupAlgebra C G M))

theorem algebraMap_iteratedGroupAlgebra_comp (M : ℕ) : (algebraMap (QuotientPowGroupAlgebra C G M) (IteratedGroupAlgebra C G M)).comp (algebraMap (QuotientPow C M) (QuotientPowGroupAlgebra C G M)) =
    algebraMap (QuotientPow C M) (IteratedGroupAlgebra C G M) := by
  ext b; simp [AddMonoidAlgebra.coe_algebraMap]

theorem map_definingIdealGroupAlgebra_eq_definingIdealIterated (M : ℕ) : (definingIdealGroupAlgebra C G M).map (algebraMap (QuotientPowGroupAlgebra C G M) (IteratedGroupAlgebra C G M)) = definingIdealIterated C G M := by
  rw [definingIdealGroupAlgebra, Ideal.map_map, algebraMap_iteratedGroupAlgebra_comp]; rfl

theorem algebraMap_mem_definingIdealIterated (M : ℕ) {x : QuotientPowGroupAlgebra C G M} (hx : x ∈ definingIdealGroupAlgebra C G M) : algebraMap (QuotientPowGroupAlgebra C G M) (IteratedGroupAlgebra C G M) x ∈ definingIdealIterated C G M := by
  rw [← map_definingIdealGroupAlgebra_eq_definingIdealIterated]; exact Ideal.mem_map_of_mem _ hx

theorem single_mem_definingIdealIterated (M : ℕ) (l : G) {x : QuotientPowGroupAlgebra C G M} (hx : x ∈ definingIdealGroupAlgebra C G M) : (single l x : IteratedGroupAlgebra C G M) ∈ definingIdealIterated C G M := by
  have : (single l x : IteratedGroupAlgebra C G M) = algebraMap (QuotientPowGroupAlgebra C G M) (IteratedGroupAlgebra C G M) x * single l 1 := by
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, single_mul_single, zero_add, mul_one]; rfl
  rw [this]; exact Ideal.mul_mem_right _ _ (algebraMap_mem_definingIdealIterated M hx)

theorem map_definingIdeal_quotientCoaction_le (M : ℕ) : (definingIdeal C M).map (quotientCoaction H M) ≤ definingIdealGroupAlgebra C G M := by
  rw [definingIdeal, Ideal.map_map]
  have : (quotientCoaction H M).comp (Ideal.Quotient.mk (C.completionIdeal ^ M)) = liftCoaction H M := rfl
  rw [this, Ideal.map_span, Ideal.span_le, Set.image_singleton, Set.singleton_subset_iff]
  exact liftCoaction_definingEquation_mem H M

theorem mapRingHom_quotientCoaction_mem_definingIdealIterated (M : ℕ) {x : QuotientPowGroupAlgebra C G M} (hx : x ∈ definingIdealGroupAlgebra C G M) : mapRingHom G (quotientCoaction H M) x ∈ definingIdealIterated C G M := by
  have h1 : (definingIdealGroupAlgebra C G M).map (mapRingHom G (quotientCoaction H M)) ≤ definingIdealIterated C G M := by
    rw [definingIdealGroupAlgebra, Ideal.map_map]
    have : (mapRingHom G (quotientCoaction H M)).comp (algebraMap (QuotientPow C M) (QuotientPowGroupAlgebra C G M)) =
        (algebraMap (QuotientPowGroupAlgebra C G M) (IteratedGroupAlgebra C G M)).comp (quotientCoaction H M) := by
      ext b; simp [AddMonoidAlgebra.coe_algebraMap]
    rw [this, ← Ideal.map_map, ← map_definingIdealGroupAlgebra_eq_definingIdealIterated]
    exact Ideal.map_mono (map_definingIdeal_quotientCoaction_le H M)
  exact h1 (Ideal.mem_map_of_mem _ hx)

theorem comultiplication_mem_definingIdealIterated (M : ℕ) {x : QuotientPowGroupAlgebra C G M} (hx : x ∈ definingIdealGroupAlgebra C G M) : comultiplication C G M x ∈ definingIdealIterated C G M := by
  have h1 : (definingIdealGroupAlgebra C G M).map (comultiplication C G M) ≤ definingIdealIterated C G M := by
    rw [definingIdealGroupAlgebra, Ideal.map_map]
    have : (comultiplication C G M).comp (algebraMap (QuotientPow C M) (QuotientPowGroupAlgebra C G M)) = algebraMap (QuotientPow C M) (IteratedGroupAlgebra C G M) := by
      ext b; simp [AddMonoidAlgebra.coe_algebraMap, comultiplication]
    rw [this]; rfl
  exact h1 (Ideal.mem_map_of_mem _ hx)

theorem mapRingHom_quotientCoaction_comp_liftCoaction (M : ℕ) : (mapRingHom G (quotientCoaction H M)).comp (liftCoaction H M) = (comultiplication C G M).comp (liftCoaction H M) := by
  have hT := formalEtaleTarget_map_of_pow_eq_bot (D := IteratedGroupAlgebra C G M) p (chartIdeal C M) (definingIdeal C M) M ((completionIdeal_fg C).map _) (chartIdeal_pow_eq_bot C M) (natCast_mem_chartIdeal C M)
    (definingIdeal_le_chartIdeal C M)
  apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormalEtaleLiftUniqueness.formalEtaleLiftUnique p S n (fun i => C.τ (MvPolynomial.X i)) C.fpair (IteratedGroupAlgebra C G M) _ _ hT
  · intro i
    show mapRingHom G (quotientCoaction H M) (liftCoaction H M (C.coord i)) = comultiplication C G M (liftCoaction H M (C.coord i))
    rw [liftCoaction_coord, mapRingHom_single, comultiplication_single, quotientCoaction_mk, liftCoaction_coord]
  · intro s
    rw [← Ideal.Quotient.eq]
    revert s
    rw [← funext_iff]
    show ((Ideal.Quotient.mk (definingIdealIterated C G M)).comp ((mapRingHom G (quotientCoaction H M)).comp (liftCoaction H M)) : S → _) =
      (Ideal.Quotient.mk (definingIdealIterated C G M)).comp ((comultiplication C G M).comp (liftCoaction H M))
    congr 1
    apply ringHom_ext_of_definingEquation_of_monomial_pow E 𝒜 M
    · simp only [RingHom.comp_apply]; exact Ideal.Quotient.eq_zero_iff_mem.2 (mapRingHom_quotientCoaction_mem_definingIdealIterated H M (liftCoaction_definingEquation_mem H M))
    · simp only [RingHom.comp_apply]; exact Ideal.Quotient.eq_zero_iff_mem.2 (comultiplication_mem_definingIdealIterated M (liftCoaction_definingEquation_mem H M))
    · simp only [RingHom.comp_apply, liftCoaction_eq_zero_of_mem_pow H M (Ideal.pow_mem_pow (monomial_mem_completionIdeal C) M), map_zero]
    · simp only [RingHom.comp_apply, liftCoaction_eq_zero_of_mem_pow H M (Ideal.pow_mem_pow (monomial_mem_completionIdeal C) M), map_zero]
    · intro l a s ha hs
      have he := liftCoaction_sub_single_mem_of_homogeneous H M ha hs
      set e := liftCoaction H M s - single l (Ideal.Quotient.mk (C.completionIdeal ^ M) s) with he_def
      have hρ : liftCoaction H M s = single l (Ideal.Quotient.mk (C.completionIdeal ^ M) s) + e := by rw [he_def]; abel
      simp only [RingHom.comp_apply]
      rw [Ideal.Quotient.eq]
      have h1 : mapRingHom G (quotientCoaction H M) (liftCoaction H M s) =
          single l (single l (Ideal.Quotient.mk (C.completionIdeal ^ M) s)) + (single l e + mapRingHom G (quotientCoaction H M) e) := by
        have : mapRingHom G (quotientCoaction H M) (liftCoaction H M s) =
            mapRingHom G (quotientCoaction H M) (single l (Ideal.Quotient.mk (C.completionIdeal ^ M) s)) + mapRingHom G (quotientCoaction H M) e := by
          rw [← map_add, ← hρ]
        rw [this, mapRingHom_single, quotientCoaction_mk, hρ, single_add, add_assoc]
      have h2 : comultiplication C G M (liftCoaction H M s) = single l (single l (Ideal.Quotient.mk (C.completionIdeal ^ M) s)) + comultiplication C G M e := by
        rw [hρ, map_add, comultiplication_single]
      rw [h1, h2]
      have : ∀ A B C' D : IteratedGroupAlgebra C G M, A + (B + C') - (A + D) = (B + C') - D := fun A B C' D => by abel
      rw [this]
      exact sub_mem (add_mem (single_mem_definingIdealIterated M l he) (mapRingHom_quotientCoaction_mem_definingIdealIterated H M he)) (comultiplication_mem_definingIdealIterated M he)

theorem isCoassociative_quotientCoaction (M : ℕ) : IsCoassociative (quotientCoaction H M) := by
  have hf := mapRingHom_quotientCoaction_comp_liftCoaction H M
  intro b l k
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
  have := congrArg (fun f => ((f s).coeff l).coeff k) hf
  simp only [RingHom.comp_apply, coeff_mapRingHom, coeff_comultiplication] at this
  rw [quotientCoaction_mk, this, coeff_single, Finsupp.single_apply]
  by_cases h : l = k
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]

def gradedRingQuotientPow (M : ℕ) : GradedRing (fun l => weightPiece (quotientCoaction H M) l) := gradedRingOfCoaction (isCounital_quotientCoaction H M) (isCoassociative_quotientCoaction H M)

end

end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
