import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.GroupAlgebraDefiningIdeal
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData

open AddMonoidAlgebra

universe u

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S}
  {R : Type u} [CommRing R] {πI : Ideal R} (E : ChartOfAffine C R πI)
  (G : Type) [AddCommGroup G] [DecidableEq G]
  {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R] (𝒜 : G → σ) [GradedRing 𝒜]

structure HomogeneousChartData where
  tR : Fin n → R
  wt : Fin n → G
  htR : ∀ i, tR i ∈ 𝒜 (wt i)
  hι : ∀ i, E.ι (tR i) = Ideal.Quotient.mk _ (C.coord i)
  hπ : ∃ h : R, πI = Ideal.span {h} ∧ ∃ w : G, h ∈ 𝒜 w

variable {E G 𝒜} (H : HomogeneousChartData E G 𝒜)

theorem formalEtaleLiftExists : FormalEtaleLiftExists.{u} p := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormalEtaleLiftUniqueness.formalEtaleLiftExists_of_formalEtaleLiftBijective p (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PBasisExpansionLifting.formallyEtaleAdicLifting p hp.out)

theorem exists_ringHom_lift_toGroupAlgebraQuotient (M : ℕ) : ∃ f : S →+* QuotientPowGroupAlgebra C G M, (Ideal.Quotient.mk (definingIdealGroupAlgebra C G M)).comp f = toGroupAlgebraQuotient E G 𝒜 H.hπ M ∧
    ∀ i, f (C.coord i) = single (H.wt i) (Ideal.Quotient.mk _ (C.coord i)) :=
  formalEtaleLiftExists S n (fun i => C.τ (MvPolynomial.X i)) C.fpair (QuotientPowGroupAlgebra C G M) (chartIdealGroupAlgebra C G M) (definingIdealGroupAlgebra C G M) (formalEtaleTarget_chartIdealGroupAlgebra C G M)
    (toGroupAlgebraQuotient E G 𝒜 H.hπ M) (fun i => single (H.wt i) (Ideal.Quotient.mk _ (C.coord i)))
    (fun i => (toGroupAlgebraQuotient_of_homogeneous E G 𝒜 H.hπ M (H.htR i) (H.hι i).symm).symm)

def liftCoaction (M : ℕ) : S →+* QuotientPowGroupAlgebra C G M := Classical.choose (exists_ringHom_lift_toGroupAlgebraQuotient H M)

theorem mk_liftCoaction (M : ℕ) (s : S) : Ideal.Quotient.mk (definingIdealGroupAlgebra C G M) (liftCoaction H M s) = toGroupAlgebraQuotient E G 𝒜 H.hπ M s :=
  congrArg (fun f => f s) (Classical.choose_spec (exists_ringHom_lift_toGroupAlgebraQuotient H M)).1

theorem liftCoaction_coord (M : ℕ) (i : Fin n) : liftCoaction H M (C.coord i) = single (H.wt i) (Ideal.Quotient.mk _ (C.coord i)) :=
  (Classical.choose_spec (exists_ringHom_lift_toGroupAlgebraQuotient H M)).2 i

theorem liftCoaction_sub_single_mem_of_homogeneous (M : ℕ) {l : G} {a : R} (ha : a ∈ 𝒜 l) {s : S} (hs : Ideal.Quotient.mk _ s = E.ι a) :
    liftCoaction H M s - single l (Ideal.Quotient.mk _ s) ∈ definingIdealGroupAlgebra C G M := by
  rw [← Ideal.Quotient.eq, mk_liftCoaction, toGroupAlgebraQuotient_of_homogeneous E G 𝒜 H.hπ M ha hs]

theorem liftCoaction_definingEquation_mem (M : ℕ) : liftCoaction H M (C.definingEquation p) ∈ definingIdealGroupAlgebra C G M := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, mk_liftCoaction, toGroupAlgebraQuotient_definingEquation]

theorem prod_coord_pow_mem_and_toQuotient_monomial : (∏ i, H.tR i ^ C.α i) ∈ 𝒜 (∑ i, C.α i • H.wt i) ∧
    Ideal.Quotient.mk _ C.monomial = E.ι (∏ i, H.tR i ^ C.α i) := by
  refine ⟨SetLike.prod_pow_mem_graded _ _ _ _ (fun i _ => H.htR i), ?_⟩
  simp only [map_prod, map_pow, H.hι, StrictLogChart.monomial, StrictLogChart.coord]

theorem single_mem_chartIdealGroupAlgebra (M : ℕ) (l : G) {b : QuotientPow C M} (hb : b ∈ chartIdeal C M) : single l b ∈ chartIdealGroupAlgebra C G M := by
  have : single l b = algebraMap (QuotientPow C M) (QuotientPowGroupAlgebra C G M) b * single l 1 := by
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, single_mul_single, zero_add, mul_one]; rfl
  rw [this]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hb)

theorem map_completionIdeal_liftCoaction_le (M : ℕ) : C.completionIdeal.map (liftCoaction H M) ≤ chartIdealGroupAlgebra C G M := by
  rw [Ideal.map_le_iff_le_comap]
  show Ideal.span {(p : S), C.monomial} ≤ _
  rw [Ideal.span_le]
  intro x hx
  rw [SetLike.mem_coe, Ideal.mem_comap]
  rcases hx with rfl | rfl
  · rw [map_natCast, ← map_natCast (algebraMap (QuotientPow C M) (QuotientPowGroupAlgebra C G M))]
    exact Ideal.mem_map_of_mem _ (natCast_mem_chartIdeal C M)
  · obtain ⟨hm, hx⟩ := prod_coord_pow_mem_and_toQuotient_monomial H
    have h1 := liftCoaction_sub_single_mem_of_homogeneous H M hm hx
    have h2 : single (∑ i, C.α i • H.wt i) (Ideal.Quotient.mk (C.completionIdeal ^ M) C.monomial) ∈ chartIdealGroupAlgebra C G M :=
      single_mem_chartIdealGroupAlgebra M _ (Ideal.mem_map_of_mem _ (monomial_mem_completionIdeal C))
    have := add_mem (definingIdealGroupAlgebra_le_chartIdealGroupAlgebra C G M h1) h2
    rwa [sub_add_cancel] at this

theorem liftCoaction_eq_zero_of_mem_pow (M : ℕ) {s : S} (hs : s ∈ C.completionIdeal ^ M) : liftCoaction H M s = 0 := by
  have h1 : (C.completionIdeal ^ M).map (liftCoaction H M) ≤ ⊥ := by
    rw [Ideal.map_pow]
    calc (C.completionIdeal.map (liftCoaction H M)) ^ M ≤ chartIdealGroupAlgebra C G M ^ M := Ideal.pow_right_mono (map_completionIdeal_liftCoaction_le H M) M
      _ = ⊥ := by rw [chartIdealGroupAlgebra, ← Ideal.map_pow, chartIdeal_pow_eq_bot, Ideal.map_bot]
  exact (Submodule.mem_bot _).1 (h1 (Ideal.mem_map_of_mem _ hs))

def quotientCoaction (M : ℕ) : QuotientPow C M →+* QuotientPowGroupAlgebra C G M := Ideal.Quotient.lift _ (liftCoaction H M) (fun _ hs => liftCoaction_eq_zero_of_mem_pow H M hs)

theorem quotientCoaction_mk (M : ℕ) (s : S) : quotientCoaction H M (Ideal.Quotient.mk _ s) = liftCoaction H M s := rfl

variable (E 𝒜) in
theorem ringHom_ext_of_definingEquation_of_monomial_pow (M : ℕ) {X : Type*} [CommRing X] (F1 F2 : S →+* X) (h1 : F1 (C.definingEquation p) = 0) (h2 : F2 (C.definingEquation p) = 0)
    (h1' : F1 (C.monomial ^ M) = 0) (h2' : F2 (C.monomial ^ M) = 0)
    (hh : ∀ (l : G) (a : R) (s : S), a ∈ 𝒜 l → Ideal.Quotient.mk _ s = E.ι a → F1 s = F2 s) : F1 = F2 := by
  have L : ∀ F : S →+* X, F (C.definingEquation p) = 0 → F (C.monomial ^ M) = 0 → ∃ L : QuotientDefiningMonomialPow C M →+* X,
      ∀ s, L (Ideal.Quotient.mk _ (Ideal.Quotient.mk _ s)) = F s := by
    intro F hF hF'
    let L0 : S ⧸ Ideal.span {C.definingEquation p} →+* X := Ideal.Quotient.lift _ F (by
      intro a ha; obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ha; rw [map_mul, hF, mul_zero])
    refine ⟨Ideal.Quotient.lift _ L0 ?_, fun s => rfl⟩
    intro a ha
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [map_mul]
    show F y * F (C.monomial ^ M) = 0
    rw [hF', mul_zero]
  obtain ⟨L1, hL1⟩ := L F1 h1 h1'
  obtain ⟨L2, hL2⟩ := L F2 h2 h2'
  have hc : L1.comp (toQuotientMonomialPow C E M) = L2.comp (toQuotientMonomialPow C E M) := by
    apply ringHom_ext_of_homogeneous 𝒜
    intro l a ha
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (E.ι a)
    have : toQuotientMonomialPow C E M a = Ideal.Quotient.mk _ (Ideal.Quotient.mk _ s) := by simp only [toQuotientMonomialPow, RingHom.comp_apply, hs]
    simp only [RingHom.comp_apply, this, hL1, hL2]
    exact hh l a s ha hs
  have hL : ∀ q, L1 q = L2 q := by
    intro q
    obtain ⟨r, rfl⟩ := toQuotientMonomialPow_surjective E M q
    exact congrArg (fun f => f r) hc
  ext s
  rw [← hL1, ← hL2, hL]

theorem definingIdeal_map_algebraMap_self (M : ℕ) : (definingIdeal C M).map (algebraMap (QuotientPow C M) (QuotientPow C M)) = definingIdeal C M := by
  rw [Algebra.algebraMap_self, Ideal.map_id]

theorem isCounital_quotientCoaction (M : ℕ) : IsCounital (quotientCoaction H M) := by
  have hT := formalEtaleTarget_map_of_pow_eq_bot (D := QuotientPow C M) p (chartIdeal C M) (definingIdeal C M) M ((completionIdeal_fg C).map _) (chartIdeal_pow_eq_bot C M) (natCast_mem_chartIdeal C M)
    (definingIdeal_le_chartIdeal C M)
  rw [definingIdeal_map_algebraMap_self] at hT
  have heps : ∀ x ∈ definingIdealGroupAlgebra C G M, counit x ∈ definingIdeal C M := by
    intro x hx
    have : (definingIdealGroupAlgebra C G M).map counit ≤ definingIdeal C M := by
      rw [definingIdealGroupAlgebra, Ideal.map_map]
      have : (counit : QuotientPowGroupAlgebra C G M →+* QuotientPow C M).comp (algebraMap (QuotientPow C M) (QuotientPowGroupAlgebra C G M)) = RingHom.id _ := by
        ext b; simp [AddMonoidAlgebra.coe_algebraMap]
      rw [this, Ideal.map_id]
    exact this (Ideal.mem_map_of_mem _ hx)
  have hfg : (counit : QuotientPowGroupAlgebra C G M →+* QuotientPow C M).comp (liftCoaction H M) = Ideal.Quotient.mk _ := by
    apply Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FormalEtaleLiftUniqueness.formalEtaleLiftUnique p S n (fun i => C.τ (MvPolynomial.X i)) C.fpair (QuotientPow C M) _ _ hT
    · intro i
      show counit (liftCoaction H M (C.coord i)) = _
      rw [liftCoaction_coord, counit_single]; rfl
    · intro s
      rw [← Ideal.Quotient.eq]
      revert s
      rw [← funext_iff]
      show ((Ideal.Quotient.mk (definingIdeal C M)).comp ((counit : QuotientPowGroupAlgebra C G M →+* QuotientPow C M).comp (liftCoaction H M)) : S → _) =
        (Ideal.Quotient.mk (definingIdeal C M)).comp (Ideal.Quotient.mk (C.completionIdeal ^ M))
      congr 1
      apply ringHom_ext_of_definingEquation_of_monomial_pow E 𝒜 M
      · simp only [RingHom.comp_apply]; exact Ideal.Quotient.eq_zero_iff_mem.2 (heps _ (liftCoaction_definingEquation_mem H M))
      · simp only [RingHom.comp_apply]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (by simpa using mk_definingEquation_mul_mem_definingIdeal C M 1)
      · simp only [RingHom.comp_apply, liftCoaction_eq_zero_of_mem_pow H M (Ideal.pow_mem_pow (monomial_mem_completionIdeal C) M), map_zero]
      · simp only [RingHom.comp_apply, mk_monomial_pow_eq_zero, map_zero]
      · intro l a s ha hs
        simp only [RingHom.comp_apply]
        rw [Ideal.Quotient.eq]
        have := heps _ (liftCoaction_sub_single_mem_of_homogeneous H M ha hs)
        rwa [map_sub, counit_single] at this
  intro b
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
  exact congrArg (fun f => f s) hfg

end

end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
