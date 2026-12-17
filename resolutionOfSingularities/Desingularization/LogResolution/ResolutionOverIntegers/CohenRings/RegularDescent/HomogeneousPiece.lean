import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.QuotientPowCoaction
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData

open AddMonoidAlgebra

universe u

noncomputable section

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ} {S : Type u} [CommRing S] {C : StrictLogChart p n S}
  {R : Type u} [CommRing R] {πI : Ideal R} {E : ChartOfAffine C R πI}
  {G : Type} [AddCommGroup G] [DecidableEq G]
  {σ : Type*} [SetLike σ R] [AddSubgroupClass σ R] {𝒜 : G → σ} [GradedRing 𝒜] (H : HomogeneousChartData E G 𝒜)

def homogeneousPiece (l : G) : AddSubgroup S :=
  ⨅ N : ℕ, (weightPiece (quotientCoaction H N) l).comap (Ideal.Quotient.mk (C.completionIdeal ^ N)).toAddMonoidHom

theorem mem_homogeneousPiece_iff_forall_mk_mem_weightPiece {l : G} {s : S} : s ∈ homogeneousPiece H l ↔ ∀ N, Ideal.Quotient.mk (C.completionIdeal ^ N) s ∈ weightPiece (quotientCoaction H N) l := by
  simp [homogeneousPiece, AddSubgroup.mem_iInf]

theorem exists_mem_homogeneousPiece_mk_eq_coeff (l : G) (s0 : S) : ∃ s ∈ homogeneousPiece H l, ∀ N,
    Ideal.Quotient.mk (C.completionIdeal ^ N) s = (quotientCoaction H N (Ideal.Quotient.mk _ s0)).coeff l := by
  obtain ⟨s, hs⟩ := exists_mk_eq_coeff_quotientCoaction H l s0
  refine ⟨s, (mem_homogeneousPiece_iff_forall_mk_mem_weightPiece H).2 fun N => ?_, hs⟩
  rw [hs N]
  exact coeff_mem_weightPiece (isCoassociative_quotientCoaction H N) _ l

theorem exists_homogeneousPiece_mk_eq_of_mem_weightPiece (M : ℕ) {l : G} {b : QuotientPow C M} (hb : b ∈ weightPiece (quotientCoaction H M) l) :
    ∃ s ∈ homogeneousPiece H l, Ideal.Quotient.mk (C.completionIdeal ^ M) s = b := by
  obtain ⟨s0, rfl⟩ := Ideal.Quotient.mk_surjective b
  obtain ⟨s, hs, hN⟩ := exists_mem_homogeneousPiece_mk_eq_coeff H l s0
  refine ⟨s, hs, ?_⟩
  rw [hN M, coeff_of_mem_weightPiece hb, if_pos rfl]

theorem map_homogeneousPiece_eq_weightPiece (M : ℕ) (l : G) :
    (homogeneousPiece H l).map (Ideal.Quotient.mk (C.completionIdeal ^ M)).toAddMonoidHom = weightPiece (quotientCoaction H M) l := by
  ext b
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact (mem_homogeneousPiece_iff_forall_mk_mem_weightPiece H).1 hs M
  · intro hb
    obtain ⟨s, hs, rfl⟩ := exists_homogeneousPiece_mk_eq_of_mem_weightPiece H M hb
    exact ⟨s, hs, rfl⟩

def gradedRingQuotientPowMap (M : ℕ) : GradedRing (fun l => (homogeneousPiece H l).map (Ideal.Quotient.mk (C.completionIdeal ^ M)).toAddMonoidHom) :=
  (funext (map_homogeneousPiece_eq_weightPiece H M)).symm ▸ gradedRingQuotientPow H M

theorem mem_homogeneousPiece_of_forall_sub_mem_pow (l : G) (s : S) (h : ∀ M : ℕ, ∃ s' ∈ homogeneousPiece H l, s - s' ∈ C.completionIdeal ^ M) : s ∈ homogeneousPiece H l := by
  rw [mem_homogeneousPiece_iff_forall_mk_mem_weightPiece]
  intro N
  obtain ⟨s', hs', hd⟩ := h N
  have : Ideal.Quotient.mk (C.completionIdeal ^ N) s = Ideal.Quotient.mk (C.completionIdeal ^ N) s' := Ideal.Quotient.eq.2 hd
  rw [this]
  exact (mem_homogeneousPiece_iff_forall_mk_mem_weightPiece H).1 hs' N

theorem coord_mem_homogeneousPiece (i : Fin n) : C.coord i ∈ homogeneousPiece H (H.wt i) := by
  rw [mem_homogeneousPiece_iff_forall_mk_mem_weightPiece]
  intro N
  rw [mem_weightPiece_iff, quotientCoaction_mk, liftCoaction_coord]

theorem exists_homogeneousPiece_lift {l : G} {a : R} (ha : a ∈ 𝒜 l) : ∃ s ∈ homogeneousPiece H l, Ideal.Quotient.mk _ s = E.ι a := by
  haveI := C.noeth
  obtain ⟨s0, hs0⟩ := Ideal.Quotient.mk_surjective (E.ι a)
  obtain ⟨s, hs, hN⟩ := exists_mem_homogeneousPiece_mk_eq_coeff H l s0
  refine ⟨s, hs, ?_⟩
  have hmem : s - s0 ∈ Ideal.span {C.definingEquation p} := by
    have hcl := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogLiftAtBoundaryPoint.isAdicClosed_of_isNoetherianRing C.completionIdeal (isAdicComplete_completionIdeal (C := C)) (Ideal.span {C.definingEquation p})
    rw [← hcl]
    refine Ideal.mem_iInf.2 fun N => ?_
    have h1 := coeff_mem_definingIdeal N (liftCoaction_sub_single_mem_of_homogeneous H N ha hs0) l
    rw [coeff_sub, Finsupp.sub_apply, coeff_single, Finsupp.single_apply, if_pos rfl, ← quotientCoaction_mk, ← hN N,
      ← map_sub] at h1
    exact mem_span_definingEquation_sup_of_mk_mem_definingIdeal N h1
  rw [← hs0, Ideal.Quotient.eq]
  exact hmem

end

end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
