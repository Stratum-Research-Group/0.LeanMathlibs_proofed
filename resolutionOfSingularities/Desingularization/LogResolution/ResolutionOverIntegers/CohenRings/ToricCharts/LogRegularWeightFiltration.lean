import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.AssociatedGradedDomain
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricKrullDimension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace LogRegularWeightFiltration
universe u
open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.WeightFiltrationGraded Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AssociatedGradedDimension

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {R : Subalgebra k K} {πR : Set K}

abbrev chartUnitPow (C : LogCoordinates R πR) (a : Fin C.r → ℤ) : Kˣ := ∏ i, C.e i ^ a i

noncomputable def chartMonoidHom (C : LogCoordinates R πR) : Multiplicative C.Q →* R where
  toFun a := ⟨(chartUnitPow C (Multiplicative.toAdd a : C.Q) : K), C.mem _ (Multiplicative.toAdd a).2⟩
  map_one' := by apply Subtype.ext; simp [chartUnitPow]
  map_mul' a b := by
    apply Subtype.ext
    simp [chartUnitPow, zpow_add, Finset.prod_mul_distrib]

theorem exists_mem_ideal_span_of_mem_spanIn (S : Set K) (hS : S ⊆ R) {z : K} (hz : z ∈ spanIn R S) :
    ∃ h : z ∈ R, (⟨z, h⟩ : R) ∈ Ideal.span (Subtype.val ⁻¹' S : Set R) := by
  refine Submodule.span_induction (p := fun z _ => ∃ h : z ∈ R, (⟨z, h⟩ : R) ∈
    Ideal.span (Subtype.val ⁻¹' S : Set R)) ?_ ?_ ?_ ?_ hz
  · intro x hx; exact ⟨hS hx, Ideal.subset_span hx⟩
  · exact ⟨R.zero_mem, zero_mem _⟩
  · rintro x y _ _ ⟨hx, h1⟩ ⟨hy, h2⟩; exact ⟨R.add_mem hx hy, add_mem h1 h2⟩
  · rintro a x _ ⟨hx, h1⟩
    refine ⟨R.mul_mem a.2 hx, ?_⟩
    have := Ideal.mul_mem_left _ a h1
    convert this using 1

theorem mem_maximalIdeal_of_mem_nonUnitsIn [IsLocalRing R] {x : R} (hx : (x : K) ∈ nonUnitsIn R) : x ∈ maximalIdeal R := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  rintro ⟨u, rfl⟩
  refine hx.2 ⟨u.val.2, fun h0 => ?_, ?_⟩
  · exact u.ne_zero (Subtype.ext h0)
  · have h1 := congrArg Subtype.val u.val_inv
    simp only [Subalgebra.coe_mul, Subalgebra.coe_one] at h1
    rw [inv_eq_of_mul_eq_one_right h1]; exact u.inv.2

theorem chartMonoidHom_mem_maximalIdeal [IsLocalRing R] (C : LogCoordinates R πR) (q : C.Q) (hq : q ≠ 0) :
    chartMonoidHom C (Multiplicative.ofAdd q) ∈ maximalIdeal R := by
  apply mem_maximalIdeal_of_mem_nonUnitsIn
  rw [C.maxl]
  exact Submodule.subset_span (Or.inl ⟨q, q.2, fun h => hq (Subtype.ext h), rfl⟩)

variable [IsLocalRing R]

theorem not_isUnitIn_of_mem_maximalIdeal {x : R} (hx : x ∈ maximalIdeal R) : ¬ IsUnitIn R (x : K) := by
  rintro ⟨-, h0, hinv⟩
  rw [mem_maximalIdeal, mem_nonunits_iff] at hx
  exact hx (Units.mkOfMulEqOne x ⟨_, hinv⟩
    (Subtype.ext (by simp [mul_inv_cancel₀ (fun h => h0 h)]))).isUnit

def parametersInRing (C : LogCoordinates R πR) (i : Fin C.c) : R := ⟨C.y i, C.yR i⟩

theorem maximalIdeal_le_nonUnitMonomialIdeal_sup_span (C : LogCoordinates R πR) :
    maximalIdeal R ≤ nonUnitMonomialIdeal R C.e C.Q ⊔ Ideal.span (Set.range (parametersInRing C)) := by
  intro x hx
  have h1 : (x : K) ∈ nonUnitsIn R := ⟨x.2, not_isUnitIn_of_mem_maximalIdeal hx⟩
  rw [C.maxl] at h1
  obtain ⟨_, h2⟩ := exists_mem_ideal_span_of_mem_spanIn _ (by
    rintro _ (⟨a, ha, -, rfl⟩ | ⟨i, rfl⟩)
    · exact C.mem a ha
    · exact C.yR i) h1
  rw [Set.preimage_union, Ideal.span_union] at h2
  refine (sup_le_sup (le_of_eq ?_) (Ideal.span_mono ?_) :
    _ ≤ nonUnitMonomialIdeal R C.e C.Q ⊔ Ideal.span (Set.range (parametersInRing C))) h2
  · rw [nonUnitMonomialIdeal]; congr 1
  · rintro z ⟨i, hi⟩; exact ⟨i, Subtype.ext hi⟩

theorem nonUnitMonomialIdeal_le_maximalIdeal (C : LogCoordinates R πR) : nonUnitMonomialIdeal R C.e C.Q ≤ maximalIdeal R := by
  rw [nonUnitMonomialIdeal, Ideal.span_le]
  rintro x ⟨a, ha, ha0, hx⟩
  have := chartMonoidHom_mem_maximalIdeal C ⟨a, ha⟩ (fun h => ha0 (congrArg Subtype.val h))
  have e : x = chartMonoidHom C (Multiplicative.ofAdd ⟨a, ha⟩) := Subtype.ext hx
  rw [e]; exact this

theorem parametersInRing_mem_maximalIdeal (C : LogCoordinates R πR) (i : Fin C.c) : parametersInRing C i ∈ maximalIdeal R := by
  apply mem_maximalIdeal_of_mem_nonUnitsIn
  rw [C.maxl]
  exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)

theorem isRegularLocalRing_quotient_nonUnitMonomialIdeal [IsNoetherianRing R] (C : LogCoordinates R πR) :
    IsRegularLocalRing (R ⧸ nonUnitMonomialIdeal R C.e C.Q) := by
  set I := nonUnitMonomialIdeal R C.e C.Q
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top (nonUnitMonomialIdeal_le_maximalIdeal C)
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have : IsLocalRing (R ⧸ I) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have mk_mem : ∀ x ∈ maximalIdeal R, Ideal.Quotient.mk I x ∈ maximalIdeal (R ⧸ I) := by
    intro x hx
    rw [mem_maximalIdeal, mem_nonunits_iff]
    intro hu
    obtain ⟨w, hw⟩ := hu.exists_right_inv
    obtain ⟨w', rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq] at hw
    have h4 : x * w' ∈ maximalIdeal R := Ideal.mul_mem_right _ _ hx
    have := sub_mem h4 (nonUnitMonomialIdeal_le_maximalIdeal C hw)
    simp only [sub_sub_cancel] at this
    exact (maximalIdeal.isMaximal R).ne_top ((Ideal.eq_top_iff_one _).2 this)
  have heq : maximalIdeal (R ⧸ I) =
      Ideal.span (Set.range fun i => Ideal.Quotient.mk I (parametersInRing C i)) := by
    apply le_antisymm
    · intro z hz
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hx : x ∈ maximalIdeal R := by
        by_contra h
        rw [mem_maximalIdeal, mem_nonunits_iff, not_not] at h
        exact (mem_nonunits_iff.1 ((mem_maximalIdeal _).1 hz)) (h.map _)
      have := Ideal.mem_map_of_mem (Ideal.Quotient.mk I) (maximalIdeal_le_nonUnitMonomialIdeal_sup_span C hx)
      rwa [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq, Ideal.map_span,
        ← Set.range_comp] at this
    · rw [Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact mk_mem _ (parametersInRing_mem_maximalIdeal C i)
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [heq, C.dimq]
  have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R ⧸ I)
    (Set.finite_range (fun i => Ideal.Quotient.mk I (parametersInRing C i)))
  have h2 : (Set.range fun i => Ideal.Quotient.mk I (parametersInRing C i)).ncard ≤ C.c := by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le Set.finite_univ).trans (by simp [Set.ncard_univ])
  exact_mod_cast h1.trans h2

theorem spanFinrank_monoid_eq_monoidRank (C : LogCoordinates R πR) : MonoidAlgebraDimension.spanFinrank C.Q = C.r := by
  have h : Submodule.span ℤ (C.Q : Set (Fin C.r → ℤ)) = ⊤ := by
    apply Submodule.toAddSubgroup_injective
    rw [Submodule.span_int_eq_addSubgroupClosure, C.gen]; rfl
  unfold MonoidAlgebraDimension.spanFinrank; rw [h, finrank_top, Module.finrank_fin_fun]

end LogRegularWeightFiltration
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
