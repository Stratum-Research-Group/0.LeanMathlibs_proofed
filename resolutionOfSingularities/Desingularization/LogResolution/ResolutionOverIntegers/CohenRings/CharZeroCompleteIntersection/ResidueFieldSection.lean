import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CharZeroCompleteIntersection.FieldSubring

open IsLocalRing Polynomial

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.CoefficientFieldCharZero

variable {A : Type*} [CommRing A] [IsLocalRing A]

noncomputable def subringAsFieldToResidueField {S : Subring A} (h : IsFieldSubring S) : letI := fieldSubringAsField h; SubringAsField S →+* ResidueField A :=
  letI := fieldSubringAsField h
  (residue A).comp (subringAsFieldInclusion h)

theorem mem_of_residue_transcendental {S : Subring A} (hS : Maximal (fun T => IsFieldSubring T) S) (α : A)
    (hα : letI := fieldSubringAsField hS.1; ∀ p : (SubringAsField S)[X], p ≠ 0 → p.eval₂ (subringAsFieldToResidueField hS.1) (residue A α) ≠ 0) : α ∈ S := by
  letI := fieldSubringAsField hS.1
  let ev : (SubringAsField S)[X] →+* A := Polynomial.eval₂RingHom (subringAsFieldInclusion hS.1) α
  have hu : ∀ p : nonZeroDivisors (SubringAsField S)[X], IsUnit (ev p) := by
    intro p
    rw [← residue_ne_zero_iff_isUnit]
    have hp : (p : (SubringAsField S)[X]) ≠ 0 := nonZeroDivisors.ne_zero p.2
    have := hα p hp
    rw [show ev p = eval₂ (subringAsFieldInclusion hS.1) α (p : (SubringAsField S)[X]) from rfl, hom_eval₂]
    exact this
  let f : FractionRing (SubringAsField S)[X] →+* A := IsLocalization.lift hu
  have hle : S ≤ f.range := fun s hs =>
    ⟨algebraMap (SubringAsField S)[X] _ (C (show SubringAsField S from ⟨s, hs⟩)), by simp only [f, ev, IsLocalization.lift_eq, coe_eval₂RingHom]; exact (eval₂_C _ _).trans rfl⟩
  exact hS.2 (isFieldSubring_range f) hle ⟨algebraMap (SubringAsField S)[X] _ X, by simp [f, ev]⟩

theorem exists_of_residue_isAlgebraic [IsAdicComplete (maximalIdeal A) A] [CharZero (ResidueField A)]
    {S : Subring A} (hS : Maximal (fun T => IsFieldSubring T) S) (α : A) :
    letI := fieldSubringAsField hS.1; ∀ (p : (SubringAsField S)[X]), p ≠ 0 → p.eval₂ (subringAsFieldToResidueField hS.1) (residue A α) = 0 →
    ∃ a ∈ S, residue A a = residue A α := by
  letI := fieldSubringAsField hS.1
  intro p hp0 hp
  letI : Algebra (SubringAsField S) (ResidueField A) := (subringAsFieldToResidueField hS.1).toAlgebra
  haveI : CharZero (SubringAsField S) := RingHom.charZero (subringAsFieldToResidueField hS.1)
  have hint : IsIntegral (SubringAsField S) (residue A α) :=
    IsAlgebraic.isIntegral (show IsAlgebraic (SubringAsField S) (residue A α) from ⟨p, hp0, by rw [aeval_def]; exact hp⟩)
  have hirr := minpoly.irreducible hint
  have hsep := hirr.separable
  have hmon := minpoly.monic hint
  have hH : HenselianRing A (maximalIdeal A) := inferInstance
  have hae : eval₂ (subringAsFieldToResidueField hS.1) (residue A α) (minpoly (SubringAsField S) (residue A α)) = 0 := by
    have := minpoly.aeval (SubringAsField S) (residue A α)
    rwa [aeval_def] at this
  have hae' : eval₂ (subringAsFieldToResidueField hS.1) (residue A α) (derivative (minpoly (SubringAsField S) (residue A α))) ≠ 0 := by
    have := hsep.aeval_derivative_ne_zero (minpoly.aeval (SubringAsField S) (residue A α))
    rwa [aeval_def] at this
  obtain ⟨a, ha, ha'⟩ := hH.is_henselian ((minpoly (SubringAsField S) (residue A α)).map (subringAsFieldInclusion hS.1)) (hmon.map _) α
    (by rw [← residue_eq_zero_iff, eval_map, hom_eval₂]; exact hae)
    (by
      change IsUnit (residue A _)
      rw [isUnit_iff_ne_zero, derivative_map, eval_map, hom_eval₂]
      exact hae')
  haveI : Fact (Irreducible (minpoly (SubringAsField S) (residue A α))) := ⟨hirr⟩
  have hroot : eval₂ (subringAsFieldInclusion hS.1) a (minpoly (SubringAsField S) (residue A α)) = 0 := by
    rw [← eval_map]; exact ha
  let g : AdjoinRoot (minpoly (SubringAsField S) (residue A α)) →+* A := AdjoinRoot.lift (subringAsFieldInclusion hS.1) a hroot
  have hle : S ≤ g.range := fun s hs => ⟨AdjoinRoot.of _ (show SubringAsField S from ⟨s, hs⟩), by
    simp only [g]; erw [AdjoinRoot.lift_of]; rfl⟩
  refine ⟨a, hS.2 (isFieldSubring_range g) hle ⟨AdjoinRoot.root _, by simp [g]⟩, ?_⟩
  rwa [← sub_eq_zero, ← map_sub, residue_eq_zero_iff]

theorem subringAsFieldToResidueField_surjective [IsAdicComplete (maximalIdeal A) A] [CharZero (ResidueField A)]
    {S : Subring A} (hS : Maximal (fun T => IsFieldSubring T) S) : Function.Surjective (subringAsFieldToResidueField hS.1) := by
  intro x
  obtain ⟨α, rfl⟩ := residue_surjective x
  letI := fieldSubringAsField hS.1
  by_cases h : ∃ p : (SubringAsField S)[X], p ≠ 0 ∧ p.eval₂ (subringAsFieldToResidueField hS.1) (residue A α) = 0
  · obtain ⟨p, hp0, hp⟩ := h
    obtain ⟨a, ha, e⟩ := exists_of_residue_isAlgebraic hS α p hp0 hp
    exact ⟨show SubringAsField S from ⟨a, ha⟩, e⟩
  · push Not at h
    exact ⟨show SubringAsField S from ⟨α, mem_of_residue_transcendental hS α h⟩, rfl⟩

theorem exists_residueField_section_of_charZero (hc : IsAdicComplete (maximalIdeal A) A) (h0 : CharZero (ResidueField A)) :
    ∃ σ : ResidueField A →+* A, ∀ x, residue A (σ x) = x := by
  haveI := hc; haveI := h0
  have hQ : Nonempty (Algebra ℚ A) := (EqualCharZero.nonempty_algebraRat_iff A).2 fun I hI =>
    @RingHom.charZero _ _ _ _ (Ideal.Quotient.factor (le_maximalIdeal hI)) h0
  letI := hQ.some
  obtain ⟨S, -, hS⟩ := exists_maximal_isFieldSubring_ge _ (isFieldSubring_range (algebraMap ℚ A))
  letI := fieldSubringAsField hS.1
  have hbij : Function.Bijective (subringAsFieldToResidueField hS.1) := ⟨(subringAsFieldToResidueField hS.1).injective, subringAsFieldToResidueField_surjective hS⟩
  let e := RingEquiv.ofBijective (subringAsFieldToResidueField hS.1) hbij
  refine ⟨(subringAsFieldInclusion hS.1).comp e.symm.toRingHom, fun x => ?_⟩
  change subringAsFieldToResidueField hS.1 (e.symm x) = x
  exact e.apply_symm_apply x

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HironakaCharZero.CoefficientFieldCharZero
