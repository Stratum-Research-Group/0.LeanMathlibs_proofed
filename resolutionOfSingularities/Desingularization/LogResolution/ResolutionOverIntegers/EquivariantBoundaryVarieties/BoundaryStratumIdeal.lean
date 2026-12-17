import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
open scoped BigOperators
open IsLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem coe_monomial {R : Subalgebra k K} {r : ℕ} {x : Fin r → K} (hx : ∀ i, x i ∈ R) (a : Fin r → ℕ) :
    ((monomial (fun i => (⟨x i, hx i⟩ : R)) a : R) : K) = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial x a := by
  show R.val (monomial (fun i => (⟨x i, hx i⟩ : R)) a) = _
  simp [monomial, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial, map_prod]

theorem monomialIdeal_eq_spanIn_image_monomial {R : Subalgebra k K} {r : ℕ} {x : Fin r → K} (hx : ∀ i, x i ∈ R) (E : Set (Fin r → ℕ)) :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal R x E = spanIn R (Subtype.val '' (monomial (fun i => (⟨x i, hx i⟩ : R)) '' E)) := by
  unfold Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal
  congr 1
  ext f
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, coe_monomial hx a⟩
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, coe_monomial hx a⟩

theorem boundaryStratumIdeal_eq_spanIn {R : Subalgebra k K} {r : ℕ} {x : Fin r → K} (hx : ∀ i, x i ∈ R) (S : Set (Fin r)) :
    boundaryStratumIdeal R x S = spanIn R (Subtype.val '' ((fun i => (⟨x i, hx i⟩ : R)) '' S)) := by
  unfold boundaryStratumIdeal
  rw [Set.image_image]
end

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K] {R : Subalgebra k K} [IsLocalRing R]
  [IsNoetherianRing R] {πR : Set K} (C : LogCoordinates R πR) (hS : IsPositiveOrthant C)
include hS

theorem maximalIdealGenerators_inl_eq_boundaryEquation : (fun i => maximalIdealGenerators C (boundaryEquation_mem C hS) (Sum.inl i)) = (fun i => (⟨C.boundaryEquation i, boundaryEquation_mem C hS i⟩ : R)) := rfl

theorem monomialIdeal_inter (E E' : Set (Fin C.r → ℕ)) (hE : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUpperSet E) (hE' : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUpperSet E') :
    Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal R C.boundaryEquation E ∩ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal R C.boundaryEquation E' = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal R C.boundaryEquation (E ∩ E') := by
  have hx := boundaryEquation_mem C hS
  ext g
  constructor
  · rintro ⟨h1, h2⟩
    rw [monomialIdeal_eq_spanIn_image_monomial hx] at h1 h2 ⊢
    obtain ⟨y1, hy1, e1⟩ := (mem_spanIn_iff _ _).mp h1
    obtain ⟨y2, hy2, e2⟩ := (mem_spanIn_iff _ _).mp h2
    have : y1 = y2 := Subtype.ext (e1.trans e2.symm)
    subst this
    refine (mem_spanIn_iff _ _).mpr ⟨y1, ?_, e1⟩
    have := mem_monomialIdeal_inter_of_mem_of_mem (maximalIdealGenerators C hx) (maximalIdealGenerators_mem_maximalIdeal C hS) (span_maximalIdealGenerators C hS) C.dim (E := E) (F := E') hE hE' (g := y1)
      (by rw [maximalIdealGenerators_inl_eq_boundaryEquation C hS]; exact hy1) (by rw [maximalIdealGenerators_inl_eq_boundaryEquation C hS]; exact hy2)
    rw [maximalIdealGenerators_inl_eq_boundaryEquation C hS] at this
    exact this
  · intro h
    rw [monomialIdeal_eq_spanIn_image_monomial hx] at h
    rw [Set.mem_inter_iff, monomialIdeal_eq_spanIn_image_monomial hx E, monomialIdeal_eq_spanIn_image_monomial hx E']
    obtain ⟨y, hy, e⟩ := (mem_spanIn_iff _ _).mp h
    have h1 : y ∈ monomialIdeal (fun i => (⟨C.boundaryEquation i, hx i⟩ : R)) E :=
      monomialIdeal_mono (fun i => (⟨C.boundaryEquation i, hx i⟩ : R)) (E := E ∩ E') (F := E) Set.inter_subset_left hy
    have h2 : y ∈ monomialIdeal (fun i => (⟨C.boundaryEquation i, hx i⟩ : R)) E' :=
      monomialIdeal_mono (fun i => (⟨C.boundaryEquation i, hx i⟩ : R)) (E := E ∩ E') (F := E') Set.inter_subset_right hy
    exact ⟨(mem_spanIn_iff _ _).mpr ⟨y, h1, e⟩, (mem_spanIn_iff _ _).mpr ⟨y, h2, e⟩⟩

theorem monomialIdeal_colon_monomial (E : Set (Fin C.r → ℕ)) (a : Fin C.r → ℕ) (hE : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUpperSet E) :
    {f | f ∈ R ∧ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomial C.boundaryEquation a * f ∈ Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal R C.boundaryEquation E} = Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.monomialIdeal R C.boundaryEquation {b | b + a ∈ E} := by
  have hx := boundaryEquation_mem C hS
  ext g
  constructor
  · rintro ⟨hgR, hm⟩
    rw [monomialIdeal_eq_spanIn_image_monomial hx] at hm ⊢
    obtain ⟨y, hy, e⟩ := (mem_spanIn_iff _ _).mp hm
    have hy' : y = monomial (fun i => (⟨C.boundaryEquation i, hx i⟩ : R)) a * ⟨g, hgR⟩ := by
      apply Subtype.ext
      rw [e, Subalgebra.coe_mul, coe_monomial]
    rw [hy'] at hy
    have := mem_monomialIdeal_shift_of_monomial_mul_mem (maximalIdealGenerators C hx) (maximalIdealGenerators_mem_maximalIdeal C hS) (span_maximalIdealGenerators C hS) C.dim (E := E) hE a (g := ⟨g, hgR⟩)
      (by rw [maximalIdealGenerators_inl_eq_boundaryEquation C hS]; exact hy)
    rw [maximalIdealGenerators_inl_eq_boundaryEquation C hS] at this
    exact (coe_mem_spanIn_iff _ ⟨g, hgR⟩).mpr this
  · intro h
    rw [monomialIdeal_eq_spanIn_image_monomial hx] at h
    obtain ⟨y, hy, rfl⟩ := (mem_spanIn_iff _ _).mp h
    refine ⟨y.2, ?_⟩
    rw [monomialIdeal_eq_spanIn_image_monomial hx E, ← coe_monomial hx a, ← Subalgebra.coe_mul]
    exact (coe_mem_spanIn_iff _ _).mpr (monomial_mul_mem_monomialIdeal_of_mem_preimage_add (fun i => (⟨C.boundaryEquation i, hx i⟩ : R)) (E := E) a hy)

theorem boundaryStratumIdeal_isPrime (S : Set (Fin C.r)) : (1 : K) ∉ boundaryStratumIdeal R C.boundaryEquation S ∧
    ∀ f ∈ R, ∀ g ∈ R, f * g ∈ boundaryStratumIdeal R C.boundaryEquation S → f ∈ boundaryStratumIdeal R C.boundaryEquation S ∨ g ∈ boundaryStratumIdeal R C.boundaryEquation S := by
  have hx := boundaryEquation_mem C hS
  have hP := isPrime_span_image_comp_inl (maximalIdealGenerators C hx) (maximalIdealGenerators_mem_maximalIdeal C hS) (span_maximalIdealGenerators C hS) C.dim S
  rw [maximalIdealGenerators_inl_eq_boundaryEquation C hS] at hP
  refine ⟨?_, ?_⟩
  · intro h1
    rw [boundaryStratumIdeal_eq_spanIn hx, show (1 : K) = ((1 : R) : K) from rfl, coe_mem_spanIn_iff] at h1
    exact hP.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  · intro a ha b hb hab
    rw [boundaryStratumIdeal_eq_spanIn hx] at hab
    rw [boundaryStratumIdeal_eq_spanIn hx]
    rw [show a * b = ((⟨a, ha⟩ * ⟨b, hb⟩ : R) : K) from rfl, coe_mem_spanIn_iff] at hab
    rcases hP.mem_or_mem hab with h | h
    · left
      exact (coe_mem_spanIn_iff _ ⟨a, ha⟩).mpr h
    · right
      exact (coe_mem_spanIn_iff _ ⟨b, hb⟩).mpr h

end

theorem monomialIdealIntersectColonPrime_of_isNoetherianRing (k : Type u) [CommRing k] [IsNoetherianRing k] : MonomialIdealIntersectColonPrime k := by
  intro K _ _ _ π R C hR hS
  have := isLocalRing_of_isChartPoint hR
  have := isNoetherianRing_of_isChartPoint hR
  exact ⟨fun E E' hE hE' => monomialIdeal_inter C hS E E' hE hE', fun E a hE => monomialIdeal_colon_monomial C hS E a hE,
    boundaryStratumIdeal_isPrime C hS⟩

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal
