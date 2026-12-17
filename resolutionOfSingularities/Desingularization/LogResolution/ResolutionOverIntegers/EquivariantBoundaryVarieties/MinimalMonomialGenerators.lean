import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MonomialIdealFiniteness
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MinimalExponents
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

theorem isMonoidIdeal_inter {R : Subalgebra k K} {πR : Set K} {C : LogCoordinates R πR} {D E : Set (Fin C.r → ℤ)}
    (hD : C.IsMonoidIdeal D) (hE : C.IsMonoidIdeal E) : C.IsMonoidIdeal (D ∩ E) :=
  ⟨fun _ ha => hD.1 ha.1, fun a ha b hb => ⟨hD.2 a ha.1 b hb, hE.2 a ha.2 b hb⟩⟩

theorem exists_isMonoidIdeal_spanIn_eq_monomialSpan {π : IdealSheaf k K} {R : Subalgebra k K} (C : LogCoordinates R (π R)) (M : Set K) (hM : M ⊆ boundaryMonoid π R) :
    ∃ E, C.IsMonoidIdeal E ∧ spanIn R M = C.monomialSpan E := by
  suffices h : ∃ E, C.IsMonoidIdeal E ∧ Submodule.span R M = Submodule.span R (C.monomial '' E) by
    obtain ⟨E, hE, h⟩ := h
    exact ⟨E, hE, by unfold LogCoordinates.monomialSpan spanIn; rw [h]⟩
  let E : Set (Fin C.r → ℤ) :=
    {a | a ∈ C.Q ∧ ∃ m ∈ M, ∃ b ∈ C.Q, ∃ u, IsUnitIn R u ∧ m = u * C.monomial b ∧ a - b ∈ C.Q}
  refine ⟨E, ⟨fun a ha => ha.1, fun a ha c hc => ?_⟩, ?_⟩
  · obtain ⟨haQ, m, hm, b, hb, u, hu, hmu, hab⟩ := ha
    refine ⟨C.Q.add_mem haQ hc, m, hm, b, hb, u, hu, hmu, ?_⟩
    rw [add_sub_right_comm]
    exact C.Q.add_mem hab hc
  · apply le_antisymm
    · apply Submodule.span_le.2
      intro m hm
      obtain ⟨hmR, hm0, hmπ⟩ := hM hm
      obtain ⟨b, hb, u, hu, rfl⟩ := C.mono m hmR hm0 hmπ
      have : (⟨u, hu.1⟩ : R) • C.monomial b ∈ Submodule.span R (C.monomial '' E) :=
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, ⟨hb, _, hm, b, hb, u, hu, rfl, by simp⟩, rfl⟩)
      rwa [Subalgebra.smul_def] at this
    · apply Submodule.span_le.2
      rintro _ ⟨a, ⟨haQ, m, hm, b, hb, u, hu, rfl, hab⟩, rfl⟩
      have he : C.monomial a = (C.monomial (a - b) * u⁻¹) * (u * C.monomial b) := by
        rw [mul_assoc, inv_mul_cancel_left₀ hu.2.1, ← monomial_add, sub_add_cancel]
      have : (⟨C.monomial (a - b) * u⁻¹, R.mul_mem (monomial_mem C hab) hu.2.2⟩ : R) • (u * C.monomial b) ∈
          Submodule.span R M :=
        Submodule.smul_mem _ _ (Submodule.subset_span hm)
      rw [Subalgebra.smul_def] at this
      change C.monomial a ∈ Submodule.span R M
      rw [he]
      exact this

theorem mem_of_forall_mem_sup_maximalIdeal_pow {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (J : Ideal A) (x : A)
    (h : ∀ N : ℕ, x ∈ J ⊔ IsLocalRing.maximalIdeal A ^ N) : x ∈ J := by
  have hK := Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (R := A) (M := A ⧸ J)
    (I := IsLocalRing.maximalIdeal A) (IsLocalRing.maximalIdeal.isMaximal A).ne_top
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hmem : Ideal.Quotient.mk J x ∈
      (⨅ i : ℕ, IsLocalRing.maximalIdeal A ^ i • ⊤ : Submodule A (A ⧸ J)) := by
    rw [Submodule.mem_iInf]
    intro i
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 (h i)
    have h1 : Ideal.Quotient.mk J x = z • (1 : A ⧸ J) := by
      rw [← hyz, map_add, Ideal.Quotient.eq_zero_iff_mem.2 hy, zero_add, Algebra.smul_def, mul_one]
      rfl
    rw [h1]
    exact Submodule.smul_mem_smul hz Submodule.mem_top
  rw [hK] at hmem
  exact hmem

theorem isChartPoint_of_isNormalVariety {V : PointSpace k K} (hV : IsNormalVariety V) {R : Subalgebra k K} (hR : R ∈ V) : IsChartPoint R := by
  obtain ⟨s, -, -, hs, rfl⟩ := hV.1
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  exact ⟨A, hs A hA, hRA⟩

theorem pullback_subset {X : PointSpace k K} {π₀ : IdealSheaf k K} (hX : IsNormalVariety X) (hπ : IsCoherentIdeal X π₀) (R : Subalgebra k K) :
    pullback X π₀ R ⊆ R := by
  apply spanIn_subset
  rintro g ⟨R₀, hR₀, hdom, hg⟩
  obtain ⟨s, -, -, hs, hXs⟩ := hX.1
  have hR₀' := hR₀
  rw [hXs] at hR₀'
  simp only [Set.mem_iUnion] at hR₀'
  obtain ⟨A, hA, hRA⟩ := hR₀'
  have hsub : spec A ⊆ X := by
    rw [hXs]
    exact Set.subset_biUnion_of_mem (u := fun A => spec A) hA
  obtain ⟨S, -, hSA, -, hS⟩ := hπ A (hs A hA) hsub
  rw [hS R₀ hRA] at hg
  obtain ⟨p, -, rfl⟩ := hRA
  exact hdom.1 (spanIn_subset (fun x hx => (Algebra.subset_adjoin (Or.inl (hSA hx)) : x ∈ localizationAt A p)) hg)

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MinimalExponents
