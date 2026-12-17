import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentIndependence
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLaurentLocalization

open IsLocalRing Polynomial

theorem mem_of_sum_mul_mem_map_mul_of_flat {A B : Type*} [CommRing A] [IsLocalRing A] [CommRing B] [Algebra A B]
    [Module.Flat A B] (n : Ideal B) (hmn : (maximalIdeal A).map (algebraMap A B) ≤ n)
    {s : ℕ} (f : Fin s → A) (hf : ∀ i, f i ∈ maximalIdeal A)
    (hli : LinearIndependent (ResidueField A) (fun i => (maximalIdeal A).toCotangent ⟨f i, hf i⟩))
    (hspan : Ideal.span (Set.range f) = maximalIdeal A) (c : Fin s → B)
    (h : ∑ i, c i * algebraMap A B (f i) ∈ (maximalIdeal A).map (algebraMap A B) * n) :
    ∀ i, c i ∈ n := by
  classical
  set f' : Fin s → B := fun i => algebraMap A B (f i) with hf'
  have hM : (maximalIdeal A).map (algebraMap A B) = Ideal.span (Set.range f') := by
    rw [← hspan, Ideal.map_span, ← Set.range_comp]; rfl
  have h' : (∑ i, c i * f' i) ∈ n • Submodule.span B (Set.range f') := by
    rw [Ideal.smul_eq_mul, mul_comm]; rw [hM] at h; exact h
  obtain ⟨a, ha, hsum⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum _ _ _).mp h'
  rw [Finsupp.sum_fintype _ _ (by simp)] at hsum
  have hrel : ∑ i, f i • (c i - a i) = 0 := by
    have e1 : ∀ i, f i • (c i - a i) = c i * f' i - a i • f' i := fun i => by
      rw [Algebra.smul_def, smul_eq_mul]; ring
    simp only [e1, Finset.sum_sub_distrib, hsum, sub_self]
  obtain ⟨k, a', yy, hx, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := A) (M := B)
    (f := f) (x := fun i => c i - a i) hrel
  intro i
  have hxi : c i - a i ∈ n := by
    rw [show c i - a i = ∑ j, a' i j • yy j from hx i]
    refine Ideal.sum_mem _ (fun j _ => ?_)
    rw [Algebra.smul_def]
    exact Ideal.mul_mem_right _ _
      (hmn (Ideal.mem_map_of_mem _ (mem_maximalIdeal_of_sum_mul_eq_zero f hf hli (fun i => a' i j) (hz j) i)))
  have := Ideal.add_mem _ hxi (ha i)
  simpa using this

theorem exists_span_eq_maximalIdeal_linearIndependent (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A] :
    ∃ (f : Fin (Module.finrank (ResidueField A) (CotangentSpace A)) → A)
      (hf : ∀ i, f i ∈ maximalIdeal A),
      LinearIndependent (ResidueField A) (fun i => (maximalIdeal A).toCotangent ⟨f i, hf i⟩) ∧
      Ideal.span (Set.range f) = maximalIdeal A := by
  classical
  let bA := Module.finBasis (ResidueField A) (CotangentSpace A)
  have hex : ∀ i, ∃ x : maximalIdeal A, (maximalIdeal A).toCotangent x = bA i :=
    fun i => Ideal.toCotangent_surjective _ (bA i)
  choose g hg using hex
  refine ⟨fun i => (g i : A), fun i => (g i).2, ?_, ?_⟩
  · have e : (fun i => (maximalIdeal A).toCotangent ⟨(g i : A), (g i).2⟩) = bA := funext hg
    rw [e]; exact bA.linearIndependent
  · have h1 : Submodule.span (ResidueField A) ((maximalIdeal A).toCotangent '' Set.range g) = ⊤ := by
      rw [← Set.range_comp]
      have e : (maximalIdeal A).toCotangent ∘ g = bA := funext hg
      rw [e]; exact bA.span_eq
    rw [CotangentSpace.span_image_eq_top_iff] at h1
    have h2 := congrArg (Submodule.map (maximalIdeal A).subtype) h1
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h2
    exact h2

theorem height_le_height_maximalIdeal_add_one {A : Type*} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] (P : Ideal A[X])
    [P.IsPrime] (hP : P.comap C = maximalIdeal A) :
    P.height ≤ (maximalIdeal A).height + 1 := by
  have hov : P.LiesOver (maximalIdeal A) := ⟨by rw [Ideal.under_def, ← hP, Polynomial.algebraMap_eq]⟩
  refine (Ideal.height_le_height_add_of_liesOver (maximalIdeal A) P).trans ?_
  let I := (maximalIdeal A).map (algebraMap A A[X])
  let _ : Field (A ⧸ maximalIdeal A) := Ideal.Quotient.field _
  have hd : ringKrullDim (A[X] ⧸ I) = 1 := by
    have e := Ideal.polynomialQuotientEquivQuotientPolynomial (maximalIdeal A)
    rw [show I = (maximalIdeal A).map (C : A →+* A[X]) by rw [← Polynomial.algebraMap_eq]]
    rw [← ringKrullDim_eq_of_ringEquiv e, Polynomial.ringKrullDim_of_isNoetherianRing,
      ringKrullDim_eq_zero_of_field]
    rfl
  have hker : RingHom.ker (Ideal.Quotient.mk I) ≤ P := by
    have hP' : P.comap (algebraMap A A[X]) = maximalIdeal A := by
      rw [Polynomial.algebraMap_eq]; exact hP
    rw [Ideal.mk_ker, Ideal.map_le_iff_le_comap, hP']
  have hne : P.map (Ideal.Quotient.mk I) ≠ ⊤ :=
    (Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective hker).ne_top
  have h1 := Ideal.height_le_ringKrullDim_of_ne_top hne
  rw [hd] at h1
  have h2 : (P.map (Ideal.Quotient.mk I)).height ≤ 1 := by exact_mod_cast h1
  gcongr

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLaurentLocalization
