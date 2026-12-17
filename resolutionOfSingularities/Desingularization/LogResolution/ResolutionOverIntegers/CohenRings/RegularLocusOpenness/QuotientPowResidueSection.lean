import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularLocusOpenness.MaximalIdealGenerators
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations

open IsLocalRing

universe u v

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FormallySmoothRegularity

section

variable {C : Type v} [CommRing C] [IsLocalRing C]

noncomputable def quotientPowToResidueField (N : ℕ) (hN : N ≠ 0) : C ⧸ maximalIdeal C ^ N →+* ResidueField C :=
  Ideal.Quotient.factor (Ideal.pow_le_self hN)

theorem quotientPowToResidueField_mk (N : ℕ) (hN : N ≠ 0) (c : C) : quotientPowToResidueField N hN (Ideal.Quotient.mk _ c) = residue C c := rfl

theorem mem_map_maximalIdeal_of_quotientPowToResidueField_eq_zero (N : ℕ) (hN : N ≠ 0) (b : C ⧸ maximalIdeal C ^ N) (h : quotientPowToResidueField N hN b = 0) :
    b ∈ (maximalIdeal C).map (Ideal.Quotient.mk _) := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [quotientPowToResidueField_mk, residue_eq_zero_iff] at h
  exact Ideal.mem_map_of_mem _ h

theorem isUnit_of_quotientPowToResidueField_ne_zero (N : ℕ) (hN : N ≠ 0) (b : C ⧸ maximalIdeal C ^ N) (h : quotientPowToResidueField N hN b ≠ 0) : IsUnit b := by
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [quotientPowToResidueField_mk, Ne, residue_eq_zero_iff] at h
  exact ((IsLocalRing.notMem_maximalIdeal).mp h).map _

theorem map_maximalIdeal_pow_eq_bot (N : ℕ) : ((maximalIdeal C).map (Ideal.Quotient.mk (maximalIdeal C ^ N))) ^ N = ⊥ := by
  rw [← Ideal.map_pow, Ideal.map_quotient_self]

theorem exists_section_quotientPowToResidueField (F : Type*) [Field F] [Algebra F C] [Algebra.FormallySmooth F (ResidueField C)]
    (N : ℕ) (hN : N ≠ 0) :
    ∃ σ : ResidueField C →ₐ[F] C ⧸ maximalIdeal C ^ N, ∀ c, quotientPowToResidueField N hN (σ c) = c := by
  have hle : maximalIdeal C ^ N ≤ maximalIdeal C := Ideal.pow_le_self hN
  let I : Ideal (C ⧸ maximalIdeal C ^ N) := (maximalIdeal C).map (Ideal.Quotient.mkₐ F (maximalIdeal C ^ N))
  have hI : IsNilpotent I := ⟨N, by
    show ((maximalIdeal C).map (Ideal.Quotient.mk (maximalIdeal C ^ N))) ^ N = ⊥
    exact map_maximalIdeal_pow_eq_bot N⟩
  let e := DoubleQuot.quotQuotEquivQuotOfLEₐ F hle
  let g : ResidueField C →ₐ[F] (C ⧸ maximalIdeal C ^ N) ⧸ I := e.symm.toAlgHom
  refine ⟨Algebra.FormallySmooth.lift I hI g, fun c => ?_⟩
  have he : ∀ b, e (Ideal.Quotient.mk I b) = quotientPowToResidueField N hN b := by
    intro b
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    rfl
  rw [← he, Algebra.FormallySmooth.mk_lift]
  exact e.apply_symm_apply c

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FormallySmoothRegularity

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FormallySmoothRegularity

section

variable {C : Type v} [CommRing C] [IsLocalRing C] {n N : ℕ} (hN : N ≠ 0)
  (σ : ResidueField C →+* C ⧸ maximalIdeal C ^ N) (hσ : ∀ c, quotientPowToResidueField N hN (σ c) = c)
  (x : Fin n → C) (hx : ∀ i, x i ∈ maximalIdeal C)

noncomputable def polynomialToQuotientPow : MvPolynomial (Fin n) (ResidueField C) →+* C ⧸ maximalIdeal C ^ N :=
  MvPolynomial.eval₂Hom σ (fun i => Ideal.Quotient.mk _ (x i))

include hσ hx in
theorem quotientPowToResidueField_comp_polynomialToQuotientPow : (quotientPowToResidueField N hN).comp (polynomialToQuotientPow σ x) =
    ((evalZero (ResidueField C) n : MvPolynomial (Fin n) (ResidueField C) →ₐ[ResidueField C] ResidueField C) :
      MvPolynomial (Fin n) (ResidueField C) →+* ResidueField C) := by
  apply MvPolynomial.ringHom_ext
  · intro r; simp [polynomialToQuotientPow, hσ]
  · intro i; simp [polynomialToQuotientPow, quotientPowToResidueField_mk, (residue_eq_zero_iff _).mpr (hx i)]

noncomputable def localizationToQuotientPow : LocalizationAtVariables (ResidueField C) n →+* C ⧸ maximalIdeal C ^ N :=
  IsLocalization.lift (M := (variablesIdeal (ResidueField C) n).primeCompl) (g := polynomialToQuotientPow σ x) (by
    rintro ⟨y, hy⟩
    apply isUnit_of_quotientPowToResidueField_ne_zero N hN
    have := congrArg (fun f => f y) (quotientPowToResidueField_comp_polynomialToQuotientPow hN σ hσ x hx)
    simp only [RingHom.comp_apply] at this
    rw [this]
    exact fun h => hy ((mem_variablesIdeal_iff _ n y).mpr h))

theorem localizationToQuotientPow_algebraMap (f : MvPolynomial (Fin n) (ResidueField C)) :
    localizationToQuotientPow hN σ hσ x hx (algebraMap _ (LocalizationAtVariables (ResidueField C) n) f) = polynomialToQuotientPow σ x f :=
  IsLocalization.lift_eq _ _

theorem quotientPowToResidueField_localizationToQuotientPow (r : LocalizationAtVariables (ResidueField C) n) : quotientPowToResidueField N hN (localizationToQuotientPow hN σ hσ x hx r) = evalZeroLocalization (ResidueField C) n r := by
  have h : (quotientPowToResidueField N hN).comp (localizationToQuotientPow hN σ hσ x hx) = evalZeroLocalization (ResidueField C) n := by
    apply IsLocalization.ringHom_ext (variablesIdeal (ResidueField C) n).primeCompl
    refine RingHom.ext fun f => ?_
    simp only [RingHom.comp_apply, localizationToQuotientPow_algebraMap, evalZeroLocalization_algebraMap]
    exact congrArg (fun g => g f) (quotientPowToResidueField_comp_polynomialToQuotientPow hN σ hσ x hx)
  exact congrArg (fun g => g r) h

theorem localizationToQuotientPow_X (i : Fin n) :
    localizationToQuotientPow hN σ hσ x hx (algebraMap _ (LocalizationAtVariables (ResidueField C) n) (MvPolynomial.X i : MvPolynomial (Fin n) (ResidueField C))) =
      Ideal.Quotient.mk _ (x i) := by
  rw [localizationToQuotientPow_algebraMap]; simp [polynomialToQuotientPow]

theorem localizationToQuotientPow_C (c : ResidueField C) :
    localizationToQuotientPow hN σ hσ x hx (algebraMap _ (LocalizationAtVariables (ResidueField C) n) (MvPolynomial.C c : MvPolynomial (Fin n) (ResidueField C))) =
      σ c := by
  rw [localizationToQuotientPow_algebraMap]; simp [polynomialToQuotientPow]

theorem localizationToQuotientPow_surjective (hxs : Ideal.span (Set.range x) = maximalIdeal C) : Function.Surjective (localizationToQuotientPow hN σ hσ x hx) := by
  intro b
  set mB := (maximalIdeal C).map (Ideal.Quotient.mk (maximalIdeal C ^ N)) with hmB
  have hsig : ∀ c, σ c ∈ (localizationToQuotientPow hN σ hσ x hx).range := fun c => ⟨_, localizationToQuotientPow_C hN σ hσ x hx c⟩
  have h0 : ∀ b, ∃ s ∈ (localizationToQuotientPow hN σ hσ x hx).range, b - s ∈ mB := fun b =>
    ⟨σ (quotientPowToResidueField N hN b), hsig _, mem_map_maximalIdeal_of_quotientPowToResidueField_eq_zero N hN _ (by rw [map_sub, hσ, sub_self])⟩
  have hmBspan : mB = Ideal.span (Set.range fun i => Ideal.Quotient.mk (maximalIdeal C ^ N) (x i)) := by
    have h := congrArg (Ideal.map (Ideal.Quotient.mk (maximalIdeal C ^ N))) hxs
    rw [Ideal.map_span, ← Set.range_comp] at h
    rw [hmB, ← h]; rfl
  have h1 : ∀ a ∈ mB, ∃ s ∈ (localizationToQuotientPow hN σ hσ x hx).range, a - s ∈ mB ^ 2 := by
    intro a ha
    rw [hmBspan] at ha
    induction ha using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      exact ⟨_, ⟨_, localizationToQuotientPow_X hN σ hσ x hx i⟩, by simp⟩
    | zero => exact ⟨0, (localizationToQuotientPow hN σ hσ x hx).range.zero_mem, by rw [sub_self]; exact Ideal.zero_mem _⟩
    | add y z _ _ hy hz =>
      obtain ⟨s, hs, hys⟩ := hy
      obtain ⟨t, ht, hzt⟩ := hz
      refine ⟨s + t, (localizationToQuotientPow hN σ hσ x hx).range.add_mem hs ht, ?_⟩
      have e : y + z - (s + t) = (y - s) + (z - t) := by ring
      rw [e]; exact Ideal.add_mem _ hys hzt
    | smul β y hy ih =>
      obtain ⟨s, hs, hys⟩ := ih
      refine ⟨σ (quotientPowToResidueField N hN β) * s, (localizationToQuotientPow hN σ hσ x hx).range.mul_mem (hsig _) hs, ?_⟩
      have hyB : y ∈ mB := hmBspan ▸ hy
      have hβ : β - σ (quotientPowToResidueField N hN β) ∈ mB := mem_map_maximalIdeal_of_quotientPowToResidueField_eq_zero N hN _ (by rw [map_sub, hσ, sub_self])
      have e : β • y - σ (quotientPowToResidueField N hN β) * s = σ (quotientPowToResidueField N hN β) * (y - s) + (β - σ (quotientPowToResidueField N hN β)) * y := by
        rw [smul_eq_mul]; ring
      rw [e]
      exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hys) (by rw [sq]; exact Ideal.mul_mem_mul hβ hyB)
  obtain ⟨a, ha⟩ := RingHom.mem_range.mp (mem_subring_of_approximation (localizationToQuotientPow hN σ hσ x hx).range mB N (map_maximalIdeal_pow_eq_bot N) h0 h1 b)
  exact ⟨a, ha⟩

theorem ker_localizationToQuotientPow_le_sq [IsNoetherianRing C] (hN2 : 2 ≤ N) (hn : (maximalIdeal C).spanFinrank = n)
    (hxs : Ideal.span (Set.range x) = maximalIdeal C) :
    RingHom.ker (localizationToQuotientPow hN σ hσ x hx) ≤ maximalIdeal (LocalizationAtVariables (ResidueField C) n) ^ 2 := by
  intro f hf
  have hfm : f ∈ maximalIdeal (LocalizationAtVariables (ResidueField C) n) := by
    rw [← ker_evalZeroLocalization, RingHom.mem_ker, ← quotientPowToResidueField_localizationToQuotientPow hN σ hσ x hx, RingHom.mem_ker.mp hf, map_zero]
  rw [maximalIdeal_localizationAtVariables_eq_span, Ideal.mem_span_range_iff_exists_fun] at hfm
  obtain ⟨r, hrf⟩ := hfm
  choose a ha using fun i => Ideal.Quotient.mk_surjective (localizationToQuotientPow hN σ hσ x hx (r i))
  have hsum : ∑ i, a i * x i ∈ maximalIdeal C ^ 2 := by
    have h0 : Ideal.Quotient.mk (maximalIdeal C ^ N) (∑ i, a i * x i) = localizationToQuotientPow hN σ hσ x hx f := by
      rw [← hrf, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      beta_reduce
      rw [map_mul, map_mul, ha, localizationToQuotientPow_X]
    rw [RingHom.mem_ker.mp hf, Ideal.Quotient.eq_zero_iff_mem] at h0
    exact Ideal.pow_le_pow_right hN2 h0
  have hr : ∀ i, r i ∈ maximalIdeal (LocalizationAtVariables (ResidueField C) n) := by
    intro i
    have := mem_maximalIdeal_of_sum_mul_mem_sq C hn x hxs a hsum i
    rw [← ker_evalZeroLocalization, RingHom.mem_ker, ← quotientPowToResidueField_localizationToQuotientPow hN σ hσ x hx, ← ha, quotientPowToResidueField_mk, (residue_eq_zero_iff _).mpr this]
  rw [sq, ← hrf]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_mul (hr i)
    (by rw [maximalIdeal_localizationAtVariables_eq_span]; exact Ideal.subset_span ⟨i, rfl⟩)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatnessAndRegularity.FormallySmoothRegularity
