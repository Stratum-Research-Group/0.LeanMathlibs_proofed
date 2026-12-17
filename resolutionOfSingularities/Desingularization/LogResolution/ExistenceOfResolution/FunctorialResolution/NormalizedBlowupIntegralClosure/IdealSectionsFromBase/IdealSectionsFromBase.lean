import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IdealSectionsFromBase.IdealSectionsFromBase
section

variable {A : Type*} [CommRing A]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IdealSectionsFromBase.exists_smul_mem_range_of_isIntegrallyClosed {L : Type*} [CommRing L] [Algebra A L] (p : Ideal A) [p.IsPrime]
    [IsLocalization.AtPrime L p] [IsDomain L] [IsIntegrallyClosed L]
    (b : integralClosure A (FractionRing A)) :
    ∃ t ∉ p, ∃ a : A, t • b = algebraMap A (integralClosure A (FractionRing A)) a := by
  classical
  have hM : nonZeroDivisors A ≤ (nonZeroDivisors L).comap (algebraMap A L) := by
    intro u hu
    rw [Submonoid.mem_comap]
    apply mem_nonZeroDivisors_of_ne_zero
    intro h0
    obtain ⟨⟨c, hc⟩, hcu⟩ := (IsLocalization.map_eq_zero_iff p.primeCompl L u).1 h0
    have : c = 0 := (mem_nonZeroDivisors_iff_right.1 hu) c hcu
    exact hc (this ▸ p.zero_mem)
  let φ : FractionRing A →+* FractionRing L := IsLocalization.map (FractionRing L) (algebraMap A L) hM
  have hφ : φ.comp (algebraMap A (FractionRing A)) = (algebraMap L (FractionRing L)).comp (algebraMap A L) :=
    IsLocalization.map_comp hM
  have hint : IsIntegral L (φ (b : FractionRing A)) :=
    IsIntegral.map_of_comp_eq (algebraMap A L) φ hφ.symm b.2
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (R := L) (K := FractionRing L)).1 hint
  obtain ⟨⟨a', t'⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl y
  obtain ⟨⟨a, u⟩, hb⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) (b : FractionRing A)
  simp only at hy hb
  rw [← hb, IsLocalization.map_mk'] at hy
  have hkey : algebraMap A L (a' * u) = algebraMap A L (a * t') := by
    apply IsFractionRing.injective L (FractionRing L)
    have h1 := IsLocalization.mk'_spec L a' t'
    have h2 := IsLocalization.mk'_spec (FractionRing L) (algebraMap A L a)
      (⟨algebraMap A L u, hM u.2⟩ : nonZeroDivisors L)
    simp only at h1 h2
    rw [map_mul, map_mul, map_mul, map_mul, ← h1, map_mul, hy, ← h2]
    ring
  obtain ⟨⟨c, hc⟩, hcc⟩ := (IsLocalization.eq_iff_exists p.primeCompl L).1 hkey
  simp only at hcc
  refine ⟨c * t', fun h => (Ideal.IsPrime.mem_or_mem ‹_› h).elim hc t'.2, c * a', ?_⟩
  apply Subtype.ext
  have e1 : (((c * t') • b : integralClosure A (FractionRing A)) : FractionRing A) =
      algebraMap A (FractionRing A) (c * t') * (b : FractionRing A) := by
    rw [← Algebra.smul_def]; rfl
  have e2 : ((algebraMap A (integralClosure A (FractionRing A)) (c * a') :
      integralClosure A (FractionRing A)) : FractionRing A) = algebraMap A (FractionRing A) (c * a') := rfl
  rw [e1, e2]
  rw [← hb, IsLocalization.mul_mk'_eq_mk'_of_mul, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul]
  congr 1
  linear_combination (-1 : A) * hcc

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IdealSectionsFromBase.exists_pow_le_conductor [IsNoetherianRing A]
    [Module.Finite A (integralClosure A (FractionRing A))] (I : Ideal A)
    (hloc : ∀ p : Ideal A, p.IsPrime → ¬ I ≤ p → ∀ b : integralClosure A (FractionRing A),
      ∃ t ∉ p, ∃ a : A, t • b = algebraMap A (integralClosure A (FractionRing A)) a) :
    ∃ s : ℕ, ∀ y ∈ (I.map (algebraMap A (integralClosure A (FractionRing A)))) ^ s,
      ∃ x : A, algebraMap A (integralClosure A (FractionRing A)) x = y := by
  classical
  set B := integralClosure A (FractionRing A)
  let N : Submodule A B := LinearMap.range (Algebra.linearMap A B)
  have hsupp : ∀ p : PrimeSpectrum A, p ∈ Module.support A (B ⧸ N) → I ≤ p.asIdeal := by
    intro p hp
    by_contra h
    refine absurd hp ?_
    rw [Module.notMem_support_iff']
    intro m
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective N m
    obtain ⟨t, ht, a, hab⟩ := hloc p.asIdeal p.2 h b
    refine ⟨t, ht, ?_⟩
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact ⟨a, hab.symm⟩
  have hrad : I ≤ (Module.annihilator A (B ⧸ N)).radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro p ⟨hp, hpp⟩
    apply hsupp ⟨p, hpp⟩
    rw [Module.support_eq_zeroLocus, PrimeSpectrum.mem_zeroLocus]
    exact hp
  obtain ⟨s, hs⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian I)
  refine ⟨s, fun y hy => ?_⟩
  rw [← Ideal.map_pow] at hy
  have key : ∀ z ∈ (I ^ s).map (algebraMap A B), ∀ c : B, c * z ∈ N := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨a, ha, rfl⟩ c
      have ha' := Module.mem_annihilator.1 (hs ha) (Submodule.Quotient.mk c)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at ha'
      rwa [mul_comm, ← Algebra.smul_def]
    · intro c; simp
    · intro x z _ _ hx hz c; rw [mul_add]; exact N.add_mem (hx c) (hz c)
    · intro d x _ hx c; rw [smul_eq_mul, ← mul_assoc]; exact hx (c * d)
  obtain ⟨x, hx⟩ := key y hy 1
  exact ⟨x, by simpa using hx⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NormalizedBlowupIntegralClosure.IdealSectionsFromBase.IdealSectionsFromBase
