import Mathlib
namespace Desingularization.FunctorialResolution.ConductorPowers

variable {A : Type*} [CommRing A]

theorem exists_smul_mem_of_isIntegrallyClosed {L : Type*} [CommRing L] [Algebra A L] (p : Ideal A) [p.IsPrime]
    [IsLocalization.AtPrime L p] [IsDomain L] [IsIntegrallyClosed L]
    (b : integralClosure A (FractionRing A)) :
    ∃ t ∉ p, ∃ a : A, t • b = algebraMap A (integralClosure A (FractionRing A)) a := by
  classical
  let K := FractionRing L
  have hne : ∀ y : nonZeroDivisors A, algebraMap A L y ≠ 0 := by
    intro y h
    rw [IsLocalization.map_eq_zero_iff p.primeCompl L] at h
    obtain ⟨u, hu⟩ := h
    exact u.2 (by rw [(mem_nonZeroDivisors_iff.mp y.2).2 _ hu]; exact p.zero_mem)
  have hg : ∀ y : nonZeroDivisors A,
      IsUnit (((algebraMap L K).comp (algebraMap A L)) y) := by
    intro y
    rw [isUnit_iff_ne_zero, RingHom.comp_apply]
    exact (map_ne_zero_iff _ (IsFractionRing.injective L K)).mpr (hne y)
  let φ : FractionRing A →+* K := IsLocalization.lift (M := nonZeroDivisors A) hg
  have hφ : ∀ r : A, φ (algebraMap A (FractionRing A) r) = algebraMap L K (algebraMap A L r) :=
    fun r => IsLocalization.lift_eq hg r
  have hint : IsIntegral L (φ b) := by
    obtain ⟨f, hfm, hf⟩ := (b.2 : IsIntegral A (b : FractionRing A))
    refine ⟨f.map (algebraMap A L), hfm.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap L K).comp (algebraMap A L) = φ.comp (algebraMap A (FractionRing A)) := by
      ext r; exact (hφ r).symm
    rw [hcomp, ← Polynomial.hom_eval₂, hf, map_zero]
  obtain ⟨c, hc⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  obtain ⟨⟨a', t'⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl c
  obtain ⟨⟨x, s⟩, hxs⟩ := IsLocalization.mk'_surjective (nonZeroDivisors A) (b : FractionRing A)
  simp only at hc hxs
  have h1 : algebraMap A L (x * t') = algebraMap A L (a' * s) := by
    apply IsFractionRing.injective L K
    have e1 : φ (b : FractionRing A) * algebraMap L K (algebraMap A L s) =
        algebraMap L K (algebraMap A L x) := by
      rw [← hxs, ← hφ, ← hφ, ← map_mul, IsLocalization.mk'_spec]
    have e2 : IsLocalization.mk' L a' t' * algebraMap A L t' = algebraMap A L a' :=
      IsLocalization.mk'_spec L a' t'
    simp only [map_mul]
    rw [← e1, ← e2, map_mul, hc]
    ring
  obtain ⟨u, hu⟩ := (IsLocalization.eq_iff_exists p.primeCompl L).mp h1
  refine ⟨u * t', p.primeCompl.mul_mem u.2 t'.2, u * a', ?_⟩
  apply Subtype.ext
  show (u * t' : A) • (b : FractionRing A) = algebraMap A (FractionRing A) (u * a')
  rw [← hxs, Algebra.smul_def, IsLocalization.mul_mk'_eq_mk'_of_mul,
    IsLocalization.mk'_eq_iff_eq_mul, ← map_mul]
  congr 1
  linear_combination hu

theorem exists_pow_le_conductor [IsNoetherianRing A]
    [Module.Finite A (integralClosure A (FractionRing A))] (I : Ideal A)
    (hloc : ∀ p : Ideal A, p.IsPrime → ¬ I ≤ p → ∀ b : integralClosure A (FractionRing A),
      ∃ t ∉ p, ∃ a : A, t • b = algebraMap A (integralClosure A (FractionRing A)) a) :
    ∃ s : ℕ, ∀ y ∈ (I.map (algebraMap A (integralClosure A (FractionRing A)))) ^ s,
      ∃ x : A, algebraMap A (integralClosure A (FractionRing A)) x = y := by
  classical
  let R : Submodule A (integralClosure A (FractionRing A)) :=
    LinearMap.range (Algebra.linearMap A (integralClosure A (FractionRing A)))
  let J : Ideal A := R.colon Set.univ
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin (R := A) (M := integralClosure A (FractionRing A))
  have key : ∀ q : Ideal A, q.IsPrime → ¬ I ≤ q → ¬ J ≤ q := by
    intro q hq hIq hJq
    choose t ht a ha using fun i => hloc q hq hIq (g i)
    have hprod : (∏ i, t i) ∉ q := by
      rw [Ideal.IsPrime.prod_mem_iff]
      rintro ⟨i, -, hi⟩
      exact ht i hi
    apply hprod
    apply hJq
    rw [Submodule.mem_colon]
    rintro b -
    have hb : b ∈ Submodule.span A (Set.range g) := hg ▸ Submodule.mem_top
    induction hb using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i, rfl⟩ := hy
      rw [← Finset.mul_prod_erase Finset.univ t (Finset.mem_univ i), mul_comm, mul_smul, ha i]
      exact R.smul_mem _ ⟨a i, rfl⟩
    | zero => rw [smul_zero]; exact R.zero_mem
    | add y z _ _ hy hz => rw [smul_add]; exact R.add_mem hy hz
    | smul d y _ hy => rw [smul_comm]; exact R.smul_mem d hy
  have hrad : I ≤ J.radical := by
    rw [Ideal.radical_eq_sInf]
    refine le_sInf fun q ⟨hJq, hq⟩ => ?_
    by_contra h
    exact key q hq h hJq
  obtain ⟨s, hs⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hrad (IsNoetherian.noetherian I)
  refine ⟨s, fun y hy => ?_⟩
  rw [← Ideal.map_pow] at hy
  suffices H : ∀ z ∈ (I ^ s).map (algebraMap A (integralClosure A (FractionRing A))),
      ∀ c : integralClosure A (FractionRing A),
        ∃ x : A, algebraMap A (integralClosure A (FractionRing A)) x = c * z by
    simpa using H y hy 1
  intro z hz
  induction hz using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨i, hi, rfl⟩ := hw
    intro c
    obtain ⟨x, hx⟩ := (Submodule.mem_colon.mp (hs hi)) c (Set.mem_univ _)
    refine ⟨x, ?_⟩
    rw [Algebra.linearMap_apply] at hx
    rw [hx, Algebra.smul_def, mul_comm]
  | zero => intro c; exact ⟨0, by simp⟩
  | add w v _ _ hw hv =>
    intro c
    obtain ⟨x₁, h₁⟩ := hw c
    obtain ⟨x₂, h₂⟩ := hv c
    exact ⟨x₁ + x₂, by rw [map_add, h₁, h₂, mul_add]⟩
  | smul d w _ hw =>
    intro c
    obtain ⟨x, hx⟩ := hw (c * d)
    exact ⟨x, by rw [hx, smul_eq_mul, mul_assoc]⟩

end Desingularization.FunctorialResolution.ConductorPowers
