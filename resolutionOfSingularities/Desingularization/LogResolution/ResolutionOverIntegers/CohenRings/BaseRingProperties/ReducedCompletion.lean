import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.BaseRingProperties.CompletionRingHomUniqueness
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.ReducedCompletion
open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison IsLocalRing
universe u

theorem exists_mul_mem_map_pow_of_isNilpotent {B C : Type u} [CommRing B] [IsNoetherianRing B] [CommRing C] [Algebra B C] [Module.Finite B C]
    (P : Ideal B) [hP : P.IsPrime]
    (hC : ∀ (Q : Ideal C) [Q.IsPrime], IsReduced (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime Q)))
    (a : CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) (ha : IsNilpotent a) (k : ℕ) (b : B)
    (hb : a - algebraMap _ _ (algebraMap B (Localization.AtPrime P) b) ∈
      (maximalIdeal (Localization.AtPrime P) ^ k).map (algebraMap _ (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)))) :
    ∃ u ∉ P, algebraMap B C (u * b) ∈ (P ^ k).map (algebraMap B C) := by
  have : IsNoetherianRing C := IsNoetherianRing.of_finite B C
  by_contra hn
  push Not at hn
  let I : Ideal C := ((P ^ k).map (algebraMap B C)).colon {algebraMap B C b}
  have hI : ∀ t, t ∈ I ↔ t * algebraMap B C b ∈ (P ^ k).map (algebraMap B C) := fun t => by
    simp only [I, Submodule.mem_colon_singleton, smul_eq_mul]
  obtain ⟨Q, hIQ, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral P I fun u hu => by
    by_contra hu'
    exact hn u hu' (by rw [map_mul]; exact (hI _).1 hu)
  set A := Localization.AtPrime P
  set D := Localization.AtPrime Q
  let f : A →+* D := Localization.localRingHom P Q (algebraMap B C) hQP.symm
  have hf : ∀ x, f (algebraMap B A x) = algebraMap C D (algebraMap B C x) := fun x =>
    Localization.localRingHom_to_map P Q _ hQP.symm x
  have hmin : Q ∈ (P.map (algebraMap B C)).minimalPrimes := by
    refine ⟨⟨hQ, Ideal.map_le_iff_le_comap.2 hQP.ge⟩, fun Q' ⟨hQ', hle⟩ hle' x hx => ?_⟩
    by_contra hx'
    have := Ideal.comap_lt_comap_of_integral_mem_sdiff (R := B) hle' ⟨hx, hx'⟩ (Algebra.IsIntegral.isIntegral x)
    rw [hQP] at this
    exact this.not_ge (Ideal.map_le_iff_le_comap.1 hle)
  have hrad := IsLocalization.AtPrime.radical_map_of_mem_minimalPrimes D Q _ hmin
  rw [Localization.AtPrime.map_eq_maximalIdeal] at hrad
  obtain ⟨c, hc⟩ := Ideal.exists_pow_le_of_le_radical_of_fg_radical hrad.ge (IsNoetherian.noetherian _)
  set J : Ideal D := ((P ^ k).map (algebraMap B C)).map (algebraMap C D) with hJ
  have hJ1 : maximalIdeal D ^ (c * k) ≤ J := by
    rw [pow_mul, hJ, Ideal.map_pow, Ideal.map_pow]
    exact Ideal.pow_right_mono hc k
  have hJ2 : (maximalIdeal A ^ k).map f ≤ J := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow, Ideal.map_map, hJ, Ideal.map_map]
    exact le_of_eq (by congr 1; exact RingHom.ext hf)
  have c' := isCompletionOf_localCompletion D
  have := c'.ff
  have hr := hC Q
  have h0 : localCompletionMap f a = 0 := (ha.map (localCompletionMap f)).eq_zero
  have hcomp : (localCompletionMap f).comp (algebraMap A _) = (algebraMap D _).comp f := RingHom.ext (localCompletionMap_algebraMap f)
  have h1 := Ideal.mem_map_of_mem (localCompletionMap f) hb
  rw [Ideal.map_map, hcomp, ← Ideal.map_map, map_sub, h0, zero_sub, neg_mem_iff, localCompletionMap_algebraMap] at h1
  have h2 : f (algebraMap B A b) ∈ (maximalIdeal A ^ k).map f := by
    have := Ideal.mem_comap.2 h1
    rwa [Ideal.comap_map_eq_self_of_faithfullyFlat] at this
  have h3 := hJ2 h2
  rw [hf] at h3
  obtain ⟨t, ht, h4⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl D _ _).1 h3
  exact ht (hIQ ((hI t).2 h4))

theorem isReduced_localCompletion_of_finite_family {B : Type u} [CommRing B] [IsNoetherianRing B] {ι : Type u} [Finite ι] (C : ι → Type u) [∀ i, CommRing (C i)]
    [∀ i, Algebra B (C i)] [∀ i, Module.Finite B (C i)] (P : Ideal B) [hP : P.IsPrime]
    (hC : ∀ i (Q : Ideal (C i)) [Q.IsPrime], IsReduced (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime Q)))
    (hk : ∀ b : B, (∀ i, algebraMap B (C i) b = 0) → algebraMap B (Localization.AtPrime P) b = 0) :
    IsReduced (CohenStructureAndGRings.LocalCompletion (Localization.AtPrime P)) := by
  classical
  have := Fintype.ofFinite ι
  set A := Localization.AtPrime P
  have c := isCompletionOf_localCompletion A
  have := c.noeth
  let g : B →ₗ[B] (∀ i, C i) := LinearMap.pi fun i => Algebra.linearMap B (C i)
  obtain ⟨r, hr⟩ := Ideal.exists_pow_inf_eq_pow_smul P (LinearMap.range g)
  refine ⟨fun a ha => ?_⟩
  rw [← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (CohenStructureAndGRings.LocalCompletion A)) (maximalIdeal.isMaximal _).ne_top,
    Ideal.mem_iInf]
  intro k
  obtain ⟨x, hx⟩ := CompletionSeparability.exists_sub_mem_map_maximalIdeal_pow c (k + r) a
  obtain ⟨⟨b, s⟩, hbs⟩ := IsLocalization.surj P.primeCompl x
  simp only at hbs
  have hx' : a * algebraMap A _ (algebraMap B A s) - algebraMap _ _ (algebraMap B A b) ∈
      (maximalIdeal A ^ (k + r)).map (algebraMap A (CohenStructureAndGRings.LocalCompletion A)) := by
    rw [← hbs, map_mul, ← sub_mul]; exact Ideal.mul_mem_right _ _ hx
  choose u hu hub using fun i => exists_mul_mem_map_pow_of_isNilpotent P (hC i) _ ((Commute.all _ _).isNilpotent_mul_right ha) (k + r) b hx'
  let U : B := ∏ i, u i
  have hU : U ∉ P := fun h => by
    obtain ⟨i, -, hi⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hP)).1 h
    exact hu i hi
  have h1 : g (U * b) ∈ (P ^ (k + r) • ⊤ : Submodule B (∀ i, C i)) := by
    rw [← Finset.univ_sum_single (g (U * b))]
    refine Submodule.sum_mem _ fun i _ => ?_
    have h2 : algebraMap B (C i) (U * b) ∈ (P ^ (k + r) • ⊤ : Submodule B (C i)) := by
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
      obtain ⟨w, hw⟩ := Finset.dvd_prod_of_mem u (Finset.mem_univ i)
      have : U * b = w * (u i * b) := by simp only [U]; rw [hw]; ring
      rw [this, map_mul]
      exact Ideal.mul_mem_left _ _ (hub i)
    have h3 := Submodule.mem_map_of_mem (f := LinearMap.single B C i) h2
    rw [Submodule.map_smul''] at h3
    exact Submodule.smul_mono le_rfl le_top h3
  have h4 : g (U * b) ∈ (P ^ k • LinearMap.range g : Submodule B (∀ i, C i)) := by
    have : g (U * b) ∈ (P ^ (k + r) • ⊤ ⊓ LinearMap.range g : Submodule B (∀ i, C i)) := ⟨h1, ⟨_, rfl⟩⟩
    rw [hr _ (Nat.le_add_left r k), Nat.add_sub_cancel] at this
    exact Submodule.smul_mono le_rfl inf_le_right this
  rw [LinearMap.range_eq_map, ← Submodule.map_smul''] at h4
  obtain ⟨b', hb', e⟩ := h4
  have hb'' : b' ∈ P ^ k := by simpa using hb'
  have h5 : algebraMap B A (U * b - b') = 0 := hk _ fun i => by
    have := congrFun e i
    simp only [g, LinearMap.pi_apply, Algebra.linearMap_apply] at this
    rw [map_sub, this, sub_self]
  have hu1 : IsUnit (algebraMap B A U) := IsLocalization.map_units A (⟨U, hU⟩ : P.primeCompl)
  have hu2 : IsUnit (algebraMap B A s) := IsLocalization.map_units A s
  have h6 : x ∈ maximalIdeal A ^ k := by
    rw [← Ideal.mul_unit_mem_iff_mem _ hu2, hbs, ← Ideal.unit_mul_mem_iff_mem _ hu1, ← map_mul, (sub_eq_zero.1 ((map_sub _ _ _).symm.trans h5) :),
      ← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hb''
  rw [← c.maxl, ← Ideal.map_pow, ← sub_add_cancel a (algebraMap A _ x)]
  exact add_mem (Ideal.map_mono (Ideal.pow_le_pow_right (Nat.le_add_right k r)) hx) (Ideal.mem_map_of_mem _ h6)

theorem reducedCompletion_of_finiteNormalization {Λ : Type u} [CommRing Λ] [IsNoetherianRing Λ] (hF : FiniteNormalization Λ) (hN : NormalCompletion Λ) :
    ReducedCompletion Λ := by
  intro B _ _ _ P hP hred
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing Λ B
  have hfin : Finite (minimalPrimes B) := (minimalPrimes.finite_of_isNoetherianRing B).to_subtype
  have hpr : ∀ q : minimalPrimes B, q.1.IsPrime := fun q => q.2.1.1
  let C : minimalPrimes B → Type u := fun q => integralClosure (B ⧸ q.1) (FractionRing (B ⧸ q.1))
  have hf1 : ∀ q, Module.Finite (B ⧸ q.1) (C q) := fun q => hF (B ⧸ q.1)
  have hf2 : ∀ q, Module.Finite B (C q) := fun q => Module.Finite.trans (B ⧸ q.1) (C q)
  refine isReduced_localCompletion_of_finite_family C P (fun q Q _ => ?_) fun b hb => ?_
  · have : Algebra.FiniteType Λ (C q) := Algebra.FiniteType.trans (S := B ⧸ q.1) inferInstance inferInstance
    have : IsIntegrallyClosed (C q) := integralClosure.isIntegrallyClosedOfFiniteExtension (FractionRing (B ⧸ q.1))
    have hd := (hN (C q) Q inferInstance (isIntegrallyClosed_of_isLocalization _ Q.primeCompl Q.primeCompl_le_nonZeroDivisors)).1
    infer_instance
  · have hn : b ∈ (⊥ : Ideal B).radical := by
      rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
      intro q hq
      have h1 := hb ⟨q, hq⟩
      have := hpr ⟨q, hq⟩
      have h2 : algebraMap (B ⧸ q) (FractionRing (B ⧸ q)) (Ideal.Quotient.mk q b) = 0 := congrArg Subtype.val h1
      exact Ideal.Quotient.eq_zero_iff_mem.1 (IsFractionRing.to_map_eq_zero_iff.1 h2)
    obtain ⟨n, hn⟩ := hn
    exact IsNilpotent.eq_zero ⟨n, by rw [← map_pow, Ideal.mem_bot.1 hn, map_zero]⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChartCorrespondence.ReducedCompletion
