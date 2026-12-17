import Foliation.Curves.GaloisCharts.WeightedOrderStatements

namespace Foliation.Curves.GaloisCharts

open IsLocalRing Polynomial

universe u

theorem existsWeightedRootExtension : ExistsWeightedRootExtension.{u} := by
  intro O _ _ _ _ n x hspan hdim hinf w hw
  classical
  let K := FractionRing O
  let Ω := AlgebraicClosure K
  have hz : ∀ i, ∃ z : Ω, z ^ w i = algebraMap O Ω (x i) := fun i => IsAlgClosed.exists_pow_nat_eq _ (hw i)
  choose z hzeq using hz
  let S : Subalgebra O Ω := Algebra.adjoin O (Set.range z)
  have hint : ∀ a ∈ Set.range z, IsIntegral O a := by
    rintro _ ⟨i, rfl⟩
    refine ⟨X ^ w i - C (x i), monic_X_pow_sub_C _ (hw i).ne', ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, hzeq, sub_self]
  haveI : Module.Finite O S := Algebra.finite_adjoin_of_finite_of_isIntegral (Set.finite_range z) hint
  haveI : IsNoetherianRing S := IsNoetherianRing.of_finite O S
  haveI : Algebra.IsIntegral O S := Algebra.IsIntegral.of_finite O S
  have hOΩ : Function.Injective (algebraMap O Ω) := by
    rw [IsScalarTower.algebraMap_eq O K Ω]
    exact (algebraMap K Ω).injective.comp (IsFractionRing.injective O K)
  have hinj : Function.Injective (algebraMap O S) := by
    intro a b hab
    apply hOΩ
    have := congrArg (fun s : S => (s : Ω)) hab
    simpa using this
  let y : Fin n → S := fun i => ⟨z i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  have hyx : ∀ i, y i ^ w i = algebraMap O S (x i) := fun i => Subtype.ext (by simp [y, hzeq])
  set M : Ideal S := Ideal.span (Set.range y) with hM
  have hyM : ∀ i, y i ∈ M := fun i => Ideal.subset_span ⟨i, rfl⟩
  have hxM : ∀ i, algebraMap O S (x i) ∈ M := fun i => by
    rw [← hyx]; exact Ideal.pow_mem_of_mem M (hyM i) _ (hw i)
  have hmc : maximalIdeal O ≤ M.comap (algebraMap O S) := by
    rw [← hspan, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    exact hxM i
  have hprime : ∀ Q : Ideal S, Q.IsPrime → maximalIdeal O ≤ Q.comap (algebraMap O S) → M ≤ Q := by
    intro Q hQ hmQ
    rw [hM, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    have hx : algebraMap O S (x i) ∈ Q := hmQ (hspan ▸ Ideal.subset_span ⟨i, rfl⟩)
    rw [← hyx] at hx
    exact hQ.mem_of_pow_mem _ hx
  have hMne : M ≠ ⊤ := by
    obtain ⟨N, hN, -⟩ := Ideal.exists_le_maximal (⊥ : Ideal S) bot_ne_top
    have hNc : (N.comap (algebraMap O S)).IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal N
    have hNm : N.comap (algebraMap O S) = maximalIdeal O := IsLocalRing.eq_maximalIdeal hNc
    intro htop
    have := hprime N hN.isPrime (le_of_eq hNm.symm)
    rw [htop] at this
    exact hN.ne_top (top_le_iff.1 this)

  have hconst : ∀ r : S, ∃ a : O, r - algebraMap O S a ∈ M := by
    rintro ⟨r, hr⟩
    induction hr using Algebra.adjoin_induction with
    | mem ω hω =>
      obtain ⟨i, rfl⟩ := hω
      exact ⟨0, by rw [_root_.map_zero, sub_zero]; exact hyM i⟩
    | algebraMap a =>
      exact ⟨a, by rw [show (⟨algebraMap O Ω a, _⟩ : S) = algebraMap O S a from rfl, sub_self]; exact M.zero_mem⟩
    | add ω₁ ω₂ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨a, ha⟩ := ih₁
      obtain ⟨b, hb⟩ := ih₂
      refine ⟨a + b, ?_⟩
      have e : (⟨ω₁ + ω₂, Subalgebra.add_mem _ h₁ h₂⟩ : S) - algebraMap O S (a + b) =
          ((⟨ω₁, h₁⟩ : S) - algebraMap O S a) + ((⟨ω₂, h₂⟩ : S) - algebraMap O S b) := by
        rw [_root_.map_add]; ext; simp; ring
      rw [e]; exact M.add_mem ha hb
    | mul ω₁ ω₂ h₁ h₂ ih₁ ih₂ =>
      obtain ⟨a, ha⟩ := ih₁
      obtain ⟨b, hb⟩ := ih₂
      refine ⟨a * b, ?_⟩
      have e : (⟨ω₁ * ω₂, Subalgebra.mul_mem _ h₁ h₂⟩ : S) - algebraMap O S (a * b) =
          ((⟨ω₁, h₁⟩ : S) - algebraMap O S a) * (⟨ω₂, h₂⟩ : S) +
            algebraMap O S a * ((⟨ω₂, h₂⟩ : S) - algebraMap O S b) := by
        rw [_root_.map_mul]; ext; simp; ring
      rw [e]; exact M.add_mem (M.mul_mem_right _ ha) (M.mul_mem_left _ hb)
  have hcomap : M.comap (algebraMap O S) = maximalIdeal O := by
    refine ((maximalIdeal.isMaximal O).eq_of_le ?_ hmc).symm
    intro h
    apply hMne
    rw [Ideal.eq_top_iff_one] at h ⊢
    simpa using h
  have hMmax : M.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h => hMne ((Ideal.eq_top_iff_one _).2 h), fun J r hMJ hr hrJ => ?_⟩
    obtain ⟨a, ha⟩ := hconst r
    have haU : IsUnit a := by
      by_contra hna
      apply hr
      have : algebraMap O S a ∈ M := hmc ((IsLocalRing.mem_maximalIdeal a).2 hna)
      have := M.add_mem ha this
      rwa [sub_add_cancel] at this
    have haJ : algebraMap O S a ∈ J := by
      have := J.sub_mem hrJ (hMJ ha)
      rwa [sub_sub_cancel] at this
    rw [← Ideal.eq_top_iff_one]
    exact Ideal.eq_top_of_isUnit_mem J haJ (haU.map _)
  refine ⟨S, inferInstance, inferInstance, inferInstance, M, y, hMmax, ?_, rfl, ?_, hyx, hcomap⟩
  ·
    have hinj' := Ideal.quotientMap_injective (I := M) (f := algebraMap O S)
    haveI : Infinite (O ⧸ M.comap (algebraMap O S)) := by rw [hcomap]; exact hinf
    exact Infinite.of_injective _ hinj'
  ·
    have hm : (maximalIdeal O).height = n := by
      have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := O)
      rw [hdim] at h
      exact_mod_cast h
    let pm : PrimeSpectrum O := ⟨maximalIdeal O, inferInstance⟩
    have hpm : Order.height pm = n := by rw [← PrimeSpectrum.height_eq_orderHeight]; exact hm
    obtain ⟨l, hlast, hlen⟩ := Order.exists_series_of_le_height pm (le_of_eq hpm.symm)
    obtain ⟨P0, -, hP0p, hP0⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (S := S) l.head.asIdeal ⊥ (by
      intro a ha
      rw [Ideal.mem_comap, Ideal.mem_bot, ← _root_.map_zero (algebraMap O S)] at ha
      rw [hinj ha]; exact Ideal.zero_mem _)
    haveI := hP0p
    haveI : P0.LiesOver l.head.asIdeal := ⟨hP0.symm⟩
    obtain ⟨L, hLlen, -, hLmap⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P0
    have h2 := congrArg List.getLast? hLmap
    rw [List.getLast?_map, List.getLast?_eq_getLast (by simp [RelSeries.toList]),
      List.getLast?_eq_getLast (by simp [RelSeries.toList]), RelSeries.getLast_toList,
      RelSeries.getLast_toList, hlast] at h2
    simp only [Option.map_some, Option.some.injEq] at h2
    have hQ : (L.last.asIdeal).comap (algebraMap O S) = maximalIdeal O := by
      have := congrArg PrimeSpectrum.asIdeal h2
      simpa [pm] using this
    have hMQ : M ≤ L.last.asIdeal := hprime _ L.last.isPrime (le_of_eq hQ.symm)
    have hQM : M = L.last.asIdeal := hMmax.eq_of_le L.last.isPrime.ne_top hMQ
    rw [hQM, PrimeSpectrum.height_eq_orderHeight, ← hlen, ← hLlen]
    exact Order.length_le_height_last

end Foliation.Curves.GaloisCharts
