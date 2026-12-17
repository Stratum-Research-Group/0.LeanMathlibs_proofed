import LargeCharacteristic.Excellent.UnmixedAux

noncomputable section

universe u

open IsLocalRing Polynomial

namespace LargeCharacteristic

namespace Excellent

theorem unmixedCaseHeight_le {O : Type u} [CommRing O] [IsLocalRing O] [IsDomain O]
    [IsNoetherianRing O] (hcat : IsCatenaryRing (Polynomial O)) {A : Type u} [CommRing A]
    [IsDomain A] [Algebra O A] (hinj : Function.Injective (algebraMap O A)) (x : A)
    (Q : Ideal (Algebra.adjoin O {x})) [Q.IsPrime]
    (hm : (maximalIdeal O).map (algebraMap O (Algebra.adjoin O {x})) ≤ Q)
    (hx : (⟨x, Algebra.self_mem_adjoin_singleton O x⟩ - 1 : Algebra.adjoin O {x}) ∈ Q) :
    ringKrullDim O ≤ (Q.height : WithBot ℕ∞) := by
  classical
  let xs : Algebra.adjoin O {x} := ⟨x, Algebra.self_mem_adjoin_singleton O x⟩
  let ψ : Polynomial O →ₐ[O] Algebra.adjoin O {x} := Polynomial.aeval xs
  have hψsurj : Function.Surjective ψ := by
    rintro ⟨y, hy⟩
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
    obtain ⟨f, rfl⟩ := hy
    refine ⟨f, Subtype.ext ?_⟩
    simp [ψ, xs, Polynomial.aeval_subalgebra_coe]
  have hinjS : Function.Injective (algebraMap O (Algebra.adjoin O {x})) := by
    intro a b hab
    apply hinj
    have := congrArg Subtype.val hab
    simpa using this
  let M : Ideal (Polynomial O) := Q.comap (ψ : Polynomial O →+* Algebra.adjoin O {x})
  haveI : M.IsPrime := Ideal.comap_isPrime _ _
  let Q0 : Ideal (Polynomial O) := RingHom.ker (ψ : Polynomial O →+* Algebra.adjoin O {x})
  haveI : Q0.IsPrime := RingHom.ker_isPrime _
  have hQ0M : Q0 ≤ M := fun f hf => by
    show ψ f ∈ Q
    have h0 : ψ f = 0 := RingHom.mem_ker.mp hf
    rw [h0]
    exact Q.zero_mem
  have hQ0C : Q0.comap Polynomial.C = ⊥ := by
    ext a
    simp only [Ideal.mem_comap, RingHom.mem_ker, Ideal.mem_bot]
    constructor
    · intro h
      apply hinjS
      rw [map_zero]
      have : ψ (Polynomial.C a) = algebraMap O _ a := Polynomial.aeval_C xs a
      rw [← this]
      exact h
    · rintro rfl
      simp
  have h2 := unmixedAux_height_le_one_of_comap_C Q0 hQ0C
  have h3 := unmixedAux_height_le_of_isCatenary hcat Q0 M hQ0M
  let e : Polynomial O ⧸ Q0 ≃+* Algebra.adjoin O {x} :=
    RingHom.quotientKerEquivOfSurjective (f := (ψ : Polynomial O →+* Algebra.adjoin O {x})) hψsurj
  have hMe : M.map (Ideal.Quotient.mk Q0) = Q.comap e := by
    ext y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [Ideal.mem_quotient_iff_mem hQ0M, Ideal.mem_comap, Ideal.mem_comap]
    rfl
  have h4 : (M.map (Ideal.Quotient.mk Q0)).height = Q.height := by
    rw [hMe, RingEquiv.height_comap]
  obtain ⟨l, hlast, hlen⟩ := (maximalIdeal O).exists_ltSeries_length_eq_height
  let F : PrimeSpectrum O → PrimeSpectrum (Polynomial O) := fun P =>
    ⟨P.asIdeal.map Polynomial.C, haveI := P.2; Ideal.isPrime_map_C_of_isPrime⟩
  have hF : StrictMono F := by
    intro P P' hPP'
    refine lt_of_le_of_ne (Ideal.map_mono hPP'.le) ?_
    intro heq
    obtain ⟨a, haP', haP⟩ := Set.exists_of_ssubset hPP'
    apply haP
    have h1 : Polynomial.C a ∈ P'.asIdeal.map Polynomial.C := Ideal.mem_map_of_mem _ haP'
    have h2 : Polynomial.C a ∈ P.asIdeal.map Polynomial.C := by
      have := congrArg PrimeSpectrum.asIdeal heq
      simp only [F] at this
      rw [this]
      exact h1
    have := (Ideal.mem_map_C_iff.mp h2) 0
    simpa using this
  let l' := l.map F hF
  have hmM : (maximalIdeal O).map Polynomial.C ≤ M := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    show ψ (Polynomial.C a) ∈ Q
    rw [show ψ (Polynomial.C a) = algebraMap O _ a from Polynomial.aeval_C xs a]
    exact hm (Ideal.mem_map_of_mem _ ha)
  have hXM : (Polynomial.X - Polynomial.C 1 : Polynomial O) ∈ M := by
    show ψ (Polynomial.X - Polynomial.C 1) ∈ Q
    simpa [ψ, xs] using hx
  have hXnot : (Polynomial.X - Polynomial.C 1 : Polynomial O) ∉ (maximalIdeal O).map Polynomial.C := by
    intro h
    have := (Ideal.mem_map_C_iff.mp h) 1
    simp only [Polynomial.coeff_sub, Polynomial.coeff_X_one, Polynomial.coeff_C_succ, sub_zero] at this
    exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr this)
  have hlast' : l'.last < (⟨M, inferInstance⟩ : PrimeSpectrum (Polynomial O)) := by
    have h1 : l'.last = F l.last := rfl
    rw [h1, hlast]
    refine lt_of_le_of_ne (show (maximalIdeal O).map Polynomial.C ≤ M from hmM) fun heq => hXnot ?_
    have h5 := congrArg PrimeSpectrum.asIdeal heq
    simp only [F] at h5
    rw [h5]
    exact hXM
  let l'' := l'.snoc ⟨M, inferInstance⟩ hlast'
  have hlen'' : l''.length = l.length + 1 := by
    simp [l'', l']
  have hMh : ((l.length + 1 : ℕ) : ℕ∞) ≤ M.height := by
    rw [PrimeSpectrum.height_eq_orderHeight (⟨M, inferInstance⟩ : PrimeSpectrum (Polynomial O)), ← hlen'']
    have := Order.length_le_height_last (p := l'')
    rw [RelSeries.last_snoc] at this
    exact_mod_cast this
  have hfin : ((l.length + 1 : ℕ) : ℕ∞) ≤ 1 + Q.height := by
    calc ((l.length + 1 : ℕ) : ℕ∞) ≤ M.height := hMh
      _ ≤ Q0.height + (M.map (Ideal.Quotient.mk Q0)).height := h3
      _ ≤ 1 + Q.height := by rw [h4]; exact add_le_add h2 le_rfl
  have hn : ((l.length : ℕ) : ℕ∞) ≤ Q.height := by
    rw [Nat.cast_add, Nat.cast_one, add_comm] at hfin
    exact (ENat.add_le_add_iff_left (by simp)).mp hfin
  rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim, ← hlen]
  exact_mod_cast hn

end Excellent

end LargeCharacteristic

end
