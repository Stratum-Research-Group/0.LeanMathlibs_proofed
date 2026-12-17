import LargeCharacteristic.Mixed.LogGerm.SpecialBase
import LargeCharacteristic.Foundations.CompletionQuotient

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.Mixed

section LocalQuotient

variable {D : Type u} [CommRing D]

theorem muDecompLocal_map_isPrime (y W : Ideal D) [y.IsPrime] (hWy : W ≤ y) :
    (y.map (Ideal.Quotient.mk W)).IsPrime :=
  Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])

private theorem muDecompLocal_comap_map (y W : Ideal D) (hWy : W ≤ y) :
    y = (y.map (Ideal.Quotient.mk W)).comap (Ideal.Quotient.mk W) := by
  rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot,
    Ideal.mk_ker]
  exact (sup_eq_left.2 hWy).symm

private theorem muDecompLocal_localRingHom_surjective (y W : Ideal D) [y.IsPrime] (hWy : W ≤ y) :
    haveI := muDecompLocal_map_isPrime y W hWy
    Function.Surjective (Localization.localRingHom y (y.map (Ideal.Quotient.mk W))
      (Ideal.Quotient.mk W) (muDecompLocal_comap_map y W hWy)) := by
  have := muDecompLocal_map_isPrime y W hWy
  intro z
  obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective (y.map (Ideal.Quotient.mk W)).primeCompl z
  obtain ⟨a', rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨t', ht'⟩ := Ideal.Quotient.mk_surjective (t : D ⧸ W)
  have ht'y : t' ∈ y.primeCompl := by
    intro h
    apply t.2
    rw [← ht']
    exact Ideal.mem_map_of_mem _ h
  refine ⟨IsLocalization.mk' _ a' (⟨t', ht'y⟩ : y.primeCompl), ?_⟩
  rw [Localization.localRingHom_mk']
  congr 1
  exact Subtype.ext ht'

private theorem muDecompLocal_localRingHom_ker (y W : Ideal D) [y.IsPrime] (hWy : W ≤ y) :
    haveI := muDecompLocal_map_isPrime y W hWy
    RingHom.ker (Localization.localRingHom y (y.map (Ideal.Quotient.mk W))
      (Ideal.Quotient.mk W) (muDecompLocal_comap_map y W hWy)) =
      W.map (algebraMap D (Localization.AtPrime y)) := by
  have := muDecompLocal_map_isPrime y W hWy
  refine le_antisymm ?_ ?_
  · intro z hz
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective y.primeCompl z
    rw [RingHom.mem_ker, Localization.localRingHom_mk', IsLocalization.mk'_eq_zero_iff] at hz
    obtain ⟨⟨m, hm⟩, hma⟩ := hz
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective m
    have ht : t ∈ y.primeCompl := fun h => hm (Ideal.mem_map_of_mem _ h)
    have hta : t * a ∈ W := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
      exact hma
    have heq : IsLocalization.mk' (Localization.AtPrime y) a s =
        IsLocalization.mk' (Localization.AtPrime y) (a * t) (s * (⟨t, ht⟩ : y.primeCompl)) :=
      (IsLocalization.mk'_cancel _ _ _).symm
    change IsLocalization.mk' (Localization.AtPrime y) a s ∈ _
    rw [heq, IsLocalization.mk'_eq_mul_mk'_one]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (mul_comm t a ▸ hta))
  · rw [Ideal.map_le_iff_le_comap]
    intro w hw
    rw [Ideal.mem_comap, RingHom.mem_ker, Localization.localRingHom_to_map,
      Ideal.Quotient.eq_zero_iff_mem.2 hw, map_zero]

theorem muDecompLocal_completion_quotient_equiv [IsNoetherianRing D] (y W : Ideal D) [y.IsPrime]
    (hWy : W ≤ y) :
    haveI := muDecompLocal_map_isPrime y W hWy
    Nonempty ((logCompletion (Localization.AtPrime y) ⧸
        W.map (algebraMap D (logCompletion (Localization.AtPrime y)))) ≃+*
      logCompletion (Localization.AtPrime (y.map (Ideal.Quotient.mk W)))) := by
  have := muDecompLocal_map_isPrime y W hWy
  have : IsNoetherianRing (Localization.AtPrime y) :=
    IsLocalization.isNoetherianRing y.primeCompl _ inferInstance
  let f := Localization.localRingHom y (y.map (Ideal.Quotient.mk W)) (Ideal.Quotient.mk W)
    (muDecompLocal_comap_map y W hWy)
  have hf : Function.Surjective f := muDecompLocal_localRingHom_surjective y W hWy
  have hmax : (maximalIdeal (Localization.AtPrime y)).map f =
      maximalIdeal (Localization.AtPrime (y.map (Ideal.Quotient.mk W))) :=
    map_maximalIdeal_of_surjective f hf
  obtain ⟨E, -⟩ := completionQuotient_exists_ringEquiv f hf _ _ hmax
  have hk : (RingHom.ker f).map (algebraMap (Localization.AtPrime y)
      (logCompletion (Localization.AtPrime y))) =
      W.map (algebraMap D (logCompletion (Localization.AtPrime y))) := by
    rw [muDecompLocal_localRingHom_ker y W hWy, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq]
  exact ⟨(Ideal.quotEquivOfEq hk.symm).trans E⟩

private def muDecompLocal_residueMap [IsLocalRing D] (W : Ideal D) [IsLocalRing (D ⧸ W)] :
    ResidueField D →+* ResidueField (D ⧸ W) :=
  Ideal.Quotient.lift (maximalIdeal D) ((residue (D ⧸ W)).comp (Ideal.Quotient.mk W))
    (fun a ha => by
      rw [RingHom.comp_apply, residue_eq_zero_iff,
        ← map_maximalIdeal_of_surjective (Ideal.Quotient.mk W) Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ ha)

theorem muDecompLocal_isReduced [IsLocalRing D] [IsNoetherianRing D] {s : ℕ} {e : Fin s → D}
    {p₀ N₀ : ℕ} (hD : IsLogGerm D e p₀ N₀) (y W : Ideal D) [y.IsPrime] [W.IsPrime] (hWy : W ≤ y)
    (hpW : ((ringChar (ResidueField D) : ℕ) : D) ∈ W) :
    haveI := muDecompLocal_map_isPrime y W hWy
    IsReduced (logCompletion (Localization.AtPrime (y.map (Ideal.Quotient.mk W)))) := by
  have := muDecompLocal_map_isPrime y W hWy
  have hWt : W ≠ ⊤ := Ideal.IsPrime.ne_top inferInstance
  have := hD.isAdicComplete
  have : IsLocalRing (D ⧸ W) := sepFinite_quotient_isLocalRing W hWt
  have := hD.infinite_residueField
  have hcomp : IsAdicComplete (maximalIdeal (D ⧸ W)) (D ⧸ W) :=
    sepFinite_quotient_isAdicComplete W hWt
  set p := ringChar (ResidueField D) with hpdef
  have hpp : p.Prime := hD.prime_residueChar
  have h0 : ((p : ℕ) : D ⧸ W) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk W), Ideal.Quotient.eq_zero_iff_mem]
    exact hpW
  have hres : ringChar (ResidueField (D ⧸ W)) = p := by
    have : CharP (ResidueField (D ⧸ W)) p := by
      refine (CharP.charP_iff_prime_eq_zero hpp).2 ?_
      rw [← map_natCast (residue (D ⧸ W)), h0, map_zero]
    exact ringChar.eq _ p
  obtain ⟨n, -, hn, -⟩ := hD.equidimensional
  have hup : ringKrullDim (D ⧸ W) ≤ n := hn ▸ ringKrullDim_quotient_le W
  have hntop : ((n : ℕ) : WithBot ℕ∞) ≠ ⊤ := by
    show ((n : ℕ∞) : WithBot ℕ∞) ≠ ((⊤ : ℕ∞) : WithBot ℕ∞)
    exact WithBot.coe_injective.ne (ENat.natCast_ne_top n)
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ringKrullDim (D ⧸ W) = m := by
    have h0' : ringKrullDim (D ⧸ W) ≠ ⊥ := ringKrullDim_ne_bot
    have h1 : ringKrullDim (D ⧸ W) ≠ ⊤ := ne_top_of_le_ne_top hntop hup
    induction h : ringKrullDim (D ⧸ W) with
    | bot => exact absurd h h0'
    | coe z =>
      induction z with
      | top => exact absurd h h1
      | coe k => exact ⟨k, rfl⟩
  have hG : IsLogGerm (D ⧸ W) (Fin.elim0 : Fin 0 → D ⧸ W) p₀ (m + 1) := by
    refine ⟨inferInstance, hcomp, inferInstance,
      Infinite.of_injective _ (muDecompLocal_residueMap W).injective,
      ⟨m, le_rfl, hm, ?_⟩, hres ▸ hpp, hres ▸ hD.le_residueChar, Or.inl (hres ▸ h0),
      fun j => j.elim0, ?_⟩
    · intro P hP
      rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hP
      subst hP
      rw [ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _), hm]
    · rw [Set.range_eq_empty, Ideal.span_empty, Nat.cast_zero, add_zero]
      exact ringKrullDim_eq_of_ringEquiv (RingEquiv.quotientBot _)
  exact logSpecialStep_isReduced hG (y.map (Ideal.Quotient.mk W))

end LocalQuotient

end LargeCharacteristic.Mixed

end
