import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PolydiscInvariance.MonicSimpleRootOfAdjoin
open Polynomial TensorProduct Algebra
open scoped nonZeroDivisors
namespace Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords.EtaleLocalMonogenic
universe u

set_option backward.isDefEq.respectTransparency false in
theorem exists_finite_subalgebra_awayMap_bijective (R₀ B : Type u) [CommRing R₀] [CommRing B] [IsDomain B] [Algebra R₀ B] [Algebra.Etale R₀ B]
    (Q : Ideal B) [Q.IsPrime] : ∃ S' : Subalgebra R₀ B, Module.Finite R₀ S' ∧ ∃ r : S', r.1 ∉ Q ∧
      Function.Bijective (Localization.awayMap S'.val.toRingHom r) ∧ IsUnramifiedAt R₀ (Q.under S') := by
  obtain ⟨S', hS', r, hrQ, hr⟩ := Algebra.QuasiFiniteAt.exists_fg_and_exists_notMem_and_awayMap_bijective (R := R₀) Q
  have : Module.Finite R₀ S' := ⟨(Submodule.fg_top _).mpr hS'⟩
  have : FormallyUnramified R₀ (Localization.Away r) :=
    .of_equiv (AlgEquiv.ofBijective (Localization.awayMapₐ S'.val r) hr :).symm
  have : IsUnramifiedAt R₀ (Ideal.under (↥S') Q) := by
    rw [← basicOpen_subset_unramifiedLocus_iff] at this
    exact @this ⟨Q.under S', inferInstance⟩ hrQ
  exact ⟨S', inferInstance, r, hrQ, hr, this⟩

set_option backward.isDefEq.respectTransparency false in
theorem exists_standardEtale_localization_bijective_of_isUnramifiedAt (R₀ S : Type u) [CommRing R₀] [CommRing S] [Algebra R₀ S] [Module.Finite R₀ S]
    (Q' : Ideal S) [Q'.IsPrime] [IsUnramifiedAt R₀ Q'] : ∃ x : S, ∃ q : R₀[X], q.Monic ∧ aeval x q = 0 ∧
      aeval x (derivative q) ∉ Q' ∧
      Function.Bijective (Localization.localRingHom (Q'.under R₀[x]) Q' (R₀[x]).val rfl) := by
  obtain ⟨x, hQ', hQ'Q⟩ :=
    Algebra.IsUnramifiedAt.exists_primesOver_under_adjoin_eq_singleton_and_residueField_bijective (R := R₀) Q'
  let S'' := R₀[x]
  let Q'' := Q'.under S''
  let f := Localization.localRingHom Q'' Q' S''.val rfl
  letI : Algebra (Localization.AtPrime Q'') (Localization.AtPrime Q') := f.toAlgebra
  haveI : IsScalarTower R₀ (Localization.AtPrime Q'') (Localization.AtPrime Q') := by
    refine IsScalarTower.of_algebraMap_eq fun r => ?_
    change algebraMap R₀ (Localization.AtPrime Q') r = f (algebraMap R₀ (Localization.AtPrime Q'') r)
    rw [IsScalarTower.algebraMap_apply R₀ S'' (Localization.AtPrime Q''),
      IsScalarTower.algebraMap_apply R₀ S (Localization.AtPrime Q')]
    exact (Localization.localRingHom_to_map Q'' Q' S''.val rfl (algebraMap R₀ S'' r)).symm
  have : Module.Finite S'' S := .of_restrictScalars_finite R₀ _ _
  have : IsUnramifiedAt S'' Q' := .of_restrictScalars R₀ _
  have hφ : Function.Bijective (Localization.localRingHom Q'' Q' S''.val rfl) :=
    ⟨Localization.localRingHom_injective_of_primesOver_eq_singleton hQ',
      Localization.localRingHom_surjective_of_primesOver_eq_singleton hQ' hQ'Q.2⟩
  have : Module.Finite R₀ S'' := finite_adjoin_simple_of_isIntegral (IsIntegral.isIntegral _)
  have : IsUnramifiedAt R₀ Q'' := .of_equiv <| .symm <| .ofBijective (IsScalarTower.toAlgHom _ _ _) hφ
  obtain ⟨q, hqm, hq0, hqd⟩ := exists_monic_simple_root_of_adjoin_eq_top (R := R₀) (S := S'') ⟨x, self_mem_adjoin_singleton _ _⟩
    (Subalgebra.map_injective (f := S''.val) Subtype.val_injective (by simp [Subalgebra.range_val, S''])) Q''
  refine ⟨x, q, hqm, ?_, ?_, hφ⟩
  · have := congrArg S''.val hq0
    rwa [← Polynomial.aeval_algHom_apply, map_zero] at this
  · intro h; apply hqd
    show S''.val _ ∈ Q'
    rw [← Polynomial.aeval_algHom_apply]; exact h

theorem exists_eq_mul_pow_of_awayMap_surjective {R₀ B : Type*} [CommRing R₀] [CommRing B] [IsDomain B] [Algebra R₀ B] (S' : Subalgebra R₀ B)
    (r : S') (hr0 : (r : B) ≠ 0) (hr : Function.Surjective (Localization.awayMap S'.val.toRingHom r)) (b : B) :
    ∃ s' : S', ∃ m : ℕ, (s' : B) = b * (r : B) ^ m := by
  obtain ⟨y, hy⟩ := hr (algebraMap B _ b)
  obtain ⟨⟨s', ⟨_, m, rfl⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers r) y
  refine ⟨s', m, ?_⟩
  simp only [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_mk'] at hy
  rw [IsLocalization.mk'_eq_iff_eq_mul, ← map_mul] at hy
  have := IsLocalization.injective (M := Submonoid.powers (S'.val.toRingHom r))
    (Localization.Away (S'.val.toRingHom r)) (powers_le_nonZeroDivisors_of_noZeroDivisors hr0) hy
  simpa using this

theorem exists_eq_mul_not_mem_of_localRingHom_surjective {R₀ S : Type*} [CommRing R₀] [CommRing S] [IsDomain S] [Algebra R₀ S] (S'' : Subalgebra R₀ S)
    (Q' : Ideal S) [Q'.IsPrime] (h : Function.Surjective (Localization.localRingHom (Q'.under S'') Q' S''.val rfl))
    (s : S) : ∃ c₁ c₂ : S'', c₂ ∉ Q'.under S'' ∧ (c₁ : S) = s * c₂ := by
  obtain ⟨y, hy⟩ := h (algebraMap S _ s)
  obtain ⟨⟨c₁, ⟨c₂, hc₂⟩⟩, rfl⟩ := IsLocalization.mk'_surjective (Q'.under S'').primeCompl y
  refine ⟨c₁, c₂, hc₂, ?_⟩
  dsimp only at hy
  erw [Localization.localRingHom_mk'] at hy
  rw [IsLocalization.mk'_eq_iff_eq_mul, ← map_mul] at hy
  exact IsLocalization.injective (Localization.AtPrime Q') (Ideal.primeCompl_le_nonZeroDivisors Q') hy

theorem etaleDomainLocallyMonogenic : Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords.EtaleDomainLocallyMonogenic.{u} := by
  intro R₀ B _ _ _ _ _ Q _
  obtain ⟨S', hfin, r, hrQ, hr, hun⟩ := exists_finite_subalgebra_awayMap_bijective R₀ B Q
  have hr0 : (r : B) ≠ 0 := fun h => hrQ (h ▸ Q.zero_mem)
  have := hfin
  have := hun
  obtain ⟨x, q, hqm, hq0, hqd, hφ⟩ := exists_standardEtale_localization_bijective_of_isUnramifiedAt R₀ S' (Q.under S')
  have hval : ∀ P : R₀[X], aeval (x : B) P = ((aeval x P : S') : B) :=
    fun P => Polynomial.aeval_algHom_apply S'.val x P
  refine ⟨(x : B), q, hqm, ?_, ?_, ?_⟩
  · rw [hval, hq0]; rfl
  · rw [hval]; exact hqd
  · intro b
    obtain ⟨s', m, hs'⟩ := exists_eq_mul_pow_of_awayMap_surjective S' r hr0 hr.2 b
    obtain ⟨c₁, c₂, hc₂, hc⟩ := exists_eq_mul_not_mem_of_localRingHom_surjective (R₀[x]) (Q.under S') hφ.2 s'
    obtain ⟨c₁', c₂', hc₂', hc'⟩ := exists_eq_mul_not_mem_of_localRingHom_surjective (R₀[x]) (Q.under S') hφ.2 (r ^ m)
    have hpoly : ∀ c : (R₀[x] : Subalgebra R₀ S'), ∃ P : R₀[X], aeval x P = (c : S') := fun c => by
      have : (c : S') ∈ (aeval (R := R₀) x).range := by
        rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact c.2
      obtain ⟨P, hP⟩ := this; exact ⟨P, hP⟩
    obtain ⟨P₁, e₁⟩ := hpoly c₁
    obtain ⟨P₂, e₂⟩ := hpoly c₂
    obtain ⟨P₁', e₁'⟩ := hpoly c₁'
    obtain ⟨P₂', e₂'⟩ := hpoly c₂'
    have h1 : ((c₁ : S') : B) = (s' : B) * ((c₂ : S') : B) := by rw [hc]; rfl
    have h2 : ((c₁' : S') : B) = (r : B) ^ m * ((c₂' : S') : B) := by rw [hc']; rfl
    refine ⟨P₁ * P₂', P₁' * P₂, ?_, ?_⟩
    · rw [map_mul, hval, hval, e₁', e₂, h2]
      intro h
      rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
      · rcases Ideal.IsPrime.mem_or_mem ‹_› h with h | h
        · exact hrQ (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h)
        · exact hc₂' h
      · exact hc₂ h
    · rw [map_mul, map_mul, hval, hval, hval, hval, e₁, e₂, e₁', e₂', h1, h2, hs']; ring

end Desingularization.SemistableReduction.TerminalPresentations.CoordinateShiftsOnBalls.SeparableAlgebraicityOfWords.EtaleLocalMonogenic
