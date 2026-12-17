import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.MaximalIdealGenerators
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLaurentLocalization

open IsLocalRing Polynomial

theorem isRegularLocalRing_of_localization_over_maximalIdeal {A : Type*} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    (P : Ideal A[X]) [P.IsPrime] (hP : P.comap C = maximalIdeal A)
    [hreg : IsRegularLocalRing (Localization.AtPrime P)] : IsRegularLocalRing A := by
  classical
  set B := Localization.AtPrime P
  set mX : Ideal A[X] := (maximalIdeal A).map C with hmX
  have hmXP : mX ≤ P := by rw [hmX, Ideal.map_le_iff_le_comap, hP]
  have hmXprime : mX.IsPrime := Ideal.isPrime_map_C_of_isPrime
  have hdisj : Disjoint (P.primeCompl : Set A[X]) mX := by
    rw [Set.disjoint_left]; intro x hx hxm; exact hx (hmXP hxm)
  set M : Ideal B := mX.map (algebraMap A[X] B) with hM
  have hMprime : M.IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint P.primeCompl B mX hmXprime hdisj
  have hMm : M = (maximalIdeal A).map (algebraMap A B) := by
    rw [hM, hmX, Ideal.map_map, IsScalarTower.algebraMap_eq A A[X] B, Polynomial.algebraMap_eq]
  have hMcomap : M.comap (algebraMap A[X] B) = mX := by
    have := IsLocalization.under_map_of_isPrime_disjoint P.primeCompl B hmXprime hdisj
    rwa [Ideal.under_def] at this
  have hn : maximalIdeal B = P.map (algebraMap A[X] B) :=
    (Localization.AtPrime.map_eq_maximalIdeal).symm
  obtain ⟨f, hf, hli, hspan⟩ := exists_span_eq_maximalIdeal_linearIndependent A
  have hfB : ∀ i, algebraMap A B (f i) ∈ M := fun i => hMm ▸ Ideal.mem_map_of_mem _ (hf i)
  have hMn : M ≤ maximalIdeal B := by rw [hn]; exact Ideal.map_mono hmXP
  have hMn' : (maximalIdeal A).map (algebraMap A B) ≤ maximalIdeal B := hMm ▸ hMn
  have hedim : (Module.finrank (ResidueField B) (CotangentSpace B) : WithBot ℕ∞) = P.height := by
    rw [← IsLocalization.AtPrime.ringKrullDim_eq_height P B]
    exact (IsRegularLocalRing.iff_finrank_cotangentSpace B).mp hreg
  have hmA : ((maximalIdeal A).height : WithBot ℕ∞) = ringKrullDim A :=
    maximalIdeal_height_eq_ringKrullDim
  have hxM : ∀ c : Fin (Module.finrank (ResidueField A) (CotangentSpace A)) → B,
      ∑ i, c i * algebraMap A B (f i) ∈ M := fun c =>
    Ideal.sum_mem _ (fun i _ => Ideal.mul_mem_left _ _ (hfB i))
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace]
  by_cases hPe : P = mX
  · have hnM : maximalIdeal B = M ⊔ Ideal.span {0} := by
      rw [Ideal.span_singleton_eq_bot.mpr rfl, sup_bot_eq, hn, hM]
      exact congrArg (Ideal.map (algebraMap A[X] B)) hPe
    have hind := linearIndependent_toCotangent_of_coeff_mem (fun i => algebraMap A B (f i)) (fun i => hMn (hfB i)) (fun c hc => by
      have h2 := mem_mul_sup_span_of_mem_sq M 0 (hxM c) (hnM ▸ hc)
      rw [← hnM, hMm] at h2
      exact mem_of_sum_mul_mem_map_mul_of_flat (maximalIdeal B) hMn' f hf hli hspan c h2)
    have hcard := hind.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    have hPh : P.height = (maximalIdeal A).height := by
      rw [hPe, hmX]; exact height_map_C (maximalIdeal A)
    rw [← hmA, ← hPh, ← hedim]
    exact_mod_cast hcard
  · have hmax : (P.comap C).IsMaximal := by rw [hP]; exact maximalIdeal.isMaximal A
    obtain ⟨y, -, hy⟩ := Polynomial.exists_monic_span_sup_map_eq A P hmax (by rw [hP]; exact hPe)
    rw [hP] at hy
    set y' := algebraMap A[X] B y with hy'
    have hnM : maximalIdeal B = M ⊔ Ideal.span {y'} := by
      rw [hn, congrArg (Ideal.map (algebraMap A[X] B)) hy, Ideal.map_sup, Ideal.map_span,
        Set.image_singleton]
    have hy'M : y' ∉ M := by
      intro h
      have hyX : y ∈ mX := by rw [← hMcomap]; exact h
      apply hPe
      rw [hy]
      exact sup_eq_left.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hyX)
    let v : Option (Fin (Module.finrank (ResidueField A) (CotangentSpace A))) → B :=
      fun o => o.elim y' (fun i => algebraMap A B (f i))
    have hv : ∀ o, v o ∈ maximalIdeal B := by
      intro o
      cases o with
      | none => rw [hnM]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
      | some i => exact hMn (hfB i)
    have hind := linearIndependent_toCotangent_of_coeff_mem v hv (fun c hc => by
      rw [Fintype.sum_option] at hc
      have hc' : (∑ i, c (some i) * algebraMap A B (f i)) + c none * y' ∈
          (M ⊔ Ideal.span {y'}) ^ 2 := by
        rw [← hnM, add_comm]; exact hc
      have h0 : c none ∈ maximalIdeal B := by rw [hnM]; exact mem_sup_span_of_add_mul_mem_sq M y' hy'M (hxM _) hc'
      have hyy : c none * y' ∈ (M ⊔ Ideal.span {y'}) ^ 2 := by
        rw [← hnM, sq]; exact Ideal.mul_mem_mul h0 (hv none)
      have hx2 : (∑ i, c (some i) * algebraMap A B (f i)) ∈ (M ⊔ Ideal.span {y'}) ^ 2 := by
        have := Ideal.sub_mem _ hc' hyy; simpa using this
      have h2 := mem_mul_sup_span_of_mem_sq M y' (hxM _) hx2
      rw [← hnM, hMm] at h2
      have h3 := mem_of_sum_mul_mem_map_mul_of_flat (maximalIdeal B) hMn' f hf hli hspan (fun i => c (some i)) h2
      intro o
      cases o with
      | none => exact h0
      | some i => exact h3 i)
    have hcard := hind.fintype_card_le_finrank
    rw [Fintype.card_option, Fintype.card_fin] at hcard
    have h1 : ((Module.finrank (ResidueField A) (CotangentSpace A) + 1 : ℕ) : WithBot ℕ∞) ≤
        (P.height : WithBot ℕ∞) := by
      rw [← hedim]; exact_mod_cast hcard
    have h2 : (P.height : WithBot ℕ∞) ≤ ringKrullDim A + 1 := by
      rw [← hmA]; exact_mod_cast height_le_height_maximalIdeal_add_one P hP
    refine Desingularization.LogResolution.ExistenceOfResolution.SmoothIsRegular.natCast_le_of_add_le_add_right _ 1 _ ?_
    rw [add_comm 1]; exact_mod_cast h1.trans h2

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.RegularLaurentLocalization
