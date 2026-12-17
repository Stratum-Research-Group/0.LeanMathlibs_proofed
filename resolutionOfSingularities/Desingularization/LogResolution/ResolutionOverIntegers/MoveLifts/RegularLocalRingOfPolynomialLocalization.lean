import Desingularization.LogResolution.ResolutionOverIntegers.MoveLifts.SpanFinrankFaithfullyFlat
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.FaithfullyFlatPolynomialLocalization
open IsLocalRing Polynomial

theorem isRegularLocalRing_of_localization_polynomial (R : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (p : Ideal R[X]) [p.IsPrime] (hp : p.comap C = maximalIdeal R)
    (hreg : IsRegularLocalRing (Localization.AtPrime p)) : IsRegularLocalRing R := by
  classical
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  set m := maximalIdeal R with hm
  set R' := Localization.AtPrime p
  have hff : Module.FaithfullyFlat R R' := faithfullyFlat_localization_of_comap_eq_maximalIdeal R p (by rw [Polynomial.algebraMap_eq]; exact hp)
  have reg' := (isRegularLocalRing_iff R').mp hreg
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height p R'] at reg'
  rw [← maximalIdeal_height_eq_ringKrullDim]
  have hmfin : m.height ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top m.spanFinrank)
    (Ideal.height_le_spanFinrank m (Ideal.IsPrime.ne_top inferInstance))
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hmfin
  rw [← hn]
  have hmC : (m.map C).IsPrime := Ideal.isPrime_map_C_of_isPrime
  have hmCp : m.map C ≤ p := by rw [Ideal.map_le_iff_le_comap, hp]
  have hmaps : m.map (algebraMap R R') = (m.map C).map (algebraMap R[X] R') := by
    rw [IsScalarTower.algebraMap_eq R R[X] R', ← Ideal.map_map, Polynomial.algebraMap_eq]
  have hm' : maximalIdeal R' = p.map (algebraMap R[X] R') :=
    Localization.AtPrime.map_eq_maximalIdeal.symm
  by_cases eq : p = m.map C
  · have h1 := spanFinrank_le_spanFinrank_map (A := R') m (Ideal.fg_of_isNoetherianRing m)
    rw [hmaps, ← eq, ← hm'] at h1
    have h2 : (m.spanFinrank : WithBot ℕ∞) ≤ ((maximalIdeal R').spanFinrank : WithBot ℕ∞) := by
      exact_mod_cast h1
    rw [reg', eq, Polynomial.height_map_C, ← hn] at h2
    exact h2
  · obtain ⟨f, hf, hpf⟩ := Polynomial.exists_monic_span_sup_map_eq R p
      (by rw [hp]; exact maximalIdeal.isMaximal R) (by rwa [hp])
    rw [hp] at hpf
    obtain ⟨s, hs⟩ := Ideal.fg_of_isNoetherianRing m
    set F := algebraMap R[X] R' f with hFdef
    have hT : maximalIdeal R' = Ideal.span (algebraMap R R' '' (s : Set R) ∪ {F}) := by
      rw [hm', congrArg (Ideal.map (algebraMap R[X] R')) hpf, Ideal.map_sup, ← hmaps, ← hs,
        Ideal.map_span, Ideal.map_span, Set.image_singleton, ← Ideal.span_union]
    have hTfin : (algebraMap R R' '' (s : Set R) ∪ {F}).Finite :=
      (s.finite_toSet.image _).union (Set.finite_singleton _)
    obtain ⟨U, hUT, hUspan, hUcard⟩ := exists_subset_span_eq_ncard_le_spanFinrank _ hTfin
    rw [← hT] at hUspan hUcard
    have hUfin : U.Finite := hTfin.subset hUT
    have hFU : F ∈ U := by
      by_contra hF
      have hsub : U ⊆ algebraMap R R' '' (s : Set R) := fun x hx =>
        (hUT hx).resolve_right (fun h => hF (Set.mem_singleton_iff.mp h ▸ hx))
      have h1 : maximalIdeal R' ≤ (m.map C).map (algebraMap R[X] R') := by
        rw [← hUspan, ← hmaps, ← hs, Ideal.map_span]; exact Ideal.span_mono hsub
      have hdisj : Disjoint (p.primeCompl : Set R[X]) ((m.map C : Ideal R[X]) : Set R[X]) :=
        Set.disjoint_left.mpr fun x hx hxI => hx (hmCp hxI)
      have h2 := Ideal.comap_mono (f := algebraMap R[X] R') h1
      have h3 : (maximalIdeal R').comap (algebraMap R[X] R') = p := by
        ext x; rw [Ideal.mem_comap]; exact IsLocalization.AtPrime.to_map_mem_maximal_iff R' p x
      rw [h3] at h2
      have h4 := IsLocalization.under_map_of_isPrime_disjoint p.primeCompl R' hmC hdisj
      exact eq (le_antisymm (h2.trans h4.le) hmCp)
    have hU'sub : U \ {F} ⊆ algebraMap R R' '' (s : Set R) := fun x hx =>
      (hUT hx.1).resolve_right hx.2
    obtain ⟨G, hGs, hGU, hGc⟩ := exists_subset_image_eq_ncard_eq (algebraMap R R') (s : Set R) _ hU'sub
    have hc : (U \ {F}).ncard = U.ncard - 1 := Set.ncard_diff_singleton_of_mem hFU
    have : Module.Free R (AdjoinRoot f) :=
      Module.Free.of_basis (AdjoinRoot.powerBasis' hf).basis
    have hfp : f ∈ p := by
      rw [hpf]; exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self f)
    have hker : RingHom.ker (AdjoinRoot.mk f) ≤ p := by
      intro x hx
      rw [RingHom.mem_ker, AdjoinRoot.mk_eq_zero] at hx
      obtain ⟨c, rfl⟩ := hx
      exact Ideal.mul_mem_right _ _ hfp
    set pb := p.map (AdjoinRoot.mk f) with hpbdef
    have : pb.IsPrime := Ideal.map_isPrime_of_surjective AdjoinRoot.mk_surjective hker
    have hpb : pb.comap (AdjoinRoot.mk f) = p := by
      rw [hpbdef, Ideal.comap_map_of_surjective' _ AdjoinRoot.mk_surjective]
      exact sup_eq_left.mpr hker
    have hpbR : pb.comap (algebraMap R (AdjoinRoot f)) = m := by
      rw [AdjoinRoot.algebraMap_eq]
      show pb.comap ((AdjoinRoot.mk f).comp C) = m
      rw [← Ideal.comap_comap, hpb, hp]
    have hff2 : Module.FaithfullyFlat R (Localization.AtPrime pb) := faithfullyFlat_localization_of_comap_eq_maximalIdeal R pb hpbR
    let φ : R' →+* Localization.AtPrime pb :=
      Localization.localRingHom p pb (AdjoinRoot.mk f) hpb.symm
    have hφ : ∀ y : R[X], φ (algebraMap R[X] R' y) =
        algebraMap (AdjoinRoot f) (Localization.AtPrime pb) (AdjoinRoot.mk f y) :=
      fun y => Localization.localRingHom_to_map _ _ _ _ y
    have hφR : ∀ x : R, φ (algebraMap R R' x) = algebraMap R (Localization.AtPrime pb) x := by
      intro x
      rw [IsScalarTower.algebraMap_apply R R[X] R', hφ,
        IsScalarTower.algebraMap_apply R (AdjoinRoot f) (Localization.AtPrime pb),
        AdjoinRoot.algebraMap_eq]
      rfl
    have hφF : φ F = 0 := by rw [hFdef, hφ, AdjoinRoot.mk_self, map_zero]
    have hmG : m = Ideal.span G := by
      refine eq_span_of_map_le_span_of_faithfullyFlat (A := Localization.AtPrime pb) m G
        (fun x hx => hs ▸ Ideal.subset_span (hGs hx)) ?_
      rw [Ideal.map_le_iff_le_comap]
      intro x hx
      rw [Ideal.mem_comap, ← hφR]
      have hx' : algebraMap R R' x ∈ Ideal.span U := by
        rw [hUspan, hm', IsScalarTower.algebraMap_apply R R[X] R']
        refine Ideal.mem_map_of_mem _ ?_
        show x ∈ p.comap (algebraMap R R[X])
        rw [Polynomial.algebraMap_eq, hp]; exact hx
      have hsub : U ⊆ algebraMap R R' '' G ∪ {F} := by
        intro y hy
        by_cases hyF : y = F
        · exact Or.inr hyF
        · exact Or.inl (by rw [hGU]; exact ⟨hy, hyF⟩)
      have hx2 := Ideal.mem_map_of_mem φ (Ideal.span_mono hsub hx')
      rw [Ideal.map_span] at hx2
      refine (Ideal.span_le.mpr ?_) hx2
      rintro _ ⟨y, hy | hy, rfl⟩
      · obtain ⟨g, hg, rfl⟩ := hy
        rw [hφR]; exact Ideal.subset_span ⟨g, hg, rfl⟩
      · rw [Set.mem_singleton_iff.mp hy, hφF]; exact Ideal.zero_mem _
    have hμ : m.spanFinrank ≤ U.ncard - 1 := by
      rw [hmG]
      refine (Submodule.spanFinrank_span_le_ncard_of_finite
        ((s.finite_toSet).subset hGs)).trans ?_
      rw [hGc, hc]
    have hU1 : 1 ≤ U.ncard := (Set.ncard_pos hUfin).mpr ⟨F, hFU⟩
    obtain ⟨M, hM, hpM⟩ := Ideal.exists_le_maximal p (Ideal.IsPrime.ne_top inferInstance)
    have hMo : M.comap C = m := by
      apply le_antisymm
      · exact le_maximalIdeal (Ideal.IsPrime.ne_top (Ideal.comap_isPrime C M))
      · rw [← hp]; exact Ideal.comap_mono hpM
    have : M.LiesOver m := ⟨by rw [Ideal.under_def, Polynomial.algebraMap_eq, hMo]⟩
    have hht : M.height = m.height + 1 := Polynomial.height_eq_height_add_one m M
    have hpM' : p.height ≤ n + 1 := (Ideal.height_mono hpM).trans (by rw [hht, ← hn])
    have hc1 : (((maximalIdeal R').spanFinrank : ℕ∞) : WithBot ℕ∞) =
        (p.height : WithBot ℕ∞) := by
      exact_mod_cast reg'
    have hc2 : ((maximalIdeal R').spanFinrank : ℕ∞) ≤ n + 1 := WithBot.coe_inj.mp hc1 ▸ hpM'
    have hc3 : (maximalIdeal R').spanFinrank ≤ n + 1 := by exact_mod_cast hc2
    have : m.spanFinrank ≤ n := by omega
    exact_mod_cast this

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.FaithfullyFlatPolynomialLocalization
