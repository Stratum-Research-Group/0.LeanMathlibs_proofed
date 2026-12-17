import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.CotangentClass
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation

open IsLocalRing

section
variable {A Rl σ : Type*} [CommRing A] [CommRing Rl] [Algebra A Rl]
    [SetLike σ A] [AddSubmonoidClass σ A] {j : ℕ} (𝒜 : (Fin j → ℤ) → σ) [GradedRing 𝒜]

theorem exists_homogeneous_span_map_eq_of_map_eq_span_singleton [IsLocalRing Rl] {P : Ideal A} (hP : P.IsHomogeneous 𝒜) (y : Rl)
    (hy : P.map (algebraMap A Rl) = Ideal.span {y}) :
    ∃ (d : Fin j → ℤ) (h : A), h ∈ 𝒜 d ∧ h ∈ P ∧ Ideal.span {algebraMap A Rl h} = Ideal.span {y} := by
  set Hs : Set A := {a | a ∈ P ∧ SetLike.IsHomogeneousElem 𝒜 a} with hHs
  have hPs : P = Ideal.span Hs := by
    apply le_antisymm
    · obtain ⟨S, hS⟩ := (Ideal.IsHomogeneous.iff_exists 𝒜 P).1 hP
      have hsub : ((↑) '' S : Set A) ⊆ Hs := by
        rintro _ ⟨s, hs, rfl⟩
        exact ⟨hS ▸ Ideal.subset_span ⟨s, hs, rfl⟩, s.2⟩
      calc P = Ideal.span ((↑) '' S) := hS
        _ ≤ Ideal.span Hs := Ideal.span_mono hsub
    · exact Ideal.span_le.2 fun a ha => ha.1
  have hspan : Ideal.span (algebraMap A Rl '' Hs) = Ideal.span {y} := by
    rw [← Ideal.map_span, ← hPs, hy]
  obtain ⟨g, ⟨a, ha, rfl⟩, hg⟩ := exists_mem_span_singleton_eq_of_span_eq (algebraMap A Rl '' Hs) y hspan
    ⟨algebraMap A Rl 0, 0, ⟨P.zero_mem, ⟨0, zero_mem _⟩⟩, rfl⟩
  obtain ⟨d, hd⟩ := ha.2
  exact ⟨d, a, hd, ha.1, hg⟩

variable [IsDomain A] (q : Ideal A) [q.IsPrime] [IsLocalization.AtPrime Rl q] [IsLocalRing Rl]
  [IsNoetherianRing Rl]

theorem exists_homogeneous_associated_of_map_eq_span_prod_pow {m : ℕ} (x : Fin m → Rl) (α : Fin m → ℕ) (hreg : IsRegularLocalRing Rl)
    (hx : ∀ i, x i ∈ maximalIdeal Rl)
    (hli : LinearIndependent (ResidueField Rl) (fun i => (maximalIdeal Rl).toCotangent ⟨x i, hx i⟩))
    (I : Ideal A) (hIx : I.map (algebraMap A Rl) = Ideal.span {∏ i, x i ^ α i})
    (hmin : ∀ P ∈ I.minimalPrimes, P.IsHomogeneous 𝒜) (i : Fin m) (hi : α i ≠ 0) :
    ∃ (d : Fin j → ℤ) (h : A), h ∈ 𝒜 d ∧ h ∈ q ∧ Associated (algebraMap A Rl h) (x i) := by
  classical
  have : IsDomain Rl := IsLocalization.isDomain_of_le_nonZeroDivisors Rl (M := q.primeCompl)
    q.primeCompl_le_nonZeroDivisors
  set Q : Ideal Rl := Ideal.span {x i} with hQdef
  have hQ : Q.IsPrime := isPrime_span_singleton_of_toCotangent_ne_zero (x i) (hx i) (hli.ne_zero i)
  set P := Q.comap (algebraMap A Rl) with hPdef
  have hPp : P.IsPrime := Ideal.comap_isPrime _ _
  have hPm : P.map (algebraMap A Rl) = Q := IsLocalization.map_under q.primeCompl Rl Q
  have hxQ : (∏ l, x l ^ α l) ∈ Q := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    apply Ideal.mul_mem_right
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
    rw [hk, pow_succ]; exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  have hIP : I ≤ P := by
    rw [← Ideal.map_le_iff_le_comap, hIx, Ideal.span_le, Set.singleton_subset_iff]; exact hxQ
  have hPq : P ≤ q := by
    have h1 : Q ≤ maximalIdeal Rl := IsLocalRing.le_maximalIdeal hQ.ne_top
    have h2 := Ideal.comap_mono (f := algebraMap A Rl) h1
    rwa [show (maximalIdeal Rl).comap (algebraMap A Rl) = q from
      IsLocalization.AtPrime.under_maximalIdeal Rl q] at h2
  have hPmin : P ∈ I.minimalPrimes := by
    refine ⟨⟨hPp, hIP⟩, fun P' hP' hle => ?_⟩
    obtain ⟨hP'p, hIP'⟩ := hP'
    have hP'q : P' ≤ q := hle.trans hPq
    have hdisj : Disjoint (q.primeCompl : Set A) P' := by
      rw [Set.disjoint_left]; intro a ha ha'; exact ha (hP'q ha')
    have hMp : (P'.map (algebraMap A Rl)).IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint q.primeCompl Rl P' hP'p hdisj
    have hMc : (P'.map (algebraMap A Rl)).comap (algebraMap A Rl) = P' :=
      IsLocalization.under_map_of_isPrime_disjoint q.primeCompl Rl (I := P') hP'p hdisj
    have hprod : (∏ l, x l ^ α l) ∈ P'.map (algebraMap A Rl) := by
      have h1 : I.map (algebraMap A Rl) ≤ P'.map _ := Ideal.map_mono hIP'
      exact h1 (hIx ▸ Ideal.mem_span_singleton_self _)
    obtain ⟨l, -, hl⟩ := (Ideal.IsPrime.prod_mem_iff (hp := hMp)).1 hprod
    have hαl : α l ≠ 0 := by
      intro h0; rw [h0, pow_zero] at hl; exact hMp.ne_top ((Ideal.eq_top_iff_one _).2 hl)
    have hxl := hMp.mem_of_pow_mem _ hl
    have hMQ : P'.map (algebraMap A Rl) ≤ Q := (Ideal.map_mono hle).trans hPm.le
    have hli' : l = i := by
      by_contra hne; exact not_mem_span_singleton_of_linearIndependent_cotangent x hx hli hne (hMQ hxl)
    rw [hli'] at hxl
    have hQM : Q ≤ P'.map (algebraMap A Rl) := by
      rw [hQdef, Ideal.span_le, Set.singleton_subset_iff]; exact hxl
    calc P = Q.comap (algebraMap A Rl) := rfl
      _ ≤ (P'.map (algebraMap A Rl)).comap (algebraMap A Rl) := Ideal.comap_mono hQM
      _ = P' := hMc
  obtain ⟨d, h, hd, hP, hspan⟩ := exists_homogeneous_span_map_eq_of_map_eq_span_singleton 𝒜 (hmin P hPmin) (x i) hPm
  exact ⟨d, h, hd, hPq hP, Ideal.span_singleton_eq_span_singleton.1 hspan⟩

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.GradedEtalePresentation
