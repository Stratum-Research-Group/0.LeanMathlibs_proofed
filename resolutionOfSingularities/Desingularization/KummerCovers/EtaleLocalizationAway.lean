import Desingularization.KummerCovers.ChartEtale

open Polynomial

universe u

namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

section

variable {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B'] (g : B) [IsLocalization.Away g B']
  {f : B[X]} (hf : f.Monic)

noncomputable abbrev adjoinRootMap (f : B[X]) : AdjoinRoot f →+* AdjoinRoot (f.map (algebraMap B B')) :=
  AdjoinRoot.map (algebraMap B B') f (f.map (algebraMap B B')) dvd_rfl

include hf in

theorem adjoinRoot_isLocalizationAway :
    letI := (adjoinRootMap (B' := B') f).toAlgebra
    IsLocalization.Away (AdjoinRoot.of f g) (AdjoinRoot (f.map (algebraMap B B'))) := by
  letI := (adjoinRootMap (B' := B') f).toAlgebra
  have hmk' : (adjoinRootMap (B' := B') f).comp (AdjoinRoot.mk f) =
      (AdjoinRoot.mk (f.map (algebraMap B B'))).comp (Polynomial.mapRingHom (algebraMap B B')) := by
    refine Polynomial.ringHom_ext (fun b => ?_) ?_
    · simp only [RingHom.comp_apply, AdjoinRoot.mk_C, AdjoinRoot.map_of, coe_mapRingHom, map_C]
    · simp only [RingHom.comp_apply, AdjoinRoot.mk_X, AdjoinRoot.map_root, coe_mapRingHom, map_X]
  have hmk : ∀ p : B[X], adjoinRootMap (B' := B') f (AdjoinRoot.mk f p) =
      AdjoinRoot.mk _ (p.map (algebraMap B B')) := fun p => congrArg (· p) hmk'
  have hg : IsUnit (algebraMap B B' g) := IsLocalization.Away.algebraMap_isUnit g
  refine IsLocalization.Away.mk _ ?_ ?_ ?_
  · show IsUnit (adjoinRootMap (B' := B') f (AdjoinRoot.of f g))
    rw [AdjoinRoot.map_of]; exact hg.map _
  · intro s
    obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective s
    obtain ⟨b, hb, hq⟩ := IsLocalization.integerNormalization_spec (Submonoid.powers g) q
    obtain ⟨n, rfl⟩ := hb
    refine ⟨n, AdjoinRoot.mk f (IsLocalization.integerNormalization (Submonoid.powers g) q), ?_⟩
    show _ = adjoinRootMap (B' := B') f _
    rw [hmk, hq]
    show _ * (adjoinRootMap (B' := B') f (AdjoinRoot.of f g)) ^ n = _
    rw [AdjoinRoot.map_of]
    simp only [Algebra.smul_def, Polynomial.algebraMap_apply, map_mul, AdjoinRoot.mk_C, map_pow]
    ring
  · intro a b hab
    rcases subsingleton_or_nontrivial B with hB | hB
    · have : Subsingleton (AdjoinRoot f) := (AdjoinRoot.mk_surjective (g := f)).subsingleton
      exact ⟨0, Subsingleton.elim _ _⟩
    set p := AdjoinRoot.modByMonicHom hf (a - b) with hpdef
    have hp : AdjoinRoot.mk f p = a - b := AdjoinRoot.mk_leftInverse hf (a - b)
    have hdeg : p.degree < f.degree := by
      rw [hpdef]
      obtain ⟨q, hq⟩ := AdjoinRoot.mk_surjective (a - b)
      rw [← hq, AdjoinRoot.modByMonicHom_mk]
      exact Polynomial.degree_modByMonic_lt _ hf
    have hfm : (f.map (algebraMap B B')).Monic := hf.map _
    have h0 : adjoinRootMap (B' := B') f (AdjoinRoot.mk f p) = 0 := by
      rw [hp, map_sub]; exact sub_eq_zero.2 hab
    rw [hmk, AdjoinRoot.mk_eq_zero, ← Polynomial.modByMonic_eq_zero_iff_dvd hfm, ← map_modByMonic _ hf,
      (Polynomial.modByMonic_eq_self_iff hf).2 hdeg] at h0
    have hc : ∀ i, ∃ n : ℕ, g ^ n * p.coeff i = 0 := fun i => by
      have : algebraMap B B' (p.coeff i) = 0 := by rw [← Polynomial.coeff_map, h0, coeff_zero]
      obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) B' _).1 this
      exact ⟨n, hn⟩
    choose n hn using hc
    refine ⟨∑ i ∈ Finset.range (p.natDegree + 1), n i, ?_⟩
    have hCp : C (g ^ (∑ i ∈ Finset.range (p.natDegree + 1), n i)) * p = 0 := by
      ext i
      rw [coeff_C_mul, coeff_zero]
      by_cases hi : i ∈ Finset.range (p.natDegree + 1)
      · have : n i ≤ ∑ i ∈ Finset.range (p.natDegree + 1), n i :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        rw [← Nat.sub_add_cancel this, pow_add, mul_assoc, hn, mul_zero]
      · rw [coeff_eq_zero_of_natDegree_lt (by simp at hi; omega), mul_zero]
    rw [← sub_eq_zero, ← mul_sub, ← hp, ← map_pow (AdjoinRoot.of f), ← AdjoinRoot.mk_C, ← map_mul, hCp,
      map_zero]

end

section

variable {P A A' : Type u} [CommRing P] [CommRing A] [CommRing A'] [Algebra P A]

theorem etale_of_etaleAt_away [IsNoetherianRing P] [Algebra.FiniteType P A] [Algebra A A'] [Algebra P A']
    [IsScalarTower P A A'] (s : A) [IsLocalization.Away s A']
    (h : ∀ (Q : Ideal A) [Q.IsPrime], s ∉ Q → Algebra.IsEtaleAt P Q) : Algebra.Etale P A' := by
  have : Algebra.FinitePresentation A A' := IsLocalization.Away.finitePresentation s
  have : Algebra.FiniteType P A' := Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have : Algebra.FinitePresentation P A' := Algebra.FinitePresentation.of_finiteType.1 inferInstance
  refine ⟨?_, inferInstance⟩
  rw [← Algebra.etaleLocus_eq_univ_iff, Set.eq_univ_iff_forall]
  intro Q'
  set Q := Q'.asIdeal.comap (algebraMap A A')
  have hsQ : s ∉ Q := fun hs => Q'.2.ne_top (Ideal.eq_top_of_isUnit_mem _ hs
    (IsLocalization.Away.algebraMap_isUnit s))
  have hQ := h Q hsQ
  have : IsLocalization.AtPrime (Localization.AtPrime Q'.asIdeal) Q :=
    IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (Submonoid.powers s) _ Q'.asIdeal
  have : IsScalarTower P A (Localization.AtPrime Q'.asIdeal) := IsScalarTower.of_algebraMap_eq fun p => by
    rw [IsScalarTower.algebraMap_apply P A' (Localization.AtPrime Q'.asIdeal),
      IsScalarTower.algebraMap_apply P A A', ← IsScalarTower.algebraMap_apply A A']
  let e := (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q)
    (Localization.AtPrime Q'.asIdeal)).restrictScalars P
  exact Algebra.FormallyEtale.of_equiv e

variable (P) in

theorem exists_etale_basicOpen [Algebra.FinitePresentation P A] {B : Type u} [CommRing B] [Algebra B A]
    [Algebra.IsIntegral B A] (𝔭 : Ideal B)
    [𝔭.IsPrime] (h : ∀ (Q : Ideal A) [Q.IsPrime], Q.comap (algebraMap B A) = 𝔭 → Algebra.IsEtaleAt P Q) :
    ∃ g ∉ 𝔭, ∀ (Q : Ideal A) [Q.IsPrime], algebraMap B A g ∉ Q → Algebra.IsEtaleAt P Q := by
  set Z : Set (PrimeSpectrum A) := (Algebra.etaleLocus P A)ᶜ
  have hZ : IsClosed Z := (Algebra.isOpen_etaleLocus (R := P) (A := A)).isClosed_compl
  have hY : IsClosed (PrimeSpectrum.comap (algebraMap B A) '' Z) :=
    PrimeSpectrum.isClosedMap_comap_of_isIntegral (algebraMap B A)
      (fun x => Algebra.IsIntegral.isIntegral x) Z hZ
  have hp : (⟨𝔭, inferInstance⟩ : PrimeSpectrum B) ∉ PrimeSpectrum.comap (algebraMap B A) '' Z := by
    rintro ⟨Q, hQZ, hQ⟩
    apply hQZ
    exact h Q.asIdeal (congrArg PrimeSpectrum.asIdeal hQ)
  obtain ⟨_, ⟨g, rfl⟩, hpg, hsub⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hp hY.isOpen_compl
  refine ⟨g, (PrimeSpectrum.mem_basicOpen _ _).1 hpg, fun Q hQ hgQ => ?_⟩
  by_contra hne
  have hmem : PrimeSpectrum.comap (algebraMap B A) ⟨Q, hQ⟩ ∈ (PrimeSpectrum.basicOpen g : Set _) :=
    (PrimeSpectrum.mem_basicOpen _ _).2 hgQ
  exact hsub hmem ⟨⟨Q, hQ⟩, hne, rfl⟩

end

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
