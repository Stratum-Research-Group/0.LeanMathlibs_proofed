import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.GradedDecompositionMembership
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace HomogeneousChartData
namespace HomogeneousOrbitCharts

open IsLocalRing DirectSum Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.HomogeneousChartData.HomogeneousPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CompletedCoordinateChart.PBasisLocalization

section
variable (p : ℕ) [hp : Fact p.Prime] {A : Type u} [CommRing A] {j : ℕ} {σ : Type*} [SetLike σ A]
  [AddSubgroupClass σ A] (𝒜 : (Fin (j + 1) → ℤ) → σ) [GradedRing 𝒜]
  (mm : Ideal A) [mm.IsPrime] (L : Type u) [CommRing L] [Algebra A L] [IsLocalization.AtPrime L mm] [IsLocalRing L]
  [CharP (ResidueField L) p]

theorem residue_ne_sum_pow_mul_prod (hmm : mm.IsHomogeneous 𝒜) (hp0 : (p : A) ∈ mm)
    (d : ℤ) (hd : d ≠ 0) (hdiv : ∀ (l : Fin (j + 1) → ℤ) (a : A), a ∈ 𝒜 l → a ∉ mm → d ∣ l (Fin.last j))
    {ν : A} {wν : Fin (j + 1) → ℤ} (hν : ν ∈ 𝒜 wν) (hνd : wν (Fin.last j) = d) (hνm : ν ∉ mm)
    {D : ℕ} (h : Fin D → A) (lh : Fin D → Fin (j + 1) → ℤ) (hh : ∀ i, h i ∈ 𝒜 (lh i))
    (hh0 : ∀ i, lh i (Fin.last j) = 0) (c : (Fin D → Fin p) → ResidueField L) :
    residue L (algebraMap A L ν) ≠ ∑ a, c a ^ p * ∏ i, (residue L (algebraMap A L (h i))) ^ (a i : ℕ) := by
  classical
  intro heq
  choose z hz using fun a => residue_surjective (c a)
  obtain ⟨⟨S, hS⟩, hSint⟩ := IsLocalization.exist_integer_multiples (M := mm.primeCompl) Finset.univ z
  choose g hg using fun a => hSint a (Finset.mem_univ a)
  apply sub_sum_pow_mul_monomial_not_mem p 𝒜 mm hmm hp0 d hd hdiv hν hνd hνm h lh hh hh0 S hS g
  rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff L mm, ← residue_eq_zero_iff]
  have hSres : ∀ a, residue L (algebraMap A L (g a)) = residue L (algebraMap A L S) * c a := by
    intro a
    have e : algebraMap A L (g a) = (S : A) • z a := hg a
    rw [e, Algebra.smul_def, map_mul, hz]
  simp only [map_sub, map_mul, map_pow, map_sum, hSres, heq, NilpotentLifting.monomial, map_prod]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_eq_zero fun a _ => by ring

theorem mem_closure_frobenius_residue_homogeneous (d : ℤ) (hdiv : ∀ (l : Fin (j + 1) → ℤ) (a : A), a ∈ 𝒜 l → a ∉ mm → d ∣ l (Fin.last j))
    {ν νi : A} {wν : Fin (j + 1) → ℤ} (hν : ν ∈ 𝒜 wν) (hνi : νi ∈ 𝒜 (-wν)) (hνν : ν * νi = 1)
    (hνd : wν (Fin.last j) = d) :
    ∀ z : ResidueField L, z ∈ Subring.closure (Set.range (frobenius (ResidueField L) p) ∪
      ({residue L (algebraMap A L ν)} ∪ {y | ∃ (l : Fin (j + 1) → ℤ) (a : A), a ∈ 𝒜 l ∧ l (Fin.last j) = 0 ∧
        y = residue L (algebraMap A L a)})) := by
  classical
  set T := Subring.closure (Set.range (frobenius (ResidueField L) p) ∪
      ({residue L (algebraMap A L ν)} ∪ {y | ∃ (l : Fin (j + 1) → ℤ) (a : A), a ∈ 𝒜 l ∧ l (Fin.last j) = 0 ∧
        y = residue L (algebraMap A L a)})) with hT
  have hfr : ∀ w : ResidueField L, w ^ p ∈ T := fun w =>
    Subring.subset_closure (Or.inl ⟨w, by rw [frobenius_def]⟩)
  have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp.out.one_lt.le).symm
  have hinv : ∀ w : ResidueField L, w ∈ T → w⁻¹ ∈ T := by
    intro w hw
    by_cases h0 : w = 0
    · rw [h0, inv_zero]; exact T.zero_mem
    · have e : w⁻¹ = w ^ (p - 1) * (w⁻¹) ^ p := by
        calc w⁻¹ = (w * w⁻¹) ^ (p - 1) * w⁻¹ := by rw [mul_inv_cancel₀ h0, one_pow, one_mul]
          _ = w ^ (p - 1) * (w⁻¹ ^ (p - 1) * w⁻¹) := by rw [mul_pow]; ring
          _ = w ^ (p - 1) * (w⁻¹) ^ p := by rw [← pow_succ, ← hp1]
      rw [e]; exact T.mul_mem (T.pow_mem hw _) (hfr _)
  set rs : A → ResidueField L := fun a => residue L (algebraMap A L a) with hrs
  have hνT : rs ν ∈ T := Subring.subset_closure (Or.inr (Or.inl rfl))
  have hνiT : rs νi ∈ T := by
    have e : rs νi = (rs ν)⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [hrs]; simp only; rw [← map_mul, ← map_mul, mul_comm, hνν, map_one, map_one]
    rw [e]; exact hinv _ hνT
  have h0T : ∀ (l : Fin (j + 1) → ℤ) (a : A), a ∈ 𝒜 l → l (Fin.last j) = 0 → rs a ∈ T :=
    fun l a ha hl => Subring.subset_closure (Or.inr (Or.inr ⟨l, a, ha, hl, rfl⟩))
  have hhom : ∀ (l : Fin (j + 1) → ℤ) (a : A), a ∈ 𝒜 l → rs a ∈ T := by
    intro l a ha
    by_cases ham : a ∈ mm
    · have : rs a = 0 := by
        rw [hrs]; simp only
        rw [residue_eq_zero_iff]; exact (IsLocalization.AtPrime.to_map_mem_maximal_iff L mm a).2 ham
      rw [this]; exact T.zero_mem
    obtain ⟨k, hk⟩ := hdiv l a ha ham
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · have ha' : a * νi ^ n ∈ 𝒜 (l + n • (-wν)) := SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n hνi)
      have hl' : (l + n • (-wν)) (Fin.last j) = 0 := by
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply]
        simp only [nsmul_eq_mul, hk, hνd]; ring
      have e : rs a = rs (a * νi ^ n) * rs ν ^ n := by
        rw [hrs]; simp only
        rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, mul_assoc, ← mul_pow, mul_comm νi, hνν, one_pow, mul_one]
      rw [e]; exact T.mul_mem (h0T _ _ ha' hl') (T.pow_mem hνT n)
    · have ha' : a * ν ^ n ∈ 𝒜 (l + n • wν) := SetLike.mul_mem_graded ha (SetLike.pow_mem_graded n hν)
      have hl' : (l + n • wν) (Fin.last j) = 0 := by
        simp only [Pi.add_apply, Pi.smul_apply]
        simp only [nsmul_eq_mul, hk, hνd]; ring
      have e : rs a = rs (a * ν ^ n) * rs νi ^ n := by
        rw [hrs]; simp only
        rw [← map_pow, ← map_pow, ← map_mul, ← map_mul, mul_assoc, ← mul_pow, hνν, one_pow, mul_one]
      rw [e]; exact T.mul_mem (h0T _ _ ha' hl') (T.pow_mem hνiT n)
  have hall : ∀ y : A, rs y ∈ T := by
    intro y
    rw [← sum_support_decompose 𝒜 y, hrs]
    simp only [map_sum]
    exact T.sum_mem fun l _ => hhom l _ (SetLike.coe_mem _)
  intro z
  obtain ⟨w, rfl⟩ := residue_surjective z
  obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalization.mk'_surjective mm.primeCompl w
  have hs : rs (s : A) ≠ 0 := by
    intro h0
    exact (residue_ne_zero_iff_isUnit _).2 (IsLocalization.map_units L s) h0
  have e : residue L (IsLocalization.mk' L y s) = rs y * (rs (s : A))⁻¹ := by
    rw [eq_mul_inv_iff_mul_eq₀ hs, hrs]; simp only; rw [← map_mul, IsLocalization.mk'_spec]
  rw [e]
  exact T.mul_mem (hall y) (hinv _ (hall s))

theorem injective_of_isPBasis {κ : Type*} [Field κ] [CharP κ p] {D : ℕ} {b : Fin D → κ} (hb : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p b) :
    Function.Injective b := by
  classical
  intro i i' hii
  by_contra hne
  have hp1 : (1 : ℕ) < p := hp.out.one_lt
  let sg : Fin D → Fin D → Fin p := fun k l => if l = k then ⟨1, hp1⟩ else ⟨0, hp.out.pos⟩
  have hm : ∀ k, (∏ l, b l ^ ((sg k l : Fin p) : ℕ)) = b k := by
    intro k
    rw [Finset.prod_eq_single k]
    · simp [sg]
    · intro l _ hl; simp [sg, hl]
    · intro h'; exact absurd (Finset.mem_univ k) h'
  have h1 := hb.1.injective (a₁ := sg i) (a₂ := sg i') (by simp only [hm, hii])
  have h2 := congrFun h1 i
  simp only [sg, if_pos rfl] at h2
  rw [if_neg hne] at h2
  exact one_ne_zero (congrArg Fin.val h2)

theorem exists_isPBasis_residue_homogeneous (hFF : QuasiExcellentResolution.IsFiniteOverPthPowers p (ResidueField L)) (hmm : mm.IsHomogeneous 𝒜) (hp0 : (p : A) ∈ mm)
    (d : ℤ) (hd : d ≠ 0) (hdiv : ∀ (l : Fin (j + 1) → ℤ) (a : A), a ∈ 𝒜 l → a ∉ mm → d ∣ l (Fin.last j))
    {ν νi : A} {wν : Fin (j + 1) → ℤ} (hν : ν ∈ 𝒜 wν) (hνi : νi ∈ 𝒜 (-wν)) (hνν : ν * νi = 1)
    (hνd : wν (Fin.last j) = d) (hνm : ν ∉ mm) :
    ∃ (D : ℕ) (c : Fin D → A) (lc : Fin D → Fin (j + 1) → ℤ) (iν : Fin D), c iν = ν ∧ lc iν = wν ∧
      (∀ i, c i ∈ 𝒜 (lc i)) ∧ (∀ i, i ≠ iν → lc i (Fin.last j) = 0) ∧
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p (fun i => residue L (algebraMap A L (c i))) := by
  classical
  obtain ⟨D, b, hb, hbH⟩ := exists_isPBasis_mem_of_closure_eq p hFF _ (mem_closure_frobenius_residue_homogeneous p 𝒜 mm L d hdiv hν hνi hνν hνd)
  have hex : ∃ iν, b iν = residue L (algebraMap A L ν) := by
    by_contra hno
    push_neg at hno
    have hH : ∀ i, ∃ (l : Fin (j + 1) → ℤ) (a : A), a ∈ 𝒜 l ∧ l (Fin.last j) = 0 ∧
        b i = residue L (algebraMap A L a) := by
      intro i
      rcases hbH i with h1 | h1
      · exact absurd h1 (hno i)
      · exact h1
    choose lh h hh hh0 hbh using hH
    have hmem : residue L (algebraMap A L ν) ∈ Submodule.span (frobenius (ResidueField L) p).fieldRange
        (Set.range fun a : Fin D → Fin p => ∏ i, b i ^ (a i : ℕ)) := by rw [hb.2]; exact Submodule.mem_top
    obtain ⟨cc, hcc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hmem
    choose e he using fun a => RingHom.mem_fieldRange.1 (cc a).2
    apply residue_ne_sum_pow_mul_prod p 𝒜 mm L hmm hp0 d hd hdiv hν hνd hνm h lh hh hh0 e
    rw [← hcc]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Subfield.smul_def, ← he a, frobenius_def]
    simp only [hbh, smul_eq_mul]
  obtain ⟨iν, hiν⟩ := hex
  have hinj := injective_of_isPBasis p hb
  have hH : ∀ i, ∃ (l : Fin (j + 1) → ℤ) (a : A), a ∈ 𝒜 l ∧ (i ≠ iν → l (Fin.last j) = 0) ∧
      b i = residue L (algebraMap A L a) := by
    intro i
    by_cases hi : i = iν
    · exact ⟨wν, ν, hν, fun h' => absurd hi h', by rw [hi, hiν]⟩
    · rcases hbH i with h1 | ⟨l, a, ha, hl, hba⟩
      · exact absurd (hinj (h1.trans hiν.symm)) hi
      · exact ⟨l, a, ha, fun _ => hl, hba⟩
  choose lc c hc hlc hbc using hH
  refine ⟨D, Function.update c iν ν, Function.update lc iν wν, iν, by simp, by simp, fun i => ?_,
    fun i hi => ?_, ?_⟩
  · by_cases hi : i = iν
    · subst hi; simp [hν]
    · simp [Function.update_of_ne hi, hc i]
  · simp [Function.update_of_ne hi, hlc i hi]
  · have e : (fun i => residue L (algebraMap A L (Function.update c iν ν i))) = b := by
      funext i
      by_cases hi : i = iν
      · subst hi; simp [hiν]
      · simp [Function.update_of_ne hi, hbc i]
    rw [e]; exact hb

theorem isPBasis_residue_of_localization {D : ℕ} (c : Fin D → A) (L' : Type u) [CommRing L'] [Algebra A L']
    [IsLocalization.AtPrime L' mm] [IsLocalRing L'] [CharP (ResidueField L') p]
    (h : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p (fun i => residue L (algebraMap A L (c i)))) :
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.IsPBasis p (fun i => residue L' (algebraMap A L' (c i))) := by
  let e : L ≃ₐ[A] L' := IsLocalization.algEquiv mm.primeCompl L L'
  let σ' := ResidueField.mapEquiv (e : L ≃+* L')
  rw [isPBasis_iff_isPBasisOfRing] at h ⊢
  refine isPBasisOfRing_of_ringEquiv σ'.symm _ _ (fun i => ?_) h
  rw [RingEquiv.symm_apply_eq, ResidueField.mapEquiv_apply, ResidueField.map_residue]
  congr 1
  exact (e.commutes (c i)).symm

theorem frobenius_finite_of_ringEquiv {K K' : Type*} [Field K] [Field K'] [CharP K p] [CharP K' p] (e : K ≃+* K')
    (h : (frobenius K p).Finite) : (frobenius K' p).Finite := by
  have hc : frobenius K' p = ((e : K →+* K').comp (frobenius K p)).comp (e.symm : K' →+* K) := by
    ext x; simp [frobenius_def, map_pow]
  rw [hc]
  exact ((RingHom.Finite.of_surjective _ e.surjective).comp h).comp
    (RingHom.Finite.of_surjective _ e.symm.surjective)

theorem isFiniteOverPthPowers_residueField_of_quotient [CharP (A ⧸ mm) p] (hF : (frobenius (A ⧸ mm) p).Finite) :
    QuasiExcellentResolution.IsFiniteOverPthPowers p (ResidueField L) := by
  have hIP : mm ≤ mm := le_rfl
  haveI : (mm.map (Ideal.Quotient.mk mm)).IsPrime := isPrime_map_quotient_mk hIP
  haveI := isLocalization_atPrime_quotient hIP L
  haveI : IsLocalRing (L ⧸ mm.map (algebraMap A L)) :=
    IsLocalization.AtPrime.isLocalRing _ (mm.map (Ideal.Quotient.mk mm))
  let σ' : ResidueField L ≃+* ResidueField (L ⧸ mm.map (algebraMap A L)) :=
    residueFieldEquivOfSurjective _ Ideal.Quotient.mk_surjective
  haveI : CharP (ResidueField (L ⧸ mm.map (algebraMap A L))) p :=
    charP_of_injective_ringHom (f := (σ' : ResidueField L →+* _)) σ'.injective p
  have h1 := isFiniteOverPthPowers_residueField_of_frobenius_finite p hF (mm.map (Ideal.Quotient.mk mm)) (L ⧸ mm.map (algebraMap A L))
  exact (QuasiExcellentResolution.EmbeddedResolutionComparison.isFrobeniusFinite_iff_isFiniteOverPthPowers p _).1 (frobenius_finite_of_ringEquiv p σ'.symm ((QuasiExcellentResolution.EmbeddedResolutionComparison.isFrobeniusFinite_iff_isFiniteOverPthPowers p _).2 h1))

end

end HomogeneousOrbitCharts
end HomogeneousChartData
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
