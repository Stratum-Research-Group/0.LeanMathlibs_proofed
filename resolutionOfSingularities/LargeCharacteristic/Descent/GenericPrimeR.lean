import Desingularization.MathlibCompat.PolynomialCoefficients
import LargeCharacteristic.Descent.GenericData
import LargeCharacteristic.PBasisAway

noncomputable section

namespace LargeCharacteristic

namespace Descent

namespace GenericData

open IsLocalRing

universe u

variable {k : Type u} [Field k] {d : ℕ} {p : ℕ} [Fact p.Prime] [CharP k p]
  {B : Type u} [CommRing B] [IsNoetherianRing B] [Algebra k B] (D : GenericData B)

private theorem genericPrimeR_sub_C_mem_span (f : D.polyRing) :
    f - MvPolynomial.C (MvPolynomial.constantCoeff f) ∈
      Ideal.span (Set.range (MvPolynomial.X : Fin D.e → D.polyRing)) := by
  rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
  intro m hm
  by_contra h
  push Not at h
  have hm0 : m = 0 := Finsupp.ext fun i => h i (Set.mem_univ i)
  subst hm0
  rw [MvPolynomial.mem_support_iff] at hm
  apply hm
  simp only [MvPolynomial.coeff_sub, MvPolynomial.coeff_C]
  exact sub_self _

private theorem genericPrimeR_primeR_mem_iff (z : Ideal B) (f : D.polyRing) :
    f ∈ D.primeR z ↔ MvPolynomial.constantCoeff f ∈ z.map (Ideal.Quotient.mk D.P) := by
  constructor
  · intro hf
    have hle : D.primeR z ≤ (z.map (Ideal.Quotient.mk D.P)).comap MvPolynomial.constantCoeff := by
      rw [primeR, Ideal.span_le]
      rintro _ (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
      · simpa using ha
      · simp
    exact hle hf
  · intro hf
    have hsplit : f = MvPolynomial.C (MvPolynomial.constantCoeff f) +
        (f - MvPolynomial.C (MvPolynomial.constantCoeff f)) := by ring
    rw [hsplit]
    refine Ideal.add_mem _ (Ideal.subset_span (Or.inl ⟨_, hf, rfl⟩)) ?_
    exact Ideal.span_mono Set.subset_union_right (genericPrimeR_sub_C_mem_span D f)

private theorem genericPrimeR_primeR_eq_comap (z : Ideal B) :
    D.primeR z = (z.map (Ideal.Quotient.mk D.P)).comap MvPolynomial.constantCoeff :=
  Ideal.ext fun f => genericPrimeR_primeR_mem_iff D z f

theorem genericPrimeR_isPrime (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z) :
    (D.primeR z).IsPrime := by
  have : (z.map (Ideal.Quotient.mk D.P)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hz
  rw [genericPrimeR_primeR_eq_comap]
  exact Ideal.comap_isPrime _ _

theorem genericPrimeR_eq_span {ι : Type*} {b : ι → D.A} {Z : Set ι} (z : Ideal B)
    (hZ : z.map (Ideal.Quotient.mk D.P) = Ideal.span (b '' Z)) :
    D.primeR z = Ideal.span (D.polyBasis b '' (Sum.inl '' Z ∪ Set.range Sum.inr)) := by
  have himg : D.polyBasis b '' (Sum.inl '' Z ∪ Set.range Sum.inr) =
      MvPolynomial.C '' (b '' Z) ∪ Set.range MvPolynomial.X := by
    rw [Set.image_union, Set.image_image, Set.image_image, ← Set.range_comp]
    rfl
  rw [himg, primeR, hZ]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ (⟨a, ha, rfl⟩ | ⟨j, rfl⟩)
    · have h1 : MvPolynomial.C a ∈
          (Ideal.span (b '' Z)).map (MvPolynomial.C : D.A →+* D.polyRing) :=
        Ideal.mem_map_of_mem _ ha
      rw [Ideal.map_span] at h1
      exact Ideal.span_mono Set.subset_union_left h1
    · exact Ideal.subset_span (Or.inr ⟨j, rfl⟩)
  · apply Ideal.span_mono
    apply Set.union_subset_union_left
    exact Set.image_mono Ideal.subset_span

private theorem genericPrimeR_isPBasis_map {R S : Type*} [CommRing R] [CommRing S] {ι : Type*}
    (φ : R ≃+* S) {b : ι → R} (hb : IsPBasis p b) : IsPBasis p (fun i => φ (b i)) := by
  have hp := (Fact.out : p.Prime)
  refine ⟨?_, ?_⟩
  · apply PBasis.isPIndependent_of_injective hp.ne_zero (φ.symm : S →+* R) φ.symm.injective
    have : ((φ.symm : S →+* R) ∘ fun i => φ (b i)) = b := by
      funext i; simp
    rw [this]
    exact hb.isPIndependent
  · intro y
    obtain ⟨a, ha, hay⟩ := hb.isPGenerating (φ.symm y)
    refine ⟨a.mapRange φ (map_zero φ), fun μ hμ => ha μ (Finsupp.support_mapRange hμ), ?_⟩
    have h := PBasis.map_combination hp.ne_zero (φ : R →+* S) b a
    rw [hay] at h
    simp only [RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply] at h
    rw [h]
    rfl

theorem genericPrimeR_quotient_isPBasis {ι : Type*} {b : ι → D.A} {Z : Set ι}
    (z : Ideal B) (hZ : z.map (Ideal.Quotient.mk D.P) = Ideal.span (b '' Z))
    (hC : IsPBasis p fun i : (Zᶜ : Set ι) => Ideal.Quotient.mk (Ideal.span (b '' Z)) (b i)) :
    IsPBasis p fun i : ((Sum.inl '' Z ∪ Set.range Sum.inr)ᶜ : Set (ι ⊕ Fin D.e)) =>
      Ideal.Quotient.mk (D.primeR z) (D.polyBasis b i) := by
  set I : Ideal D.A := Ideal.span (b '' Z) with hI
  let φ : D.polyRing →+* D.A ⧸ I := (Ideal.Quotient.mk I).comp MvPolynomial.constantCoeff
  have hsurj : Function.Surjective φ := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact ⟨MvPolynomial.C a, by simp [φ]⟩
  have hker : D.primeR z = RingHom.ker φ := by
    ext f
    rw [genericPrimeR_primeR_mem_iff, hZ, RingHom.mem_ker]
    simp [φ, Ideal.Quotient.eq_zero_iff_mem]
  let ψ : D.polyRing ⧸ D.primeR z ≃+* D.A ⧸ I :=
    (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have hψ : ∀ f : D.polyRing, ψ (Ideal.Quotient.mk (D.primeR z) f) = φ f := by
    intro f
    simp [ψ, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]
  have hmem : ∀ j : (Zᶜ : Set ι), (Sum.inl j.1 : ι ⊕ Fin D.e) ∈
      ((Sum.inl '' Z ∪ Set.range Sum.inr)ᶜ : Set (ι ⊕ Fin D.e)) := by
    rintro ⟨j, hj⟩ (⟨j', hj', hjj⟩ | ⟨l, hl⟩)
    · obtain rfl : j' = j := Sum.inl_injective hjj
      exact hj hj'
    · exact Sum.inl_ne_inr hl.symm
  let e : (Zᶜ : Set ι) ≃ ((Sum.inl '' Z ∪ Set.range Sum.inr)ᶜ : Set (ι ⊕ Fin D.e)) :=
    Equiv.ofBijective (fun j => ⟨Sum.inl j.1, hmem j⟩) ⟨fun j j' h => by
      have := Sum.inl_injective (congrArg Subtype.val h)
      exact Subtype.ext this, fun i => by
      obtain ⟨i, hi⟩ := i
      cases i with
      | inl j =>
        refine ⟨⟨j, fun hj => hi (Or.inl ⟨j, hj, rfl⟩)⟩, rfl⟩
      | inr l => exact absurd (Or.inr ⟨l, rfl⟩) hi⟩
  have h1 := (genericPrimeR_isPBasis_map ψ.symm hC).comp_equiv e.symm
  convert h1 using 1
  funext i
  obtain ⟨j, rfl⟩ := e.surjective i
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  apply ψ.injective
  rw [RingEquiv.apply_symm_apply, hψ]
  change (Ideal.Quotient.mk I) (MvPolynomial.constantCoeff (MvPolynomial.C (b j.1))) = _
  simp

theorem genericPrimeR_exists_not_mem (q : Ideal B) (a : D.polyRing) (ha : a ∉ D.primeR q) :
    ∃ s : B, s ∉ q ∧ ∀ z : Ideal B, D.P ≤ z → a ∈ D.primeR z → s ∈ z := by
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (I := D.P) (MvPolynomial.constantCoeff a)
  refine ⟨s, fun hsq => ha ?_, fun z hz haz => ?_⟩
  · rw [genericPrimeR_primeR_mem_iff, ← hs]
    exact Ideal.mem_map_of_mem _ hsq
  · rw [genericPrimeR_primeR_mem_iff, ← hs,
      Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective] at haz
    obtain ⟨t, ht, hts⟩ := haz
    have hts' : t - s ∈ D.P := Ideal.Quotient.eq.mp hts
    have : s = t - (t - s) := by ring
    rw [this]
    exact z.sub_mem ht (hz hts')

private theorem genericPrimeR_height_add_height_le {R : Type*} [CommRing R] (I z : Ideal R)
    [I.IsPrime] [z.IsPrime] (hIz : I ≤ z) :
    (z.map (Ideal.Quotient.mk I)).height + I.height ≤ z.height := by
  have hzb : (z.map (Ideal.Quotient.mk I)).IsPrime := Ideal.isPrime_map_quotientMk_of_isPrime hIz
  let f : PrimeSpectrum (R ⧸ I) → PrimeSpectrum R := PrimeSpectrum.comap (Ideal.Quotient.mk I)
  have hf : StrictMono f := by
    intro a b hab
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hab ⊢
    simp only [f, PrimeSpectrum.comap_asIdeal]
    exact lt_of_le_of_ne (Ideal.comap_mono hab.le) fun h =>
      hab.ne (Ideal.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective h)
  have h1 : z.height = Order.height (⟨z, inferInstance⟩ : PrimeSpectrum R) :=
    PrimeSpectrum.height_eq_orderHeight ⟨z, inferInstance⟩
  have h2 : I.height = Order.height (⟨I, inferInstance⟩ : PrimeSpectrum R) :=
    PrimeSpectrum.height_eq_orderHeight ⟨I, inferInstance⟩
  have h3 : (z.map (Ideal.Quotient.mk I)).height =
      Order.height (⟨_, hzb⟩ : PrimeSpectrum (R ⧸ I)) :=
    PrimeSpectrum.height_eq_orderHeight ⟨_, hzb⟩
  rw [h1, h2, h3, Order.height_eq_iSup_last_eq (⟨_, hzb⟩ : PrimeSpectrum (R ⧸ I)),
    Order.height_eq_iSup_last_eq (⟨I, inferInstance⟩ : PrimeSpectrum R), iSup_subtype',
    iSup_subtype']
  have : Nonempty {p : LTSeries (PrimeSpectrum (R ⧸ I)) // p.last = ⟨_, hzb⟩} :=
    ⟨⟨RelSeries.singleton _ _, rfl⟩⟩
  have : Nonempty {q : LTSeries (PrimeSpectrum R) // q.last = ⟨I, inferInstance⟩} :=
    ⟨⟨RelSeries.singleton _ _, rfl⟩⟩
  refine ENat.iSup_add_iSup_le fun p q => ?_
  obtain ⟨p, hp⟩ := p
  obtain ⟨q, hq⟩ := q
  dsimp only
  let p' := p.map f hf
  have hlast : p'.last ≤ ⟨z, inferInstance⟩ := by
    rw [← PrimeSpectrum.asIdeal_le_asIdeal]
    simp only [p', LTSeries.last_map, hp, f, PrimeSpectrum.comap_asIdeal]
    intro x hx
    exact (Ideal.mem_quotient_iff_mem hIz).mp hx
  have hhead : q.last ≤ p'.head := by
    rw [← PrimeSpectrum.asIdeal_le_asIdeal, hq]
    simp only [p', LTSeries.head_map, f, PrimeSpectrum.comap_asIdeal]
    intro x hx
    rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact zero_mem _
  have hlen : p'.length = p.length := rfl
  rcases hhead.lt_or_eq with hlt | heq
  · have := Order.length_le_height (p := q.append p' hlt) (x := ⟨z, inferInstance⟩)
      (by simpa using hlast)
    simp only [RelSeries.append_length, hlen] at this
    refine le_trans ?_ this
    norm_cast
    omega
  · have := Order.length_le_height (p := q.smash p' heq) (x := ⟨z, inferInstance⟩)
      (by simpa using hlast)
    simp only [RelSeries.smash_length, hlen] at this
    refine le_trans ?_ this
    norm_cast
    omega

theorem genericPrimeR_ringKrullDim_le [D.P.IsPrime]
    (hP : D.P.height = D.e) (z : Ideal B) [z.IsPrime] (hz : D.P ≤ z)
    (hzE : EFTLocal k d (Localization.AtPrime z)) [(D.primeR z).IsPrime] :
    ringKrullDim (Localization.AtPrime (D.primeR z)) ≤ ((d + 1 : ℕ) : WithBot ℕ∞) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height (D.primeR z)
    (Localization.AtPrime (D.primeR z))]
  have hz1 := hzE.dim_le
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height z (Localization.AtPrime z)] at hz1
  refine le_trans (WithBot.coe_le_coe.mpr ?_) hz1
  have hJ : Set.range (MvPolynomial.X : Fin D.e → D.polyRing) ⊆ (D.primeR z : Set D.polyRing) :=
    fun _ ⟨j, hj⟩ => hj ▸ Ideal.subset_span (Or.inr ⟨j, rfl⟩)
  have h1 := Ideal.height_le_height_add_encard_of_subset
    (Set.range (MvPolynomial.X : Fin D.e → D.polyRing)) hJ
  have henc : (Set.range (MvPolynomial.X : Fin D.e → D.polyRing)).encard ≤ D.e := by
    calc _ ≤ (Set.univ : Set (Fin D.e)).encard := by
          rw [← Set.image_univ]; exact Set.encard_image_le _ _
      _ = D.e := by simp [Set.encard_univ]
  have hker : Ideal.span (Set.range (MvPolynomial.X : Fin D.e → D.polyRing)) =
      RingHom.ker (MvPolynomial.constantCoeff : D.polyRing →+* D.A) := by
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      simp
    · intro f hf
      rw [RingHom.mem_ker] at hf
      have := genericPrimeR_sub_C_mem_span D f
      rwa [hf, map_zero, sub_zero] at this
  have hsurj : Function.Surjective (MvPolynomial.constantCoeff : D.polyRing →+* D.A) :=
    fun a => ⟨MvPolynomial.C a, by simp⟩
  let χ := (Ideal.quotEquivOfEq hker).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have hcomap : (D.primeR z).map
      (Ideal.Quotient.mk (Ideal.span (Set.range (MvPolynomial.X : Fin D.e → D.polyRing)))) =
      (z.map (Ideal.Quotient.mk D.P)).comap χ := by
    ext x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.mem_quotient_iff_mem (Ideal.span_le.mpr hJ), Ideal.mem_comap,
      genericPrimeR_primeR_mem_iff]
    simp [χ]
  have h3 := genericPrimeR_height_add_height_le D.P z hz
  rw [hP] at h3
  calc (D.primeR z).height ≤ _ := h1
    _ ≤ (z.map (Ideal.Quotient.mk D.P)).height + D.e := by
      rw [hcomap, RingEquiv.height_comap]
      gcongr
    _ ≤ z.height := h3

private theorem genericPrimeR_polyBasis_isPGenerating [CharP D.A p] {ι : Type*} {b : ι → D.A}
    (hb : IsPGenerating p b) : IsPGenerating p (D.polyBasis b) := by
  have hp := (Fact.out : p.Prime)
  have hC : ∀ a : D.A, MvPolynomial.C a ∈ PBasis.combSubring (p := p) (D.polyBasis b) := by
    intro a
    obtain ⟨c, hc, rfl⟩ := hb a
    rw [PBasis.mem_combSubring_iff, PBasis.map_combination hp.ne_zero]
    have hcomp : ((MvPolynomial.C : D.A →+* D.polyRing) ∘ b) = D.polyBasis b ∘ Sum.inl := rfl
    rw [hcomp, ← PBasis.combination_mapDomain Sum.inl_injective]
    refine ⟨_, ?_, rfl⟩
    intro μ hμ
    classical
    obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hμ)
    exact PBasisFinite.isRestricted_mapDomain hp.pos Sum.inl_injective
      (hc ν (Finsupp.support_mapRange hν))
  have hX : ∀ j, MvPolynomial.X j ∈ PBasis.combSubring (p := p) (D.polyBasis b) := fun j =>
    PBasis.mem_combinations (b := D.polyBasis b) (Sum.inr j)
  intro f
  have hf : f ∈ PBasis.combSubring (p := p) (D.polyBasis b) := by
    induction f using MvPolynomial.induction_on with
    | C a => exact hC a
    | add f g hf hg => exact add_mem hf hg
    | mul_X f j hf => exact mul_mem hf (hX j)
  exact hf

private theorem genericPrimeR_polyBasis_monomial {ι : Type*} (b : ι → D.A)
    (t : ι ⊕ Fin D.e →₀ ℕ) :
    PBasis.monomial (D.polyBasis b) t =
      MvPolynomial.monomial (t.comapDomain Sum.inr Sum.inr_injective.injOn)
        (PBasis.monomial b (t.comapDomain Sum.inl Sum.inl_injective.injOn)) := by
  conv_lhs => rw [← Finsupp.comapDomain_sumElim_comapDomain t]
  unfold PBasis.monomial
  rw [Finsupp.prod_sumElim, MvPolynomial.monomial_eq, map_finsuppProd]
  simp only [map_pow]
  rfl

private theorem genericPrimeR_coeff_pow_mul_monomial [CharP D.A p] (g : D.polyRing) (a : D.A)
    (κ ν ν₀ : Fin D.e →₀ ℕ) (hν : PBasis.IsRestricted p ν) (hν₀ : PBasis.IsRestricted p ν₀) :
    MvPolynomial.coeff (p • κ + ν₀) (g ^ p * MvPolynomial.monomial ν a) =
      if ν = ν₀ then MvPolynomial.coeff κ g ^ p * a else 0 := by
  have hp := (Fact.out : p.Prime)
  rw [← MvPolynomial.map_frobenius_expand p, MvPolynomial.coeff_mul_monomial']
  by_cases h2 : ν = ν₀
  · subst h2
    rw [if_pos le_add_self, if_pos rfl, add_tsub_cancel_right, MvPolynomial.coeff_map,
      MvPolynomial.coeff_expand_smul p hp.ne_zero, frobenius_def]
  · rw [if_neg h2]
    split_ifs with h1
    · obtain ⟨j, hj⟩ : ∃ j, ν j ≠ ν₀ j := by
        by_contra h
        push Not at h
        exact h2 (Finsupp.ext h)
      have hle : ν j ≤ p * κ j + ν₀ j := by
        have := h1 j
        simpa using this
      have hnd : ¬ p ∣ (p • κ + ν₀ - ν) j := by
        intro hdvd
        simp only [Finsupp.tsub_apply, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at hdvd
        rcases Nat.lt_or_gt_of_ne hj with hlt | hgt
        · have h3 : p * κ j + ν₀ j - ν j = p * κ j + (ν₀ j - ν j) := by omega
          rw [h3] at hdvd
          have h4 : p ∣ ν₀ j - ν j := (Nat.dvd_add_right (dvd_mul_right p _)).mp hdvd
          have h5 := Nat.le_of_dvd (by omega) h4
          have := hν₀ j
          omega
        · have h3 : p * κ j + ν₀ j - ν j + (ν j - ν₀ j) = p * κ j := by omega
          have h6 := dvd_mul_right p (κ j)
          rw [← h3] at h6
          have h4 : p ∣ ν j - ν₀ j := (Nat.dvd_add_right hdvd).mp h6
          have h5 := Nat.le_of_dvd (by omega) h4
          have := hν j
          omega
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_expand_of_not_dvd g hnd, map_zero, zero_mul]
    · rfl

private theorem genericPrimeR_polyBasis_isPIndependent [CharP D.A p] {ι : Type*} {b : ι → D.A}
    (hb : IsPIndependent p b) : IsPIndependent p (D.polyBasis b) := by
  classical
  have hp := (Fact.out : p.Prime)
  intro c hc h0
  let L : (ι ⊕ Fin D.e →₀ ℕ) → (ι →₀ ℕ) := fun t => t.comapDomain Sum.inl Sum.inl_injective.injOn
  let Rr : (ι ⊕ Fin D.e →₀ ℕ) → (Fin D.e →₀ ℕ) := fun t =>
    t.comapDomain Sum.inr Sum.inr_injective.injOn
  have hLR : ∀ t, (L t).sumElim (Rr t) = t := fun t => Finsupp.comapDomain_sumElim_comapDomain t
  have hresR : ∀ t, PBasis.IsRestricted p t → PBasis.IsRestricted p (Rr t) :=
    fun t ht j => ht (Sum.inr j)
  have key : ∀ (ν₀ : Fin D.e →₀ ℕ), PBasis.IsRestricted p ν₀ → ∀ (κ : Fin D.e →₀ ℕ) (μ : ι →₀ ℕ),
      MvPolynomial.coeff κ (c (μ.sumElim ν₀)) = 0 := by
    intro ν₀ hν₀ κ
    have hinj : Function.Injective (fun μ : ι →₀ ℕ => μ.sumElim ν₀) := by
      intro μ μ' h
      have := congrArg (fun t => Finsupp.comapDomain Sum.inl t Sum.inl_injective.injOn) h
      simpa using this
    set a' : (ι →₀ ℕ) →₀ D.A := (c.comapDomain (fun μ => μ.sumElim ν₀) hinj.injOn).mapRange
      (MvPolynomial.coeff κ) (MvPolynomial.coeff_zero_apply κ) with ha'
    have ha'_apply : ∀ μ, a' μ = MvPolynomial.coeff κ (c (μ.sumElim ν₀)) := fun μ => by
      simp [ha', Finsupp.mapRange_apply, Finsupp.comapDomain_apply]
    have hres' : ∀ μ ∈ a'.support, PBasis.IsRestricted p μ := by
      intro μ hμ i
      have h1 : c (μ.sumElim ν₀) ≠ 0 := by
        intro h
        rw [Finsupp.mem_support_iff, ha'_apply, h, MvPolynomial.coeff_zero_apply] at hμ
        exact hμ rfl
      have := hc _ (Finsupp.mem_support_iff.mpr h1) (Sum.inl i)
      simpa using this
    have hf : ∀ t ∈ c.support, MvPolynomial.coeff (p • κ + ν₀)
        (c t ^ p * PBasis.monomial (D.polyBasis b) t) =
        if Rr t = ν₀ then MvPolynomial.coeff κ (c t) ^ p * PBasis.monomial b (L t) else 0 := by
      intro t ht
      rw [genericPrimeR_polyBasis_monomial]
      exact genericPrimeR_coeff_pow_mul_monomial D (c t) _ κ (Rr t) ν₀ (hresR t (hc t ht)) hν₀
    have hback : ∀ t, Rr t = ν₀ → (L t).sumElim ν₀ = t := fun t hr => by
      rw [← hr]; exact hLR t
    have hcomb : PBasis.combination p b a' =
        MvPolynomial.coeff (p • κ + ν₀) (PBasis.combination p (D.polyBasis b) c) := by
      unfold PBasis.combination Finsupp.sum
      rw [MvPolynomial.coeff_sum]
      symm
      apply Finset.sum_bij_ne_zero (fun t _ _ => L t)
      · intro t ht hne
        rw [hf t ht] at hne
        split_ifs at hne with hr
        · rw [Finsupp.mem_support_iff, ha'_apply, hback t hr]
          intro h0'
          rw [h0', zero_pow hp.ne_zero, zero_mul] at hne
          exact hne rfl
        · exact absurd rfl hne
      · intro t1 h11 h12 t2 h21 h22 heq
        rw [hf t1 h11] at h12
        rw [hf t2 h21] at h22
        split_ifs at h12 with hr1
        · split_ifs at h22 with hr2
          · rw [← hback t1 hr1, ← hback t2 hr2]
            exact congrArg (fun μ : ι →₀ ℕ => μ.sumElim ν₀) heq
          · exact absurd rfl h22
        · exact absurd rfl h12
      · intro μ hμ hne
        have h1 : c (μ.sumElim ν₀) ≠ 0 := by
          intro h
          rw [Finsupp.mem_support_iff, ha'_apply, h, MvPolynomial.coeff_zero_apply] at hμ
          exact hμ rfl
        have hmem : μ.sumElim ν₀ ∈ c.support := Finsupp.mem_support_iff.mpr h1
        have hR : Rr (μ.sumElim ν₀) = ν₀ := by simp [Rr]
        have hL : L (μ.sumElim ν₀) = μ := by simp [L]
        refine ⟨μ.sumElim ν₀, hmem, ?_, hL⟩
        rw [hf _ hmem, if_pos hR, hL, ← ha'_apply]
        exact hne
      · intro t ht hne
        rw [hf t ht] at hne ⊢
        split_ifs at hne ⊢ with hr
        · rw [ha'_apply, hback t hr]
        · exact absurd rfl hne
    have ha0 : a' = 0 := hb a' hres' (by rw [hcomb, h0, MvPolynomial.coeff_zero_apply])
    intro μ
    rw [← ha'_apply, ha0, Finsupp.coe_zero, Pi.zero_apply]
  refine Finsupp.ext fun t => ?_
  by_cases ht : t ∈ c.support
  · have hrt := hresR t (hc t ht)
    rw [Finsupp.coe_zero, Pi.zero_apply]
    ext κ
    rw [← hLR t, key (Rr t) hrt κ (L t), MvPolynomial.coeff_zero_apply]
  · simpa using ht

theorem genericPrimeR_polyBasis_isPBasis [CharP D.A p] {ι : Type*} {b : ι → D.A} (hb : IsPBasis p b) :
    IsPBasis p (D.polyBasis b) :=
  ⟨genericPrimeR_polyBasis_isPIndependent D hb.isPIndependent,
    genericPrimeR_polyBasis_isPGenerating D hb.isPGenerating⟩

end GenericData

end Descent

end LargeCharacteristic

end
