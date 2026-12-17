import LargeCharacteristic.Descent.GenericPrimeR
import LargeCharacteristic.Excellent.Defs

noncomputable section

namespace LargeCharacteristic.Excellent

namespace Descent

namespace GenericData

open IsLocalRing LargeCharacteristic.Descent LargeCharacteristic.Descent.GenericData

universe u

variable {k : Type u} [Field k] {d : ℕ}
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
    (hzE : ExcLocal k d (Localization.AtPrime z)) [(D.primeR z).IsPrime] :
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

private theorem genericPrimeR_span_X_eq_ker :
    Ideal.span (Set.range (MvPolynomial.X : Fin D.e → D.polyRing)) =
      RingHom.ker (MvPolynomial.constantCoeff : D.polyRing →+* D.A) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have := genericPrimeR_sub_C_mem_span D f
    rwa [hf, map_zero, sub_zero] at this

private theorem genericPrimeR_exists_quotEquiv (z : Ideal B) :
    ∃ χ : (D.polyRing ⧸ Ideal.span (Set.range (MvPolynomial.X : Fin D.e → D.polyRing))) ≃+* D.A,
      (D.primeR z).map
        (Ideal.Quotient.mk (Ideal.span (Set.range (MvPolynomial.X : Fin D.e → D.polyRing)))) =
      (z.map (Ideal.Quotient.mk D.P)).comap χ := by
  have hJ : Set.range (MvPolynomial.X : Fin D.e → D.polyRing) ⊆ (D.primeR z : Set D.polyRing) :=
    fun _ ⟨j, hj⟩ => hj ▸ Ideal.subset_span (Or.inr ⟨j, rfl⟩)
  have hsurj : Function.Surjective (MvPolynomial.constantCoeff : D.polyRing →+* D.A) :=
    fun a => ⟨MvPolynomial.C a, by simp⟩
  let χ := (Ideal.quotEquivOfEq (genericPrimeR_span_X_eq_ker D)).trans
    (RingHom.quotientKerEquivOfSurjective hsurj)
  refine ⟨χ, ?_⟩
  ext x
  obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.mem_quotient_iff_mem (Ideal.span_le.mpr hJ), Ideal.mem_comap,
    genericPrimeR_primeR_mem_iff]
  simp [χ]

private def genericPrimeR_kill (j : ℕ) : D.polyRing →ₐ[D.A] D.polyRing :=
  MvPolynomial.aeval fun i : Fin D.e => if (i : ℕ) < j then 0 else MvPolynomial.X i

private theorem genericPrimeR_kill_X (j : ℕ) (i : Fin D.e) :
    genericPrimeR_kill D j (MvPolynomial.X i) = if (i : ℕ) < j then 0 else MvPolynomial.X i := by
  simp only [genericPrimeR_kill, MvPolynomial.aeval_X]

private theorem genericPrimeR_kill_succ (j : ℕ) (f : D.polyRing) :
    genericPrimeR_kill D (j + 1) (genericPrimeR_kill D j f) = genericPrimeR_kill D (j + 1) f := by
  have h : (genericPrimeR_kill D (j + 1)).comp (genericPrimeR_kill D j) = genericPrimeR_kill D (j + 1) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, genericPrimeR_kill_X D j i]
    by_cases hi : (i : ℕ) < j
    · rw [if_pos hi, map_zero, genericPrimeR_kill_X, if_pos (by omega)]
    · rw [if_neg hi]
  exact congrArg (fun φ : D.polyRing →ₐ[D.A] D.polyRing => φ f) h

private theorem genericPrimeR_kill_top (f : D.polyRing) :
    genericPrimeR_kill D D.e f = MvPolynomial.C (MvPolynomial.constantCoeff f) := by
  have h : (genericPrimeR_kill D D.e).toRingHom =
      (MvPolynomial.C : D.A →+* D.polyRing).comp MvPolynomial.constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [genericPrimeR_kill]
    · intro i
      simp [genericPrimeR_kill]
  exact congrArg (fun φ : D.polyRing →+* D.polyRing => φ f) h

private theorem genericPrimeR_le_height_ker [D.P.IsPrime] (j : ℕ) (hj : j ≤ D.e) :
    haveI := RingHom.ker_isPrime (genericPrimeR_kill D j).toRingHom
    ((j : ℕ) : ℕ∞) ≤ (RingHom.ker (genericPrimeR_kill D j).toRingHom).height := by
  induction j with
  | zero => simp
  | succ j ih =>
    have := RingHom.ker_isPrime (genericPrimeR_kill D j).toRingHom
    have := RingHom.ker_isPrime (genericPrimeR_kill D (j + 1)).toRingHom
    have hlt : RingHom.ker (genericPrimeR_kill D j).toRingHom <
        RingHom.ker (genericPrimeR_kill D (j + 1)).toRingHom := by
      refine lt_of_le_of_ne (fun f hf => ?_) fun heq => ?_
      · rw [RingHom.mem_ker] at hf ⊢
        change genericPrimeR_kill D (j + 1) f = 0
        rw [← genericPrimeR_kill_succ]
        change genericPrimeR_kill D (j + 1) ((genericPrimeR_kill D j).toRingHom f) = 0
        rw [hf, map_zero]
      · have hmem : (MvPolynomial.X ⟨j, by omega⟩ : D.polyRing) ∈
            RingHom.ker (genericPrimeR_kill D (j + 1)).toRingHom := by
          rw [RingHom.mem_ker]
          change genericPrimeR_kill D (j + 1) (MvPolynomial.X ⟨j, by omega⟩) = 0
          rw [genericPrimeR_kill_X, if_pos (by simp)]
        rw [← heq, RingHom.mem_ker] at hmem
        change genericPrimeR_kill D j (MvPolynomial.X ⟨j, by omega⟩) = 0 at hmem
        rw [genericPrimeR_kill_X, if_neg (by simp)] at hmem
        exact MvPolynomial.X_ne_zero _ hmem
    have h1 := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have h2 := ih (by omega)
    calc (((j + 1 : ℕ) : ℕ) : ℕ∞) = ((j : ℕ) : ℕ∞) + 1 := by push_cast; rfl
      _ ≤ _ := by gcongr
      _ ≤ _ := h1

private theorem genericPrimeR_le_height_span_X [D.P.IsPrime] :
    (D.e : ℕ∞) ≤ (Ideal.span (Set.range (MvPolynomial.X : Fin D.e → D.polyRing))).height := by
  have h := genericPrimeR_le_height_ker D D.e le_rfl
  have heq : RingHom.ker (genericPrimeR_kill D D.e).toRingHom =
      Ideal.span (Set.range (MvPolynomial.X : Fin D.e → D.polyRing)) := by
    rw [genericPrimeR_span_X_eq_ker]
    ext f
    rw [RingHom.mem_ker, RingHom.mem_ker]
    change genericPrimeR_kill D D.e f = 0 ↔ _
    rw [genericPrimeR_kill_top, MvPolynomial.C_eq_zero]
  rw [heq] at h
  exact h

theorem genericPrimeR_height_eq [D.P.IsPrime] (z : Ideal B) [z.IsPrime]
    [(D.primeR z).IsPrime] :
    (D.primeR z).height = (z.map (Ideal.Quotient.mk D.P)).height + D.e := by
  have hJ : Set.range (MvPolynomial.X : Fin D.e → D.polyRing) ⊆ (D.primeR z : Set D.polyRing) :=
    fun _ ⟨j, hj⟩ => hj ▸ Ideal.subset_span (Or.inr ⟨j, rfl⟩)
  obtain ⟨χ, hcomap⟩ := genericPrimeR_exists_quotEquiv D z
  apply le_antisymm
  · have h1 := Ideal.height_le_height_add_encard_of_subset
      (Set.range (MvPolynomial.X : Fin D.e → D.polyRing)) hJ
    have henc : (Set.range (MvPolynomial.X : Fin D.e → D.polyRing)).encard ≤ D.e := by
      calc _ ≤ (Set.univ : Set (Fin D.e)).encard := by
            rw [← Set.image_univ]; exact Set.encard_image_le _ _
        _ = D.e := by simp [Set.encard_univ]
    calc (D.primeR z).height ≤ _ := h1
      _ ≤ (z.map (Ideal.Quotient.mk D.P)).height + D.e := by
        rw [hcomap, RingEquiv.height_comap]
        gcongr
  · have : (Ideal.span (Set.range (MvPolynomial.X : Fin D.e → D.polyRing))).IsPrime := by
      rw [genericPrimeR_span_X_eq_ker]
      exact RingHom.ker_isPrime _
    have h3 := genericPrimeR_height_add_height_le
      (Ideal.span (Set.range (MvPolynomial.X : Fin D.e → D.polyRing))) (D.primeR z)
      (Ideal.span_le.mpr hJ)
    rw [hcomap, RingEquiv.height_comap] at h3
    calc (z.map (Ideal.Quotient.mk D.P)).height + D.e ≤
        (z.map (Ideal.Quotient.mk D.P)).height +
          (Ideal.span (Set.range (MvPolynomial.X : Fin D.e → D.polyRing))).height := by
          gcongr
          exact genericPrimeR_le_height_span_X D
      _ ≤ _ := h3

theorem genericPrimeR_mem_iff (z : Ideal B) (f : D.polyRing) :
    f ∈ D.primeR z ↔ MvPolynomial.constantCoeff f ∈ z.map (Ideal.Quotient.mk D.P) :=
  genericPrimeR_primeR_mem_iff D z f

theorem genericPrimeR_quotient_equiv (z : Ideal B) :
    Nonempty ((D.polyRing ⧸ D.primeR z) ≃+* (D.A ⧸ z.map (Ideal.Quotient.mk D.P))) := by
  let φ : D.polyRing →+* D.A ⧸ z.map (Ideal.Quotient.mk D.P) :=
    (Ideal.Quotient.mk _).comp MvPolynomial.constantCoeff
  have hsurj : Function.Surjective φ := fun a => by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact ⟨MvPolynomial.C a, by simp [φ]⟩
  have hker : RingHom.ker φ = D.primeR z := by
    ext f
    rw [RingHom.mem_ker, genericPrimeR_primeR_mem_iff]
    exact Ideal.Quotient.eq_zero_iff_mem
  exact ⟨(Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)⟩

end GenericData

end Descent

end LargeCharacteristic.Excellent

end
