import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.RegularSystemOfParametersCriteria
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.PartialRegularSystemOfParameters
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
namespace WeightGradingCoaction

open IsLocalRing Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FlatToricModelOfRegularQuotient MvPolynomial

universe u

variable {κ : Type u} [Field κ] {σ : Type} [Finite σ]

theorem exists_ker_eq_sup_span_monomial_isSMulRegular (z : Ideal (MvPolynomial σ κ)) [z.IsPrime]
    {O : Type u} [CommRing O] [IsRegularLocalRing O] {r : ℕ} (x : Fin r → O) (hxm : spanRange x = maximalIdeal O)
    (hdim : ringKrullDim O = r) (α : Fin r → ℕ) (hα : ∃ i, α i ≠ 0) (yO : O) (hyO : yO = ∏ i, x i ^ α i)
    [Algebra κ (O ⧸ Ideal.span {yO})]
    (π : Localization.AtPrime z →ₐ[κ] O ⧸ Ideal.span {yO}) (hπ : Function.Surjective π)
    (ιX : Fin r → σ) (hιX : Function.Injective ιX)
    (hπX : ∀ i, π (algebraMap (MvPolynomial σ κ) (Localization.AtPrime z) (X (ιX i))) = Ideal.Quotient.mk _ (x i))
    {K : ℕ} (S : Fin K → MvPolynomial σ κ)
    (hS : RingHom.ker π.toRingHom = spanRange (fun i => algebraMap (MvPolynomial σ κ) (Localization.AtPrime z) (S i))) :
    ∃ (k : ℕ) (f : Fin k → MvPolynomial σ κ), (∀ j, ∃ i, f j = S i) ∧
      RingHom.ker π.toRingHom = spanRange (fun j => algebraMap (MvPolynomial σ κ) (Localization.AtPrime z) (f j)) ⊔
        Ideal.span {algebraMap (MvPolynomial σ κ) (Localization.AtPrime z) (∏ i, X (ιX i) ^ α i)} ∧
      IsSMulRegular (Localization.AtPrime z ⧸ spanRange (fun j => algebraMap (MvPolynomial σ κ) (Localization.AtPrime z) (f j)))
        (Ideal.Quotient.mk (spanRange (fun j => algebraMap (MvPolynomial σ κ) (Localization.AtPrime z) (f j)))
          (algebraMap (MvPolynomial σ κ) (Localization.AtPrime z) (∏ i, X (ιX i) ^ α i))) := by
  classical
  have hfr : (maximalIdeal O).spanFinrank = r := by
    have := (isRegularLocalRing_iff O).mp inferInstance
    rw [hdim] at this; exact_mod_cast this
  have hpart : IsPartRegularSystemOfParameters x := isPartRegularSystemOfParameters_of_span_eq_maximalIdeal x ∅ (by simpa using hxm) (by simp [hfr])
  set Sp : Finset (Fin r) := Finset.univ.filter fun i => α i ≠ 0 with hSp
  set ι : Fin Sp.card → Fin r := fun j => Sp.orderEmbOfFin rfl j with hι_def
  have hιinj : Function.Injective ι := (Sp.orderEmbOfFin rfl).injective
  have hιS : ∀ j, ι j ∈ Sp := fun j => Sp.orderEmbOfFin_mem rfl j
  have hια : ∀ j, 1 ≤ α (ι j) := fun j => by
    have := hιS j; rw [hSp, Finset.mem_filter] at this; omega
  have hsupp : ∀ i, α i ≠ 0 → ∃ j, ι j = i := by
    intro i hi
    have : i ∈ (Set.range (Sp.orderEmbOfFin rfl)) := by
      rw [Finset.range_orderEmbOfFin]; simp [hSp, hi]
    obtain ⟨j, hj⟩ := this
    exact ⟨j, hj⟩
  have hn : 0 < Sp.card := by
    obtain ⟨i, hi⟩ := hα
    exact Finset.card_pos.mpr ⟨i, by simp [hSp, hi]⟩
  have j0 : Fin Sp.card := ⟨0, hn⟩
  have hx' : IsPartRegularSystemOfParameters (fun j => x (ι j)) := partRegularSystemCompInjective O r Sp.card x ι hιinj hpart
  have hyy' : yO = ∏ j, x (ι j) ^ α (ι j) := hyO.trans (prod_pow_eq_prod_pow_comp_of_injective x α ι hιinj hsupp)
  have hy'm : ∏ j, x (ι j) ^ α (ι j) ∈ maximalIdeal O := by
    obtain ⟨c, hc⟩ := dvd_trans (dvd_pow_self (x (ι j0)) (by have := hια j0; omega))
      (Finset.dvd_prod_of_mem (fun j => x (ι j) ^ α (ι j)) (Finset.mem_univ j0))
    rw [hc]; exact Ideal.mul_mem_right _ _ (hx'.1 j0)
  have hyle : Ideal.span {yO} ≤ maximalIdeal O := by
    rw [Ideal.span_le, Set.singleton_subset_iff, hyy']; exact hy'm
  letI : IsLocalRing (O ⧸ Ideal.span {yO}) := LocalTiltPresentation.isLocalRing_quotient_of_le_maximalIdeal _ hyle
  obtain ⟨Xb, hXbdef⟩ : ∃ Xb : Fin r → Localization.AtPrime z,
      Xb = fun i => algebraMap (MvPolynomial σ κ) (Localization.AtPrime z) (X (ιX i)) := ⟨_, rfl⟩
  have hπXb : ∀ i, π (Xb i) = Ideal.Quotient.mk _ (x i) := fun i => by rw [hXbdef]; exact hπX i
  have hXz : ∀ i, X (ιX i) ∈ z := fun i => by
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime z) z]
    refine mem_maximalIdeal_of_map_mem π.toRingHom ?_
    have := hπXb i
    rw [hXbdef] at this
    show π _ ∈ _
    rw [this]; exact LocalTiltPresentation.mk_mem_maximalIdeal_quotient _ hyle (hpart.1 i)
  have hXB : IsPartRegularSystemOfParameters Xb := by rw [hXbdef]; exact LocalTiltPresentation.isPartRegularSystemOfParameters_X z ιX hιX hXz
  obtain ⟨Sb, hSbdef⟩ : ∃ Sb : Fin K → Localization.AtPrime z,
      Sb = fun i => algebraMap (MvPolynomial σ κ) (Localization.AtPrime z) (S i) := ⟨_, rfl⟩
  rw [← hSbdef] at hS
  have hkerm : RingHom.ker π.toRingHom ≤ maximalIdeal (Localization.AtPrime z) :=
    IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top _)
  have hSker : ∀ i, Sb i ∈ RingHom.ker π.toRingHom := fun i => by rw [hS]; exact Ideal.subset_span ⟨i, rfl⟩
  obtain ⟨k, e, hpartB, hmem⟩ := exists_append_isPartRegularSystemOfParameters Xb hXB Sb (fun i => hkerm (hSker i))
  obtain ⟨fb, hfbdef⟩ : ∃ fb : Fin k → Localization.AtPrime z, fb = Sb ∘ e := ⟨_, rfl⟩
  rw [← hfbdef] at hpartB hmem
  have hmB : spanRange (Fin.append Xb fb) = maximalIdeal (Localization.AtPrime z) := by
    refine eq_maximalIdeal_of_le_sup_sq _ (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hpartB.1 i)) fun b hb => ?_
    have hπb := map_mem_maximalIdeal_of_surjective π.toRingHom hπ hb
    obtain ⟨o, ho⟩ := Ideal.Quotient.mk_surjective (π b)
    have hom : o ∈ maximalIdeal O := mem_maximalIdeal_of_map_mem (Ideal.Quotient.mk _) (by rw [ho]; exact hπb)
    rw [← hxm] at hom
    obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp hom
    choose d hd using fun i => hπ (Ideal.Quotient.mk (Ideal.span {yO}) (c i))
    have hdiff : b - ∑ i, d i * Xb i ∈ RingHom.ker π.toRingHom := by
      rw [RingHom.mem_ker]
      show π (b - ∑ i, d i * Xb i) = 0
      rw [map_sub, map_sum, ← ho, ← hc, map_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, hd, hπXb]
    have hXin : ∑ i, d i * Xb i ∈ spanRange (Fin.append Xb fb) :=
      Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨Fin.castAdd k i, by simp⟩)
    have hkle : RingHom.ker π.toRingHom ≤ spanRange (Fin.append Xb fb) ⊔ maximalIdeal _ ^ 2 := by
      rw [hS, spanRange, Ideal.span_le]; rintro _ ⟨i, rfl⟩; exact hmem i
    have : b = (b - ∑ i, d i * Xb i) + ∑ i, d i * Xb i := by ring
    rw [this]; exact Ideal.add_mem _ (hkle hdiff) (Ideal.mem_sup_left hXin)
  have hpf : IsPartRegularSystemOfParameters (Fin.append fb Xb) := isPartRegularSystemOfParameters_append_comm _ _ hpartB
  have hfpart : IsPartRegularSystemOfParameters fb := isPartRegularSystemOfParameters_of_append_left fb Xb hpf
  obtain ⟨hGreg, hGdim⟩ := regularQuotientOfPartRegularSystem (Localization.AtPrime z) k fb hfpart
  letI : IsRegularLocalRing (Localization.AtPrime z ⧸ spanRange fb) := hGreg
  have hXG : IsPartRegularSystemOfParameters (fun i => Ideal.Quotient.mk (spanRange fb) (Xb i)) :=
    partRegularSystemQuotientOfAppend (Localization.AtPrime z) k r fb Xb hpf
  have hfker : spanRange fb ≤ RingHom.ker π.toRingHom :=
    Ideal.span_le.mpr (by rintro _ ⟨j, rfl⟩; rw [hfbdef]; exact hSker (e j))
  have hmG : maximalIdeal (Localization.AtPrime z ⧸ spanRange fb) =
      spanRange (fun i => Ideal.Quotient.mk (spanRange fb) (Xb i)) := by
    refine le_antisymm (fun c hc => ?_) (Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hXG.1 i))
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective c
    have hb : b ∈ maximalIdeal _ := mem_maximalIdeal_of_map_mem (Ideal.Quotient.mk _) hc
    rw [← hmB] at hb
    have := Ideal.mem_map_of_mem (Ideal.Quotient.mk (spanRange fb)) hb
    rw [spanRange, Ideal.map_span] at this
    refine (Ideal.span_le.mpr ?_) this
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    induction i using Fin.addCases with
    | left j => simp only [Fin.append_left]; exact Ideal.subset_span ⟨j, rfl⟩
    | right j =>
      simp only [Fin.append_right]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (show fb j ∈ spanRange fb from Ideal.subset_span ⟨j, rfl⟩)]
      exact Ideal.zero_mem _
  have hdimG : ringKrullDim (Localization.AtPrime z ⧸ spanRange fb) ≤ r := by
    have h := ringKrullDim_le_ringKrullDim_quotient_add_card (R := Localization.AtPrime z ⧸ spanRange fb)
      (Finset.univ.image fun i => Ideal.Quotient.mk (spanRange fb) (Xb i)) (by
        rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
        intro c hc
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
        exact hXG.1 i)
    have hsp : Ideal.span ((Finset.univ.image fun i => Ideal.Quotient.mk (spanRange fb) (Xb i) :
        Finset (Localization.AtPrime z ⧸ spanRange fb)) : Set (Localization.AtPrime z ⧸ spanRange fb)) =
        maximalIdeal _ := by
      rw [hmG, Finset.coe_image, Finset.coe_univ, Set.image_univ]
    rw [hsp, ringKrullDim_eq_zero_of_isField ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp
      (maximalIdeal.isMaximal _)), zero_add] at h
    refine h.trans ?_
    have hc : (Finset.univ.image fun i => Ideal.Quotient.mk (spanRange fb) (Xb i)).card ≤ r :=
      Finset.card_image_le.trans (by simp)
    exact_mod_cast hc
  have e1eq : Ideal.span {yO} = Ideal.span {∏ j, x (ι j) ^ α (ι j)} := by rw [hyy']
  letI : IsLocalRing (O ⧸ Ideal.span {∏ j, x (ι j) ^ α (ι j)}) :=
    LocalTiltPresentation.isLocalRing_quotient_of_le_maximalIdeal _ (by rw [← e1eq]; exact hyle)
  letI alg' : Algebra κ (O ⧸ Ideal.span {∏ j, x (ι j) ^ α (ι j)}) :=
    ((Ideal.quotEquivOfEq e1eq).toRingHom.comp (algebraMap κ (O ⧸ Ideal.span {yO}))).toAlgebra
  obtain ⟨πG0, hπG0mk⟩ : ∃ πG0 : (Localization.AtPrime z ⧸ spanRange fb) →+* O ⧸ Ideal.span {yO},
      ∀ b, πG0 (Ideal.Quotient.mk _ b) = π b :=
    ⟨Ideal.Quotient.lift (spanRange fb) π.toRingHom (fun b hb => hfker hb), fun b => Ideal.Quotient.lift_mk _ _ _⟩
  let πG : (Localization.AtPrime z ⧸ spanRange fb) →ₐ[κ] O ⧸ Ideal.span {∏ j, x (ι j) ^ α (ι j)} :=
    { (Ideal.quotEquivOfEq e1eq).toRingHom.comp πG0 with
      commutes' := fun c => by
        show (Ideal.quotEquivOfEq e1eq) (πG0 (algebraMap κ _ c)) = (Ideal.quotEquivOfEq e1eq) (algebraMap κ _ c)
        rw [← Ideal.Quotient.mk_algebraMap, hπG0mk, π.commutes] }
  have hπGmk : ∀ b, πG (Ideal.Quotient.mk _ b) = Ideal.quotEquivOfEq e1eq (π b) := fun b => by
    show (Ideal.quotEquivOfEq e1eq) (πG0 _) = _
    rw [hπG0mk]
  have hπGs : Function.Surjective πG := by
    intro c
    obtain ⟨c0, rfl⟩ := (Ideal.quotEquivOfEq e1eq).surjective c
    obtain ⟨b, rfl⟩ := hπ c0
    exact ⟨_, hπGmk b⟩
  have hXG' : IsPartRegularSystemOfParameters (fun j => Ideal.Quotient.mk (spanRange fb) (Xb (ι j))) :=
    partRegularSystemCompInjective _ r Sp.card _ ι hιinj hXG
  have hπX' : ∀ j, πG (Ideal.Quotient.mk (spanRange fb) (Xb (ι j))) = Ideal.Quotient.mk _ (x (ι j)) := fun j => by
    rw [hπGmk, hπXb]; exact Ideal.quotEquivOfEq_mk _ _
  obtain ⟨k', a, ha0, hker, hregw⟩ := LocalTiltPresentation.exists_ker_eq_sup_span_prod_pow_isSMulRegular (κ := κ) (fun j => x (ι j)) (fun j => α (ι j)) hx' hια hn
    πG hπGs (fun j => Ideal.Quotient.mk (spanRange fb) (Xb (ι j))) hXG' hπX'
  obtain ⟨wG, hwGdef⟩ : ∃ wG : Localization.AtPrime z ⧸ spanRange fb,
      wG = ∏ j, Ideal.Quotient.mk (spanRange fb) (Xb (ι j)) ^ α (ι j) := ⟨_, rfl⟩
  rw [← hwGdef] at hker hregw
  have hamax : spanRange a ≤ maximalIdeal _ := Ideal.span_le.mpr (by
    rintro _ ⟨j, rfl⟩; exact IsLocalRing.le_maximalIdeal (RingHom.ker_ne_top πG.toRingHom) (ha0 j))
  letI : IsLocalRing ((Localization.AtPrime z ⧸ spanRange fb) ⧸ spanRange a) := LocalTiltPresentation.isLocalRing_quotient_of_le_maximalIdeal _ hamax
  have hwGm : wG ∈ maximalIdeal _ := by
    rw [hwGdef]
    obtain ⟨c, hc⟩ := dvd_trans (dvd_pow_self (Ideal.Quotient.mk (spanRange fb) (Xb (ι j0))) (by have := hια j0; omega))
      (Finset.dvd_prod_of_mem (fun j => Ideal.Quotient.mk (spanRange fb) (Xb (ι j)) ^ α (ι j)) (Finset.mem_univ j0))
    rw [hc]; exact Ideal.mul_mem_right _ _ (hXG'.1 j0)
  have d1 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hregw (LocalTiltPresentation.mk_mem_maximalIdeal_quotient _ hamax hwGm)
  have hmapw : Ideal.span {Ideal.Quotient.mk (spanRange a) wG} = (Ideal.span {wG}).map (Ideal.Quotient.mk (spanRange a)) := by
    rw [Ideal.map_span, Set.image_singleton]
  let E : (((Localization.AtPrime z ⧸ spanRange fb) ⧸ spanRange a) ⧸ Ideal.span {Ideal.Quotient.mk (spanRange a) wG}) ≃+*
      O ⧸ Ideal.span {∏ j, x (ι j) ^ α (ι j)} :=
    ((Ideal.quotEquivOfEq hmapw).trans (DoubleQuot.quotQuotEquivQuotSup (spanRange a) (Ideal.span {wG}))).trans
      ((Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective (f := πG.toRingHom) hπGs))
  have hy'0 : ∏ j, x (ι j) ^ α (ι j) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ne_zero_of_isPartRegularSystemOfParameters hx' j)
  have d2 := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim (R := O)
    (fun a b h => mul_left_cancel₀ hy'0 (by simpa only [smul_eq_mul] using h)) hy'm
  have hG'dim : ringKrullDim ((Localization.AtPrime z ⧸ spanRange fb) ⧸ spanRange a) = r := by
    rw [← d1, ringKrullDim_eq_of_ringEquiv E, d2, hdim]
  have ha : ∀ j, a j = 0 := by
    intro j
    by_contra hj
    have hnz : a j ∈ nonZeroDivisors (Localization.AtPrime z ⧸ spanRange fb) := mem_nonZeroDivisors_of_ne_zero hj
    have h1 := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hnz
    have hle : Ideal.span {a j} ≤ spanRange a := Ideal.span_le.mpr (by
      rintro _ hb; rw [Set.mem_singleton_iff] at hb; rw [hb]; exact Ideal.subset_span ⟨j, rfl⟩)
    have h2 := ringKrullDim_le_of_surjective (Ideal.Quotient.factor hle) (Ideal.Quotient.factor_surjective hle)
    rw [hG'dim] at h2
    have h3 : ((r : ℕ) : WithBot ℕ∞) + 1 ≤ r :=
      calc ((r : ℕ) : WithBot ℕ∞) + 1 ≤ ringKrullDim ((Localization.AtPrime z ⧸ spanRange fb) ⧸ Ideal.span {a j}) + 1 := by
            gcongr
        _ ≤ r := h1.trans hdimG
    have h4 : ((r + 1 : ℕ) : WithBot ℕ∞) ≤ r := by exact_mod_cast h3
    have h5 : r + 1 ≤ r := by exact_mod_cast h4
    omega
  have habot : spanRange a = ⊥ := by
    show Ideal.span (Set.range a) = ⊥
    rw [Ideal.span_eq_bot]; rintro _ ⟨j, rfl⟩; exact ha j
  rw [habot, bot_sup_eq] at hker
  have hprodX : (∏ i, X (ιX i) ^ α i : MvPolynomial σ κ) = ∏ j, X (ιX (ι j)) ^ α (ι j) :=
    prod_pow_eq_prod_pow_comp_of_injective (fun i => X (ιX i)) α ι hιinj hsupp
  have hmkw : Ideal.Quotient.mk (spanRange fb)
      (algebraMap (MvPolynomial σ κ) (Localization.AtPrime z) (∏ i, X (ιX i) ^ α i)) = wG := by
    rw [hwGdef, hprodX, map_prod, map_prod, hXbdef]
    simp only [map_pow]
  have hkerG : ∀ b, b ∈ RingHom.ker π.toRingHom ↔
      Ideal.Quotient.mk (spanRange fb) b ∈ RingHom.ker πG.toRingHom := fun b => by
    rw [RingHom.mem_ker, RingHom.mem_ker]
    show π b = 0 ↔ πG (Ideal.Quotient.mk _ b) = 0
    rw [hπGmk, map_eq_zero_iff _ (Ideal.quotEquivOfEq e1eq).injective]
  have hkerB : RingHom.ker π.toRingHom = spanRange fb ⊔
      Ideal.span {algebraMap (MvPolynomial σ κ) (Localization.AtPrime z) (∏ i, X (ιX i) ^ α i)} := by
    ext b
    rw [hkerG, hker, ← hmkw, ← Set.image_singleton, ← Ideal.map_span, ← Ideal.mem_comap,
      Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_comm]
  refine ⟨k, fun j => S (e j), fun j => ⟨e j, rfl⟩, ?_, ?_⟩
  · rw [hkerB, hfbdef, hSbdef]; rfl
  · have hfb' : spanRange (fun j => algebraMap (MvPolynomial σ κ) (Localization.AtPrime z) (S (e j))) = spanRange fb := by
      rw [hfbdef, hSbdef]; rfl
    rw [hfb']
    have hne : Ideal.Quotient.mk (spanRange fb)
        (algebraMap (MvPolynomial σ κ) (Localization.AtPrime z) (∏ i, X (ιX i) ^ α i)) ≠ 0 := by
      rw [hmkw, hwGdef]
      exact Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (ne_zero_of_isPartRegularSystemOfParameters hXG' j)
    intro u v huv
    exact mul_left_cancel₀ hne (by simpa only [smul_eq_mul] using huv)

end WeightGradingCoaction
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis
