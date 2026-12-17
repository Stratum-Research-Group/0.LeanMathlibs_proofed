import LargeCharacteristic.Mixed.LogStage.FirstStageQuotient
import LargeCharacteristic.Foundations.RegularQuotient
import LargeCharacteristic.Stage.RegularLocalCriteria
import LargeCharacteristic.Foundations.Cohen

noncomputable section

open IsLocalRing

namespace LargeCharacteristic.Mixed

variable {A : Type*} [CommRing A] {r : ℕ}

open FirstStageGraded

private theorem fsr_isLocalization_comap {R S L : Type*} [CommRing R] [CommRing S] [CommRing L]
    [Algebra R L] [Algebra S L] (ι : R →+* S) (hι : Function.Injective ι)
    (hL : algebraMap R L = (algebraMap S L).comp ι) (U : R)
    (hU : ∀ s : S, ∃ N : ℕ, ∃ a : R, ι a = s * ι U ^ N)
    (Q : Ideal S) [Q.IsPrime] (hUQ : ι U ∉ Q) [IsLocalization.AtPrime L Q] :
    IsLocalization (Q.comap ι).primeCompl L := by
  have hpow : ∀ (s : S) (N : ℕ), s ∉ Q → s * ι U ^ N ∉ Q := fun s N hs h =>
    (Ideal.IsPrime.mem_or_mem ‹_› h).elim hs fun h' => hUQ (Ideal.IsPrime.mem_of_pow_mem ‹_› _ h')
  exact
  { map_units := fun ⟨s, hs⟩ => by
      rw [hL]
      exact IsLocalization.map_units L (⟨ι s, hs⟩ : Q.primeCompl)
    surj := fun x => by
      obtain ⟨⟨b, t⟩, h⟩ := IsLocalization.surj Q.primeCompl x
      obtain ⟨N1, a1, ha1⟩ := hU b
      obtain ⟨N2, a2, ha2⟩ := hU t
      have ht : a2 * U ^ N1 ∈ (Q.comap ι).primeCompl := by
        change ι (a2 * U ^ N1) ∉ Q
        rw [map_mul, ha2, map_pow, mul_assoc, ← pow_add]
        exact hpow _ _ t.2
      refine ⟨⟨a1 * U ^ N2, ⟨_, ht⟩⟩, ?_⟩
      simp only [hL, RingHom.comp_apply, map_mul, map_pow, ha1, ha2]
      rw [← h]
      ring
    exists_of_eq := fun {x y} h => by
      rw [hL] at h
      obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := Q.primeCompl) h
      obtain ⟨N, a, ha⟩ := hU c
      have hmem : a ∈ (Q.comap ι).primeCompl := by
        change ι a ∉ Q
        rw [ha]
        exact hpow _ _ c.2
      refine ⟨⟨a, hmem⟩, hι ?_⟩
      simp only [map_mul, ha]
      rw [mul_right_comm, hc, mul_right_comm] }

private theorem fsr_height_map_mk (R : Type*) [CommRing R] [IsLocalRing R] (I : Ideal R)
    (hI : I ≤ maximalIdeal R) :
    (((maximalIdeal R).map (Ideal.Quotient.mk I)).height : WithBot ℕ∞) = ringKrullDim (R ⧸ I) := by
  have hIt : I ≠ ⊤ := ne_top_of_le_ne_top (maximalIdeal.isMaximal R).ne_top hI
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hIt
  have : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  rw [IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective,
    IsLocalRing.maximalIdeal_height_eq_ringKrullDim]

private theorem fsr_chart_rel (T : Finset (Fin r)) (z : Fin r → A) (j : Fin r) :
    algebraMap A (firstStageChart T z) (z j) =
      firstStageChartV T z j * firstStageChartTau T z j ^ 2 := by
  apply Subtype.ext
  simp only [Subalgebra.coe_algebraMap, Subalgebra.coe_mul, Subalgebra.coe_pow, firstStageChartV,
    firstStageChartTau, Laurent.tau, Laurent.monomial, AddMonoidAlgebra.single_pow,
    AddMonoidAlgebra.single_mul_single, one_pow, mul_one]
  have h0 : (Pi.single j (-2) + 2 • Pi.single j 1 : Fin r → ℤ) = 0 := by
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, Pi.zero_apply]
    split_ifs <;> norm_num
  rw [h0, Algebra.algebraMap_eq_smul_one, AddMonoidAlgebra.one_def, AddMonoidAlgebra.smul_single',
    mul_one]

private def fsrU (T : Finset (Fin r)) (z : Fin r → A) : fsrPoly T z :=
  ∏ i ∈ Tᶜ, ⟨Laurent.tau i, fsrPoly_tau_mem T z i⟩

private theorem fsrU_pow_coe (T : Finset (Fin r)) (z : Fin r → A) (N : ℕ) :
    ((fsrU T z ^ N : fsrPoly T z) : Laurent A r) =
      Laurent.monomial (fun i => if i ∈ T then 0 else (N : ℤ)) 1 := by
  classical
  simp only [fsrU, SubmonoidClass.coe_pow, SubmonoidClass.coe_finsetProd, Laurent.tau,
    Laurent.monomial, AddMonoidAlgebra.prod_single, AddMonoidAlgebra.single_pow,
    Finset.prod_const_one, one_pow]
  congr 1
  ext i
  by_cases hi : i ∈ T <;> simp [Finset.sum_apply, Pi.single_apply, hi]

private theorem fsr_shift_mem (T : Finset (Fin r)) (z : Fin r → A) {x : Laurent A r}
    (hx : x ∈ firstStageChart T z) :
    ∃ N : ℕ, x * Laurent.monomial (fun i => if i ∈ T then 0 else (N : ℤ)) 1 ∈ fsrPoly T z := by
  classical
  have hxa := chart_le_fsrAll T z hx
  refine ⟨∑ l ∈ x.coeff.support, ∑ i, (l i).natAbs, fun m => ?_⟩
  set N := ∑ l ∈ x.coeff.support, ∑ i, (l i).natAbs with hN
  set s : Fin r → ℤ := fun i => if i ∈ T then 0 else (N : ℤ) with hs
  rw [Laurent.monomial, AddMonoidAlgebra.coeff_mul_single_apply, mul_one]
  have hg : fsrG T z (m - s) = fsrG T z m :=
    Finset.prod_congr rfl fun j hj => by simp [s, hj]
  change x.coeff (m - s) ∈ fsrJ T z m
  unfold fsrJ
  split_ifs with hp
  · rw [← hg]
    exact hxa (m - s)
  · simp only [fsrPos, not_forall] at hp
    obtain ⟨i, hi, hmi⟩ := hp
    have h0 : x.coeff (m - s) = 0 := by
      by_contra hne
      have hmem : m - s ∈ x.coeff.support := Finsupp.mem_support_iff.mpr hne
      have h1 : ((m - s) i).natAbs ≤ N :=
        (Finset.single_le_sum (f := fun i => ((m - s) i).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)).trans
          (Finset.single_le_sum (f := fun l : Fin r → ℤ => ∑ i, (l i).natAbs)
            (fun _ _ => Nat.zero_le _) hmem)
      have h2 : (m - s) i = m i - N := by simp [s, hi]
      omega
    rw [h0]
    exact Ideal.zero_mem _

private theorem fsrU_isUnit (T : Finset (Fin r)) (z : Fin r → A) :
    IsUnit (Subalgebra.inclusion (fsrPoly_le_chart T z) (fsrU T z)) := by
  classical
  rw [fsrU, map_prod]
  refine Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb) isUnit_one fun i hi => ?_
  have hi' : i ∉ T := Finset.mem_compl.mp hi
  refine isUnit_iff_exists_inv.mpr ⟨⟨Laurent.monomial (-(Pi.single i 1 : Fin r → ℤ)) 1,
    Algebra.subset_adjoin (Or.inr ⟨i, by simpa using hi', rfl⟩)⟩, ?_⟩
  apply Subtype.ext
  simp [Laurent.tau, Laurent.monomial, AddMonoidAlgebra.one_def]

private theorem fsr_shift (T : Finset (Fin r)) (z : Fin r → A) (s : firstStageChart T z) :
    ∃ N : ℕ, ∃ a : fsrPoly T z, Subalgebra.inclusion (fsrPoly_le_chart T z) a =
      s * Subalgebra.inclusion (fsrPoly_le_chart T z) (fsrU T z) ^ N := by
  obtain ⟨N, hN⟩ := fsr_shift_mem T z s.2
  refine ⟨N, ⟨_, hN⟩, Subtype.ext ?_⟩
  rw [← map_pow]
  simp only [Subalgebra.coe_inclusion, Subalgebra.coe_mul]
  rw [fsrU_pow_coe]

private theorem fsr_count {A O Ab E : Type*} [CommRing A] [CommRing O] [CommRing Ab] [CommRing E]
    [IsLocalRing A] [IsNoetherianRing A] [IsLocalRing O] [IsNoetherianRing O] [IsLocalRing Ab] [IsNoetherianRing Ab]
    [IsRegularLocalRing E] [Algebra A O] [Module.Flat A O] [Algebra Ab E]
    (hO : (maximalIdeal O).comap (algebraMap A O) = maximalIdeal A)
    (hE : (maximalIdeal E).comap (algebraMap Ab E) = maximalIdeal Ab)
    (Φ : O →+* E) (hΦ : Function.Surjective Φ) (mk : A →+* Ab)
    (hcomm : ∀ a, Φ (algebraMap A O a) = algebraMap Ab E (mk a))
    (hmkm : ∀ a ∈ maximalIdeal A, mk a ∈ maximalIdeal Ab)
    {s : ℕ} (hdim : ringKrullDim Ab + (s : WithBot ℕ∞) = ringKrullDim A)
    (τ : Fin s → O) (hτ : ∀ i, τ i ∈ maximalIdeal O)
    (hker : RingHom.ker Φ ≤ Ideal.span (Set.range τ)) :
    IsRegularLocalRing O ∧
      ∀ a : Fin s → O, ∑ i, a i * τ i ∈ maximalIdeal O ^ 2 → ∀ i, a i ∈ maximalIdeal O := by
  classical

  obtain ⟨sE, hcard, hspanE⟩ :=
    (IsNoetherian.noetherian (maximalIdeal E)).exists_span_finset_card_eq_spanFinrank
  set e' := sE.card with he'
  let y' : Fin e' → E := fun i => (sE.equivFin.symm i : E)
  have hrange : Set.range y' = (sE : Set E) := by
    ext x
    constructor
    · rintro ⟨i, rfl⟩
      exact (sE.equivFin.symm i).2
    · intro hx
      exact ⟨sE.equivFin ⟨x, hx⟩, by simp [y']⟩
  have hy'span : Ideal.span (Set.range y') = maximalIdeal E := by
    rw [hrange]
    exact hspanE
  let y : Fin e' → O := fun i => (hΦ (y' i)).choose
  have hy : ∀ i, Φ (y i) = y' i := fun i => (hΦ (y' i)).choose_spec
  let w : Fin (s + e') → O := Fin.append τ y
  have hτspan : Ideal.span (Set.range τ) ≤ maximalIdeal O :=
    Ideal.span_le.mpr (Set.range_subset_iff.mpr hτ)
  have hymem : ∀ i, y i ∈ maximalIdeal O := by
    intro i
    by_contra h
    have hu : IsUnit (y i) := by
      simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using h
    have hu' := hu.map Φ
    rw [hy] at hu'
    have : y' i ∈ maximalIdeal E := by
      rw [← hy'span]
      exact Ideal.subset_span ⟨i, rfl⟩
    exact (IsLocalRing.mem_maximalIdeal _).mp this hu'
  have hΦm : ∀ x ∈ maximalIdeal O, Φ x ∈ maximalIdeal E := by
    intro x hx
    by_contra h
    have hu : IsUnit (Φ x) := by
      simpa [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] using h
    obtain ⟨e, he⟩ := isUnit_iff_exists_inv.mp hu
    obtain ⟨x', rfl⟩ := hΦ e
    have hk : x * x' - 1 ∈ RingHom.ker Φ := by
      rw [RingHom.mem_ker, map_sub, map_mul, he, map_one, sub_self]
    have hm : x * x' - 1 ∈ maximalIdeal O := hτspan (hker hk)
    have hxx : x * x' ∈ maximalIdeal O := Ideal.mul_mem_right _ _ hx
    have : (1 : O) ∈ maximalIdeal O := by
      simpa using Ideal.sub_mem _ hxx hm
    exact (maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).mpr this)
  have hspan : Ideal.span (Set.range w) = maximalIdeal O := by
    apply le_antisymm
    · refine Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i => ?_)
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simpa [w] using hτ i
      · simpa [w] using hymem i
    · intro x hx
      have h1 : Φ x ∈ Submodule.span E (Set.range y') := by
        rw [← Ideal.span, hy'span]
        exact hΦm x hx
      obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun E).mp h1
      let c' : Fin e' → O := fun i => (hΦ (c i)).choose
      have hc' : ∀ i, Φ (c' i) = c i := fun i => (hΦ (c i)).choose_spec
      have hd : x - ∑ i, c' i * y i ∈ RingHom.ker Φ := by
        rw [RingHom.mem_ker, map_sub, map_sum, ← hc]
        simp [hc', hy, smul_eq_mul]
      have hτw : Ideal.span (Set.range τ) ≤ Ideal.span (Set.range w) :=
        Ideal.span_mono (Set.range_subset_iff.mpr fun i => ⟨Fin.castAdd e' i, by simp [w]⟩)
      have hsum : ∑ i, c' i * y i ∈ Ideal.span (Set.range w) :=
        Ideal.sum_mem _ fun i _ =>
          Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨Fin.natAdd s i, by simp [w]⟩)
      have := Ideal.add_mem _ (hτw (hker hd)) hsum
      simpa using this

  have hlies : (maximalIdeal O).LiesOver (maximalIdeal A) := (Ideal.liesOver_iff _ _).mpr hO.symm
  have hliesE : (maximalIdeal E).LiesOver (maximalIdeal Ab) := (Ideal.liesOver_iff _ _).mpr hE.symm
  have h1 := Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown (maximalIdeal A) (maximalIdeal O)
  have h2 := Ideal.height_le_height_add_of_liesOver (maximalIdeal Ab) (maximalIdeal E)
  set I1 := (maximalIdeal A).map (algebraMap A O) with hI1
  set I2 := (maximalIdeal Ab).map (algebraMap Ab E) with hI2
  have hI1m : I1 ≤ maximalIdeal O := Ideal.map_le_iff_le_comap.mpr hO.ge
  have hI2m : I2 ≤ maximalIdeal E := Ideal.map_le_iff_le_comap.mpr hE.ge
  have hle : I1 ≤ I2.comap Φ := by
    rw [hI1, Ideal.map_le_iff_le_comap]
    intro a ha
    simp only [Ideal.mem_comap, hcomm]
    exact Ideal.mem_map_of_mem _ (hmkm a ha)
  have h3 : ringKrullDim (E ⧸ I2) ≤ ringKrullDim (O ⧸ I1) :=
    ringKrullDim_le_of_surjective (Ideal.quotientMap I2 Φ hle) (Ideal.quotientMap_surjective hΦ)
  rw [← fsr_height_map_mk O I1 hI1m, ← fsr_height_map_mk E I2 hI2m] at h3
  have h3' := WithBot.coe_le_coe.mp h3
  have hA := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
  have hAb := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := Ab)
  have hEd := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := E)
  have hOd := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := O)
  have hreg := IsRegularLocalRing.spanFinrank_maximalIdeal (R := E)
  rw [← hcard, ← hEd] at hreg
  have he'E : (e' : ℕ∞) = (maximalIdeal E).height := by exact_mod_cast hreg
  rw [← hA, ← hAb] at hdim
  have hdim' : (maximalIdeal Ab).height + s = (maximalIdeal A).height := by exact_mod_cast hdim
  have key : ((s + e' : ℕ) : ℕ∞) ≤ (maximalIdeal O).height := by
    rw [Nat.cast_add, he'E, h1]
    calc (s : ℕ∞) + (maximalIdeal E).height
        ≤ s + ((maximalIdeal Ab).height +
            ((maximalIdeal E).map (Ideal.Quotient.mk I2)).height) := by gcongr
      _ = ((maximalIdeal Ab).height + s) +
            ((maximalIdeal E).map (Ideal.Quotient.mk I2)).height := by ring
      _ ≤ (maximalIdeal A).height +
            ((maximalIdeal O).map (Ideal.Quotient.mk I1)).height := by
          rw [hdim']
          gcongr
  have hdimO : (((s + e' : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim O := by
    rw [← hOd]
    exact_mod_cast key
  obtain ⟨hOreg, hind⟩ := regularLocalCriteria_of_span_eq w hspan hdimO
  refine ⟨hOreg, fun a ha i => ?_⟩
  have h := hind (Fin.append a 0) (by
    rw [Fin.sum_univ_add]
    simpa [w] using ha) (Fin.castAdd e' i)
  simpa using h

private theorem fsr_range_equivFin {R : Type*} (s : Finset R) :
    Set.range (fun i : Fin s.card => (s.equivFin.symm i : R)) = (s : Set R) := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact (s.equivFin.symm i).2
  · intro hx
    exact ⟨s.equivFin ⟨x, hx⟩, by simp⟩

set_option synthInstance.maxHeartbeats 200000 in

theorem firstStageChart_regular [IsRegularLocalRing A] (T : Finset (Fin r)) (z : Fin r → A)
    (hzm : ∀ j ∈ T, z j ∈ maximalIdeal A)
    (hz : ∀ a : Fin r → A, ∑ j ∈ T, a j * z j ∈ maximalIdeal A ^ 2 → ∀ j ∈ T, a j ∈ maximalIdeal A)
    (Q : Ideal (firstStageChart T z)) [Q.IsPrime]
    (hQ : Q.comap (algebraMap A (firstStageChart T z)) = maximalIdeal A)
    (hv : ∀ j ∈ T, firstStageChartV T z j ∉ Q) :
    IsRegularLocalRing (Localization.AtPrime Q) ∧
      ∀ a : Fin r → Localization.AtPrime Q,
        ∑ j ∈ T, a j * algebraMap (firstStageChart T z) (Localization.AtPrime Q)
            (firstStageChartTau T z j) ∈ maximalIdeal (Localization.AtPrime Q) ^ 2 →
          ∀ j ∈ T, a j ∈ maximalIdeal (Localization.AtPrime Q) := by
  classical
  have : IsDomain A := IsRegularLocalRing.isDomain A

  have hz0 : ∀ j ∈ T, z j ≠ 0 := by
    intro j hj h0
    have h := hz (Pi.single j 1) (by
      rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk]) (fun h => absurd hj h)]
      simp [h0]) j hj
    exact (maximalIdeal.isMaximal A).ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using h))

  have hτQ : ∀ j ∈ T, firstStageChartTau T z j ∈ Q := by
    intro j hj
    have h1 : algebraMap A (firstStageChart T z) (z j) ∈ Q := by
      have : z j ∈ Q.comap (algebraMap A (firstStageChart T z)) := hQ ▸ hzm j hj
      exact this
    rw [fsr_chart_rel] at h1
    exact Ideal.IsPrime.mem_of_pow_mem ‹_› 2
      ((Ideal.IsPrime.mem_or_mem ‹_› h1).resolve_left (hv j hj))

  let ι : (fsrPoly T z) →ₐ[A] (firstStageChart T z) := Subalgebra.inclusion (fsrPoly_le_chart T z)
  set Q0 := Q.comap ι.toRingHom with hQ0
  letI : Algebra (fsrPoly T z) (Localization.AtPrime Q) := ((algebraMap (firstStageChart T z) (Localization.AtPrime Q)).comp ι.toRingHom).toAlgebra
  have hUQ : ι.toRingHom (fsrU T z) ∉ Q := fun h =>
    Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ h (fsrU_isUnit T z))
  have hloc : IsLocalization Q0.primeCompl (Localization.AtPrime Q) :=
    fsr_isLocalization_comap ι.toRingHom (Subalgebra.inclusion_injective _) rfl (fsrU T z)
      (fsr_shift T z) Q hUQ
  have : IsScalarTower A (fsrPoly T z) (Localization.AtPrime Q) := IsScalarTower.of_algebraMap_eq fun a => by
    rw [IsScalarTower.algebraMap_apply A (firstStageChart T z) (Localization.AtPrime Q) a]
    show _ = algebraMap (firstStageChart T z) (Localization.AtPrime Q) (ι (algebraMap A (fsrPoly T z) a))
    rw [ι.commutes]
  have : Module.Free A (fsrPoly T z) := fsrPoly_free hz0
  have : Module.Flat (fsrPoly T z) (Localization.AtPrime Q) := IsLocalization.flat (Localization.AtPrime Q) Q0.primeCompl
  have : Module.Flat A (Localization.AtPrime Q) := Module.Flat.trans A (fsrPoly T z) (Localization.AtPrime Q)

  have hBfg : (firstStageChart T z).FG := Subalgebra.fg_def.mpr ⟨_, by
    refine ((Set.finite_range _).union (Set.finite_range _)).union ((Set.toFinite _).image _), rfl⟩
  have : IsNoetherianRing (firstStageChart T z) := isNoetherianRing_of_fg hBfg

  set I0 : Ideal A := Ideal.span (Set.range fun j : T => z j) with hI0
  have hind0 : ∀ a : T → A, ∑ i, a i * z i ∈ maximalIdeal A ^ 2 → ∀ i, a i ∈ maximalIdeal A := by
    intro a ha i
    have hs : ∑ j ∈ T, (if h : j ∈ T then a ⟨j, h⟩ else 0) * z j = ∑ i : T, a i * z i := by
      rw [← Finset.sum_coe_sort T]
      exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.2]
    have := hz (fun j => if h : j ∈ T then a ⟨j, h⟩ else 0) (by rw [hs]; exact ha) i.1 i.2
    simpa using this
  obtain ⟨hAbreg, hAbdim⟩ :=
    regularQuotient_of_independent (fun j : T => z j) (fun i => hzm i.1 i.2) hind0
  have := hAbreg
  have hI0m : I0 ≤ maximalIdeal A := Ideal.span_le.mpr (Set.range_subset_iff.mpr fun i => hzm i.1 i.2)
  have hmapm : ∀ a : A, Ideal.Quotient.mk I0 a ∈ maximalIdeal (A ⧸ I0) ↔ a ∈ maximalIdeal A := by
    intro a
    rw [← IsLocalRing.map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective,
      ← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_eq_left.mpr hI0m]

  obtain ⟨π, hπs, hπC, hπker⟩ := fsrPoly_exists_quotientMap T z hz0
  have hτPoly : ∀ j ∈ T, (⟨Laurent.tau j, fsrPoly_tau_mem T z j⟩ : (fsrPoly T z)) ∈ Q0 := fun j hj => hτQ j hj
  have hkerQ : RingHom.ker π ≤ Q0 :=
    hπker.trans (Ideal.span_le.mpr (by rintro _ ⟨j, hj, rfl⟩; exact hτPoly j hj))
  set q' := Q0.map π with hq'
  have hq'p : q'.IsPrime := Ideal.map_isPrime_of_surjective hπs hkerQ
  have hcomap : q'.comap π = Q0 := by
    rw [hq', Ideal.comap_map_of_surjective _ hπs, ← RingHom.ker_eq_comap_bot, sup_eq_left.mpr hkerQ]
  have hq'm : q'.comap MvPolynomial.C = maximalIdeal (A ⧸ I0) := by
    ext b
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [Ideal.mem_comap, hmapm, ← hπC a, ← Ideal.mem_comap, hcomap, hQ0, Ideal.mem_comap]
    rw [show ι.toRingHom (algebraMap A (fsrPoly T z) a) = algebraMap A (firstStageChart T z) a from ι.commutes a, ← Ideal.mem_comap, hQ]

  obtain ⟨sAb, hcAb, hsAb⟩ :=
    (IsNoetherian.noetherian (maximalIdeal (A ⧸ I0))).exists_span_finset_card_eq_spanFinrank
  have hEreg := (regularLocalCriteria_localization_mvPolynomial
    (fun i : Fin sAb.card => (sAb.equivFin.symm i : A ⧸ I0))
    (by rw [fsr_range_equivFin]; exact hsAb)
    (by
      rw [hcAb]
      exact le_of_eq (by exact_mod_cast IsRegularLocalRing.spanFinrank_maximalIdeal (R := A ⧸ I0)))
    q' hq'm).1
  have : IsNoetherianRing (Localization.AtPrime Q) :=
    IsLocalization.isNoetherianRing Q.primeCompl _ inferInstance

  have hunits : ∀ y : Q0.primeCompl,
      IsUnit (((algebraMap _ (Localization.AtPrime q')).comp π) y) := by
    intro y
    have hy : π y ∈ q'.primeCompl := fun h => by
      have h' : (y : fsrPoly T z) ∈ q'.comap π := h
      rw [hcomap] at h'
      exact y.2 h'
    exact IsLocalization.map_units (Localization.AtPrime q') (⟨π y, hy⟩ : q'.primeCompl)
  let Φ : Localization.AtPrime Q →+* Localization.AtPrime q' :=
    IsLocalization.lift (M := Q0.primeCompl) (S := Localization.AtPrime Q) hunits
  have hΦ : ∀ p : fsrPoly T z, Φ (algebraMap (fsrPoly T z) (Localization.AtPrime Q) p) =
      algebraMap _ (Localization.AtPrime q') (π p) := fun p => IsLocalization.lift_eq hunits p
  have hΦs : Function.Surjective Φ := by
    intro e
    obtain ⟨⟨p, t⟩, rfl⟩ := IsLocalization.mk'_surjective q'.primeCompl e
    obtain ⟨b, rfl⟩ := hπs p
    obtain ⟨c, hc⟩ := hπs t
    have hcQ : c ∈ Q0.primeCompl := fun h => t.2 (by rw [← hc]; exact Ideal.mem_map_of_mem π h)
    refine ⟨IsLocalization.mk' (Localization.AtPrime Q) b ⟨c, hcQ⟩, ?_⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq, ← hc, ← hΦ c, ← map_mul, IsLocalization.mk'_spec, hΦ]
  have hcomm : ∀ a : A, Φ (algebraMap A (Localization.AtPrime Q) a) =
      algebraMap (A ⧸ I0) (Localization.AtPrime q') (Ideal.Quotient.mk I0 a) := by
    intro a
    rw [IsScalarTower.algebraMap_apply A (fsrPoly T z) (Localization.AtPrime Q), hΦ, hπC,
      IsScalarTower.algebraMap_apply (A ⧸ I0) (MvPolynomial (Fin r) (A ⧸ I0))
        (Localization.AtPrime q'), MvPolynomial.algebraMap_eq]
  have hO : (maximalIdeal (Localization.AtPrime Q)).comap (algebraMap A (Localization.AtPrime Q)) =
      maximalIdeal A := by
    ext a
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply A (firstStageChart T z) (Localization.AtPrime Q),
      IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q, ← Ideal.mem_comap, hQ]
  have hE : (maximalIdeal (Localization.AtPrime q')).comap
      (algebraMap (A ⧸ I0) (Localization.AtPrime q')) = maximalIdeal (A ⧸ I0) := by
    ext b
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply (A ⧸ I0) (MvPolynomial (Fin r) (A ⧸ I0))
        (Localization.AtPrime q'),
      IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime q') q',
      MvPolynomial.algebraMap_eq, ← Ideal.mem_comap, hq'm]
  let τf : Fin T.card → Localization.AtPrime Q := fun i =>
    algebraMap (firstStageChart T z) (Localization.AtPrime Q) (firstStageChartTau T z (T.equivFin.symm i))
  have hτm : ∀ i, τf i ∈ maximalIdeal (Localization.AtPrime Q) := fun i =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime Q) Q _).mpr
      (hτQ _ (T.equivFin.symm i).2)
  have hmapK : (Ideal.span ((fun j => (⟨Laurent.tau j, fsrPoly_tau_mem T z j⟩ : fsrPoly T z)) ''
      (T : Set (Fin r)))).map (algebraMap (fsrPoly T z) (Localization.AtPrime Q)) ≤
        Ideal.span (Set.range τf) := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    refine Ideal.subset_span ⟨T.equivFin ⟨j, hj⟩, ?_⟩
    simp only [τf, Equiv.symm_apply_apply]
    rfl
  have hker : RingHom.ker Φ ≤ Ideal.span (Set.range τf) := by
    intro x hx
    obtain ⟨⟨b, c⟩, rfl⟩ := IsLocalization.mk'_surjective Q0.primeCompl x
    have hx0 : Φ (IsLocalization.mk' (Localization.AtPrime Q) b c) = 0 := hx
    have hgb : algebraMap _ (Localization.AtPrime q') (π b) = 0 := by
      rw [← hΦ, ← IsLocalization.mk'_spec (Localization.AtPrime Q) b c, map_mul, hx0, zero_mul]
    obtain ⟨⟨u, hu⟩, hub⟩ := (IsLocalization.map_eq_zero_iff q'.primeCompl _ (π b)).mp hgb
    obtain ⟨d, rfl⟩ := hπs u
    have hdQ : d ∈ Q0.primeCompl := fun h => hu (by rw [hq']; exact Ideal.mem_map_of_mem π h)
    have hdb : d * b ∈ RingHom.ker π := by
      rw [RingHom.mem_ker, map_mul]
      exact hub
    have hdc : d * c ∈ Q0.primeCompl := (Q0.primeCompl).mul_mem hdQ c.2
    have h1 : IsLocalization.mk' (Localization.AtPrime Q) b c *
        algebraMap (fsrPoly T z) (Localization.AtPrime Q) (d * c) =
          algebraMap (fsrPoly T z) (Localization.AtPrime Q) (d * b) := by
      rw [map_mul, map_mul, mul_left_comm, IsLocalization.mk'_spec]
    rw [← Ideal.mul_unit_mem_iff_mem _ (IsLocalization.map_units (Localization.AtPrime Q)
      (⟨d * c, hdc⟩ : Q0.primeCompl)), h1]
    exact hmapK (Ideal.mem_map_of_mem _ (hπker hdb))
  have hdim : ringKrullDim (A ⧸ I0) + ((T.card : ℕ) : WithBot ℕ∞) = ringKrullDim A := by
    rw [← hAbdim, Fintype.card_coe]
  obtain ⟨hreg, hind⟩ := fsr_count hO hE Φ hΦs (Ideal.Quotient.mk I0) hcomm
    (fun a ha => (hmapm a).mpr ha) hdim τf hτm hker
  refine ⟨hreg, fun a ha j hj => ?_⟩
  have hsum : ∑ i, a (T.equivFin.symm i) * τf i = ∑ j ∈ T, a j *
      algebraMap (firstStageChart T z) (Localization.AtPrime Q) (firstStageChartTau T z j) := by
    rw [← Finset.sum_coe_sort T]
    exact Equiv.sum_comp T.equivFin.symm (fun j : T => a j *
      algebraMap (firstStageChart T z) (Localization.AtPrime Q) (firstStageChartTau T z j))
  have := hind (fun i => a (T.equivFin.symm i)) (by rw [hsum]; exact ha) (T.equivFin ⟨j, hj⟩)
  simpa using this

end LargeCharacteristic.Mixed

end
