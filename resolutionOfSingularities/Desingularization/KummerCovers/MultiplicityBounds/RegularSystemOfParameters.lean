import Desingularization.KummerCovers.RegularLocalRingDomain
import Desingularization.Statements

open IsLocalRing

universe u
namespace Desingularization.SemistableModelConstruction.ToricModels.KummerCovers

section

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] {n : ℕ} {x : Fin n → R}

theorem span_image_ne_maximalIdeal_of_isRegularSystemOfParameters (hx : Desingularization.IsRegularSystemOfParameters R n x) (i : Fin n) :
    Ideal.span (x '' {j | j ≠ i}) ≠ maximalIdeal R := by
  intro h
  have h1 := ringKrullDim_le_spanFinrank_maximalIdeal R
  rw [← h, ← hx.2] at h1
  have h2 : (Ideal.span (x '' {j | j ≠ i})).spanFinrank ≤ n - 1 := by
    have hs : {j : Fin n | j ≠ i} = ((Finset.univ.erase i : Finset (Fin n)) : Set (Fin n)) := by
      ext; simp
    calc _ ≤ (x '' {j | j ≠ i}).ncard := Submodule.spanFinrank_span_le_ncard_of_finite (Set.toFinite _)
      _ ≤ {j : Fin n | j ≠ i}.ncard := Set.ncard_image_le (Set.toFinite _)
      _ = n - 1 := by
        rw [hs, Set.ncard_coe_finset, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Fintype.card_fin]
  have h3 : n ≤ (Ideal.span (x '' {j | j ≠ i})).spanFinrank := by exact_mod_cast h1
  have : 0 < n := Fin.pos i
  omega

theorem not_mem_span_others_of_isRegularSystemOfParameters (hx : Desingularization.IsRegularSystemOfParameters R n x) {i : Fin n}
    (h : x i ∈ Ideal.span (x '' {j | j ≠ i})) : False := by
  apply Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.span_image_ne_maximalIdeal_of_isRegularSystemOfParameters hx i
  refine le_antisymm ?_ ?_
  · rw [← hx.1]; exact Ideal.span_mono (Set.image_subset_range _ _)
  · rw [← hx.1]
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    by_cases hj : j = i
    · subst hj; exact h
    · exact Ideal.subset_span ⟨j, hj, rfl⟩

theorem ne_zero_of_isRegularSystemOfParameters (hx : Desingularization.IsRegularSystemOfParameters R n x) (i : Fin n) : x i ≠ 0 := by
  intro h0
  exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.not_mem_span_others_of_isRegularSystemOfParameters hx (i := i) (by rw [h0]; exact Ideal.zero_mem _)

theorem not_mem_span_singleton_of_isRegularSystemOfParameters (hx : Desingularization.IsRegularSystemOfParameters R n x) {i j : Fin n} (hij : i ≠ j) :
    x i ∉ Ideal.span {x j} := by
  intro h
  refine Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.not_mem_span_others_of_isRegularSystemOfParameters hx (i := i) ((Ideal.span_mono ?_) h)
  rintro _ rfl
  exact ⟨j, fun h => hij h.symm, rfl⟩

theorem mem_maximalIdeal_of_isRegularSystemOfParameters (hx : Desingularization.IsRegularSystemOfParameters R n x) (i : Fin n) :
    x i ∈ maximalIdeal R := by
  rw [← hx.1]; exact Ideal.subset_span ⟨i, rfl⟩

theorem isPrime_span_singleton_of_isRegularSystemOfParameters (hx : Desingularization.IsRegularSystemOfParameters R n x) (i : Fin n) :
    (Ideal.span {x i}).IsPrime := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := Fin.pos i; omega⟩
  let I : Ideal R := Ideal.span {x i}
  have hxm := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.mem_maximalIdeal_of_isRegularSystemOfParameters hx i
  have hI : I ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (by
    rw [eq_top_iff, ← h]; exact Ideal.span_le.2 (Set.singleton_subset_iff.2 hxm))
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 hI
  have : IsLocalRing (R ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  let g' : Fin m → R ⧸ I := fun k => Ideal.Quotient.mk I (x (i.succAbove k))
  have hg' : Ideal.span (Set.range g') = maximalIdeal (R ⧸ I) := by
    rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective, ← hx.1,
      Ideal.map_span, ← Set.range_comp]
    apply le_antisymm
    · refine Ideal.span_mono ?_
      rintro _ ⟨k, rfl⟩
      exact ⟨i.succAbove k, rfl⟩
    · refine Ideal.span_le.2 ?_
      rintro _ ⟨j, rfl⟩
      by_cases hij : j = i
      · subst hij
        have : Ideal.Quotient.mk I (x j) = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
        simp only [Function.comp_apply, this]
        exact Ideal.zero_mem _
      · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
        exact Ideal.subset_span ⟨k, rfl⟩
  have hd' : (m : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ I) := by
    have h1 := ringKrullDim_le_ringKrullDim_quotSMulTop_succ (R := R) hxm
    rw [Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.smul_top_eq_span_singleton] at h1
    exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.natCast_le_of_succ_le (hx.2.le.trans h1)
  have := isDomain_of_gens m (R ⧸ I) g' hg' hd'
  exact (Ideal.Quotient.isDomain_iff_prime I).1 this

theorem prime_of_isRegularSystemOfParameters (hx : Desingularization.IsRegularSystemOfParameters R n x) (i : Fin n) : Prime (x i) :=
  (Ideal.span_singleton_prime (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ne_zero_of_isRegularSystemOfParameters hx i)).1 (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isPrime_span_singleton_of_isRegularSystemOfParameters hx i)

theorem exists_pow_mul_not_dvd {p z : R} (hp : p ∈ maximalIdeal R) (hz : z ≠ 0) :
    ∃ (b : ℕ) (z' : R), z = p ^ b * z' ∧ ¬ p ∣ z' := by
  classical
  have hI : Ideal.span {p} ≠ ⊤ := fun h => (maximalIdeal.isMaximal R).ne_top (by
    rw [eq_top_iff, ← h]; exact Ideal.span_le.2 (Set.singleton_subset_iff.2 hp))
  have hex : ∃ a, ¬ p ^ (a + 1) ∣ z := by
    by_contra hcon
    push Not at hcon
    apply hz
    have := Ideal.iInf_pow_eq_bot_of_isLocalRing (Ideal.span {p}) hI
    rw [← Ideal.mem_bot, ← this, Ideal.mem_iInf]
    intro a
    rcases a with _ | a
    · simp
    · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]; exact hcon a
  refine ⟨Nat.find hex, ?_⟩
  have hdvd : p ^ Nat.find hex ∣ z := by
    rcases h : Nat.find hex with _ | a
    · simp
    · have := Nat.find_min hex (show a < Nat.find hex by omega)
      push Not at this
      exact this
  obtain ⟨z', hz'⟩ := hdvd
  refine ⟨z', hz', fun hpz => ?_⟩
  obtain ⟨w, hw⟩ := hpz
  exact Nat.find_spec hex ⟨w, hz'.trans (by rw [hw, pow_succ, mul_assoc])⟩

variable [IsDomain R]

theorem isUnit_of_mul_eq_prod_pow_of_not_dvd (hx : Desingularization.IsRegularSystemOfParameters R n x) (J : Finset (Fin n)) :
    ∀ (N : ℕ) (b : Fin n → ℕ) (z t : R), ∑ i, b i = N → (∀ i ∈ J, ¬ x i ∣ z) → (∀ i, i ∉ J → b i = 0) →
      z * t = ∏ i, x i ^ b i → IsUnit z := by
  intro N
  induction N with
  | zero =>
    intro b z t hb _ _ hzt
    have hb0 : ∀ i, b i = 0 := fun i => by
      have := Finset.sum_eq_zero_iff.1 hb i (Finset.mem_univ i); exact this
    simp only [hb0, pow_zero, Finset.prod_const_one] at hzt
    exact isUnit_iff_exists_inv.2 ⟨t, hzt⟩
  | succ N ih =>
    intro b z t hb hz hbJ hzt
    obtain ⟨i, hi⟩ : ∃ i, b i ≠ 0 := by
      by_contra h; push Not at h; simp [h] at hb
    have hiJ : i ∈ J := by by_contra h; exact hi (hbJ i h)
    have hdiv : x i ∣ z * t := by
      rw [hzt, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      exact Dvd.dvd.mul_right (dvd_pow_self _ hi) _
    have ht : x i ∣ t := ((Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.prime_of_isRegularSystemOfParameters hx i).dvd_or_dvd hdiv).resolve_left (hz i hiJ)
    obtain ⟨t', rfl⟩ := ht
    let b' : Fin n → ℕ := Function.update b i (b i - 1)
    refine ih b' z t' ?_ hz (fun k hk => ?_) ?_
    · simp only [b']
      rw [Finset.sum_update_of_mem (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
      have h2 := Finset.add_sum_erase Finset.univ b (Finset.mem_univ i)
      omega
    · simp only [b', Function.update_apply]
      split_ifs with h
      · subst h; exact absurd hk (by simpa using hiJ)
      · exact hbJ k hk
    · apply mul_left_cancel₀ (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ne_zero_of_isRegularSystemOfParameters hx i)
      have hprod : ∏ k, x k ^ b k = x i * ∏ k, x k ^ b' k := by
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), ← Finset.mul_prod_erase _ (fun k => x k ^ b' k)
          (Finset.mem_univ i)]
        have he : ∏ k ∈ Finset.univ.erase i, x k ^ b' k = ∏ k ∈ Finset.univ.erase i, x k ^ b k :=
          Finset.prod_congr rfl fun k hk => by
            simp only [b', Function.update_apply, if_neg (Finset.ne_of_mem_erase hk)]
        rw [he]
        simp only [b', Function.update_self]
        rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
      rw [← hprod, ← hzt]; ring

theorem eq_unit_mul_prod_pow_of_prod_mem_radical (hx : Desingularization.IsRegularSystemOfParameters R n x) (J : Finset (Fin n)) (y : R)
    (hy : ∏ j ∈ J, x j ∈ (Ideal.span {y}).radical) :
    ∃ (a : Fin n → ℕ) (e : Rˣ), (∀ i, i ∉ J → a i = 0) ∧ y = e * ∏ i, x i ^ a i := by
  classical
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_eq_bot.2 rfl, Ideal.radical_eq_sInf] at hy
    have h0 : ∏ j ∈ J, x j ∈ (⊥ : Ideal R) := by
      have := Ideal.mem_sInf.1 hy (⟨bot_le, Ideal.isPrime_bot⟩ : ⊥ ≤ ⊥ ∧ (⊥ : Ideal R).IsPrime)
      exact this
    rw [Ideal.mem_bot, Finset.prod_eq_zero_iff] at h0
    obtain ⟨j, -, hj⟩ := h0
    exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ne_zero_of_isRegularSystemOfParameters hx j hj

  have hstrip : ∀ S : Finset (Fin n), S ⊆ J → ∃ (a : Fin n → ℕ) (z : R),
      (∀ i, i ∉ S → a i = 0) ∧ y = z * ∏ i, x i ^ a i ∧ ∀ i ∈ S, ¬ x i ∣ z := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact fun _ => ⟨0, y, fun _ _ => rfl, by simp, by simp⟩
    | insert k S hk ih =>
      intro hS
      obtain ⟨a, z, ha, hyz, hz⟩ := ih ((Finset.subset_insert _ _).trans hS)
      have hz0 : z ≠ 0 := by rintro rfl; rw [zero_mul] at hyz; exact hy0 hyz
      obtain ⟨b, z', rfl, hz'⟩ := exists_pow_mul_not_dvd (Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.mem_maximalIdeal_of_isRegularSystemOfParameters hx k) hz0
      refine ⟨Function.update a k b, z', fun i hi => ?_, ?_, fun i hi => ?_⟩
      · rw [Function.update_apply, if_neg (fun h : i = k => hi (by rw [h]; exact Finset.mem_insert_self k S))]
        exact ha i (fun h => hi (Finset.mem_insert_of_mem h))
      · rw [hyz, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k),
          ← Finset.mul_prod_erase _ (fun i => x i ^ Function.update a k b i) (Finset.mem_univ k)]
        have he : ∏ i ∈ Finset.univ.erase k, x i ^ Function.update a k b i =
            ∏ i ∈ Finset.univ.erase k, x i ^ a i :=
          Finset.prod_congr rfl fun i hi => by rw [Function.update_apply, if_neg (Finset.ne_of_mem_erase hi)]
        rw [he, Function.update_self, ha k hk, pow_zero]
        ring
      · rcases Finset.mem_insert.1 hi with rfl | hi
        · exact hz'
        · exact fun h => hz i hi (Dvd.dvd.mul_left h _)
  obtain ⟨a, z, ha, hyz, hz⟩ := hstrip J le_rfl

  obtain ⟨N, hN⟩ := hy
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hN
  have hzu : IsUnit z := by
    refine Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isUnit_of_mul_eq_prod_pow_of_not_dvd hx J _ (fun i => if i ∈ J then N else 0) z (t * ∏ i, x i ^ a i) rfl hz
      (fun i hi => if_neg hi) ?_
    have h3 : z * (t * ∏ i, x i ^ a i) = t * y := by rw [hyz]; ring
    rw [h3, ht, ← Finset.prod_pow]
    simp only [pow_ite, pow_zero]
    rw [Finset.prod_ite_mem, Finset.univ_inter]
  exact ⟨a, hzu.unit, ha, by rw [hyz, IsUnit.unit_spec, mul_comm]⟩

end

noncomputable def adicOrder (S : Type*) [CommRing S] [IsLocalRing S] (y : S) : ℕ := by
  classical
  exact if h : ∃ a, y ∉ maximalIdeal S ^ (a + 1) then Nat.find h else 0

theorem adicOrder_eq_of_mem_of_not_mem {S : Type*} [CommRing S] [IsLocalRing S] {y : S} {a : ℕ} (h1 : y ∈ maximalIdeal S ^ a)
    (h2 : y ∉ maximalIdeal S ^ (a + 1)) : adicOrder S y = a := by
  classical
  have h : ∃ a, y ∉ maximalIdeal S ^ (a + 1) := ⟨a, h2⟩
  rw [adicOrder, dif_pos h, Nat.find_eq_iff]
  refine ⟨h2, fun b hb hb' => hb' (Ideal.pow_le_pow_right (by omega) h1)⟩

theorem mem_pow_adicOrder_and_not_mem_pow_succ {S : Type*} [CommRing S] [IsLocalRing S] {y : S} (h : ∃ a, y ∉ maximalIdeal S ^ (a + 1)) :
    y ∈ maximalIdeal S ^ adicOrder S y ∧ y ∉ maximalIdeal S ^ (adicOrder S y + 1) := by
  classical
  rw [adicOrder, dif_pos h]
  refine ⟨?_, Nat.find_spec h⟩
  rcases hk : Nat.find h with _ | k
  · simp
  · have := Nat.find_min h (show k < Nat.find h by omega)
    push Not at this
    exact this

theorem adicOrder_map_ringEquiv {S S' : Type*} [CommRing S] [IsLocalRing S] [CommRing S'] [IsLocalRing S'] (e : S ≃+* S')
    (y : S) : adicOrder S' (e y) = adicOrder S y := by
  classical
  have hm : (maximalIdeal S).map (e : S →+* S') = maximalIdeal S' :=
    map_maximalIdeal_of_surjective (e : S →+* S') e.surjective
  have hpow : ∀ k, (e y ∈ maximalIdeal S' ^ k ↔ y ∈ maximalIdeal S ^ k) := by
    intro k
    rw [← hm, ← Ideal.map_pow]
    exact Ideal.apply_mem_of_equiv_iff
  by_cases h : ∃ a, y ∉ maximalIdeal S ^ (a + 1)
  · obtain ⟨h1, h2⟩ := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.mem_pow_adicOrder_and_not_mem_pow_succ h
    exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.adicOrder_eq_of_mem_of_not_mem ((hpow _).2 h1) (fun h' => h2 ((hpow _).1 h'))
  · have h' : ¬ ∃ a, e y ∉ maximalIdeal S' ^ (a + 1) := by
      rintro ⟨a, ha⟩; exact h ⟨a, fun h'' => ha ((hpow _).2 h'')⟩
    rw [adicOrder, adicOrder, dif_neg h, dif_neg h']

section

variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [IsDomain R] {n : ℕ} {x : Fin n → R}

theorem exists_eq_unit_mul_prod_pow_adicOrder (hx : Desingularization.IsRegularSystemOfParameters R n x) (J : Finset (Fin n)) (y : R)
    (hy : ∏ j ∈ J, x j ∈ (Ideal.span {y}).radical) :
    ∃ (a : Fin n → ℕ) (e : Rˣ), y = e * ∏ i, x i ^ a i ∧ ∀ i, a i ≠ 0 →
      Ideal.span {x i} ∈ (Ideal.span {y}).minimalPrimes ∧
      (letI := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isPrime_span_singleton_of_isRegularSystemOfParameters hx i; adicOrder (Localization.AtPrime (Ideal.span {x i})) (algebraMap R _ y) = a i) := by
  classical
  obtain ⟨a, e, -, hye⟩ := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.eq_unit_mul_prod_pow_of_prod_mem_radical hx J y hy
  refine ⟨a, e, hye, fun i hi => ?_⟩
  have hP := Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.isPrime_span_singleton_of_isRegularSystemOfParameters hx i
  have hyP : y ∈ Ideal.span {x i} := by
    rw [hye, Ideal.mem_span_singleton, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    exact Dvd.dvd.mul_left (Dvd.dvd.mul_right (dvd_pow_self _ hi) _) _
  refine ⟨⟨⟨hP, (Ideal.span_singleton_le_iff_mem _).2 hyP⟩, fun Q hQ hQP => ?_⟩, ?_⟩
  · obtain ⟨hQp, hyQ⟩ := hQ
    have hy' : y ∈ Q := hyQ (Ideal.mem_span_singleton_self y)
    rw [hye] at hy'
    have hprod : ∏ k, x k ^ a k ∈ Q :=
      (hQp.mem_or_mem hy').resolve_left (fun h => hQp.ne_top (Ideal.eq_top_of_isUnit_mem _ h e.isUnit))
    have := hQp
    obtain ⟨k, -, hk⟩ := Ideal.IsPrime.prod_mem_iff.1 hprod
    have hk0 : a k ≠ 0 := fun h0 => hQp.ne_top (by rw [h0, pow_zero] at hk; exact (Ideal.eq_top_iff_one _).2 hk)
    have hxk : x k ∈ Q := hQp.mem_of_pow_mem _ hk
    have hki : k = i := by
      by_contra hki
      exact Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.not_mem_span_singleton_of_isRegularSystemOfParameters hx hki (hQP hxk)
    subst hki
    exact (Ideal.span_singleton_le_iff_mem _).2 hxk
  · let := hP
    set S := Localization.AtPrime (Ideal.span {x i})
    have hle : (Ideal.span {x i}).primeCompl ≤ nonZeroDivisors R :=
      le_nonZeroDivisors_of_noZeroDivisors (fun h => h (Ideal.zero_mem _))
    have : IsDomain S := IsLocalization.isDomain_of_le_nonZeroDivisors (S := S) (M := (Ideal.span {x i}).primeCompl) hle
    have hinj : Function.Injective (algebraMap R S) := IsLocalization.injective S hle
    set t := algebraMap R S (x i)
    have ht0 : t ≠ 0 := fun h => Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.ne_zero_of_isRegularSystemOfParameters hx i (hinj (h.trans (map_zero _).symm))
    have hM : maximalIdeal S = Ideal.span {t} := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (Ideal.span {x i}) S, Ideal.map_span, Set.image_singleton]
    have htM : t ∈ maximalIdeal S := by rw [hM]; exact Ideal.mem_span_singleton_self t

    have hunit : ∀ k, k ≠ i → IsUnit (algebraMap R S (x k)) := fun k hk =>
      IsLocalization.map_units S (⟨x k, Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.not_mem_span_singleton_of_isRegularSystemOfParameters hx hk⟩ : (Ideal.span {x i}).primeCompl)
    set u := algebraMap R S (e : R) * ∏ k ∈ Finset.univ.erase i, algebraMap R S (x k) ^ a k
    have hu : IsUnit u := (e.isUnit.map _).mul (Finset.prod_induction _ IsUnit (fun a b ha hb => ha.mul hb)
      isUnit_one fun k hk => (hunit k (Finset.ne_of_mem_erase hk)).pow _)
    have hy : algebraMap R S y = u * t ^ a i := by
      rw [hye, map_mul, map_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      simp only [map_pow, u, t]
      ring
    apply Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.adicOrder_eq_of_mem_of_not_mem
    · rw [hy, hM, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
      exact Dvd.intro_left u rfl
    · intro h
      rw [hy, hM, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at h
      obtain ⟨c, hc⟩ := h
      have h2 : u = t * c := by
        apply mul_left_cancel₀ (pow_ne_zero (a i) ht0)
        rw [mul_comm, hc]; ring
      have : IsUnit t := isUnit_of_mul_isUnit_left (h2 ▸ hu)
      exact (maximalIdeal.isMaximal S).ne_top (Ideal.eq_top_of_isUnit_mem _ htM this)

end

theorem minimalPrimes_comap_adicOrder_eq {S R : Type u} [CommRing S] [CommRing R] [Algebra S R] (p : Ideal S) [p.IsPrime]
    [IsLocalization.AtPrime R p] (ϖ : S) (Q : Ideal R) [Q.IsPrime]
    (hQ : Q ∈ (Ideal.span {algebraMap S R ϖ}).minimalPrimes) :
    Q.comap (algebraMap S R) ∈ (Ideal.span {ϖ}).minimalPrimes ∧
      adicOrder (Localization.AtPrime Q) (algebraMap R _ (algebraMap S R ϖ)) =
        adicOrder (Localization.AtPrime (Q.comap (algebraMap S R))) (algebraMap S _ ϖ) := by
  have hQp : Q.comap (algebraMap S R) ≤ p := by
    intro z hz
    by_contra hzp
    exact (inferInstance : Q.IsPrime).ne_top
      (Ideal.eq_top_of_isUnit_mem _ hz (IsLocalization.map_units R (⟨z, hzp⟩ : p.primeCompl)))
  refine ⟨⟨⟨Ideal.comap_isPrime _ Q, ?_⟩, fun P hP hPQ => ?_⟩, ?_⟩
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hQ.1.2 (Ideal.mem_span_singleton_self _)
  · obtain ⟨hPp, hϖP⟩ := hP
    have hdisj : Disjoint (p.primeCompl : Set S) P := by
      rw [Set.disjoint_left]
      intro z hz hzP
      exact hz (hQp (hPQ hzP))
    have hPR : (P.map (algebraMap S R)).IsPrime := IsLocalization.isPrime_of_isPrime_disjoint p.primeCompl R P hPp hdisj
    have hcomap : (P.map (algebraMap S R)).comap (algebraMap S R) = P :=
      IsLocalization.under_map_of_isPrime_disjoint p.primeCompl R hPp hdisj
    have h1 : P.map (algebraMap S R) ≤ Q := by
      rw [← IsLocalization.map_under p.primeCompl R Q]; exact Ideal.map_mono hPQ
    have h2 : Ideal.span {algebraMap S R ϖ} ≤ P.map (algebraMap S R) := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      exact Ideal.mem_map_of_mem _ (hϖP (Ideal.mem_span_singleton_self ϖ))
    have := hQ.2 ⟨hPR, h2⟩ h1
    rw [← hcomap]
    exact Ideal.comap_mono this
  · have : IsLocalization.AtPrime (Localization.AtPrime Q) (Q.comap (algebraMap S R)) :=
      IsLocalization.isLocalization_isLocalization_atPrime_isLocalization (M := p.primeCompl)
        (T := Localization.AtPrime Q) Q
    let e := IsLocalization.algEquiv (Q.comap (algebraMap S R)).primeCompl (Localization.AtPrime Q)
      (Localization.AtPrime (Q.comap (algebraMap S R)))
    rw [← IsScalarTower.algebraMap_apply, ← Desingularization.SemistableModelConstruction.ToricModels.KummerCovers.adicOrder_map_ringEquiv e.toRingEquiv]
    congr 1
    exact e.commutes ϖ

end Desingularization.SemistableModelConstruction.ToricModels.KummerCovers
