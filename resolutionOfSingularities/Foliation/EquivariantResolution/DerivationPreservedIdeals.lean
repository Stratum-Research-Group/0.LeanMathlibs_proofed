import Foliation.EquivariantResolution.IdealPreservationStatements

universe u v w

namespace Foliation.EquivariantResolution

open Hironaka

section Helpers

variable {k : Type*} [CommRing k] {S : Type*} [CommRing S] [Algebra k S] (θ : Derivation k S S)

theorem derivationPreservesIdeal_span {G : Set S} (h : ∀ g ∈ G, θ g ∈ Ideal.span G) : DerivationPreservesIdeal θ (Ideal.span G) :=
  fun _ hx => deriv_mem_of_mem_span θ le_rfl h hx

theorem derivationPreservesIdeal_top : DerivationPreservesIdeal θ (⊤ : Ideal S) := fun _ _ => Submodule.mem_top

theorem derivationPreservesIdeal_bot : DerivationPreservesIdeal θ (⊥ : Ideal S) := by
  intro a ha
  rw [Ideal.mem_bot] at ha
  subst ha
  simp

theorem derivationPreservesIdeal_sup {I J : Ideal S} (hI : DerivationPreservesIdeal θ I) (hJ : DerivationPreservesIdeal θ J) : DerivationPreservesIdeal θ (I ⊔ J) := by
  intro a ha
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.mp ha
  rw [map_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (hI y hy)) (Submodule.mem_sup_right (hJ z hz))

theorem derivationPreservesIdeal_inf {I J : Ideal S} (hI : DerivationPreservesIdeal θ I) (hJ : DerivationPreservesIdeal θ J) : DerivationPreservesIdeal θ (I ⊓ J) :=
  fun a ha => ⟨hI a ha.1, hJ a ha.2⟩

theorem derivationPreservesIdeal_mul {I J : Ideal S} (hI : DerivationPreservesIdeal θ I) (hJ : DerivationPreservesIdeal θ J) : DerivationPreservesIdeal θ (I * J) := by
  intro x hx
  refine Submodule.mul_induction_on hx ?_ ?_
  · intro a ha b hb
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    refine Submodule.add_mem _ ?_ ?_
    · exact Ideal.mul_mem_mul ha (hJ b hb)
    · rw [mul_comm b]
      exact Ideal.mul_mem_mul (hI a ha) hb
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb

theorem derivationPreservesIdeal_pow {I : Ideal S} (hI : DerivationPreservesIdeal θ I) : ∀ n : ℕ, DerivationPreservesIdeal θ (I ^ n)
  | 0 => by rw [pow_zero, Ideal.one_eq_top]; exact derivationPreservesIdeal_top θ
  | n + 1 => by rw [pow_succ]; exact derivationPreservesIdeal_mul θ (derivationPreservesIdeal_pow hI n) hI

theorem derivationPreservesIdeal_iSup {ι : Sort*} (I : ι → Ideal S) (h : ∀ i, DerivationPreservesIdeal θ (I i)) : DerivationPreservesIdeal θ (⨆ i, I i) := by
  intro x hx
  refine Submodule.iSup_induction I (motive := fun x => θ x ∈ ⨆ i, I i) hx ?_ ?_ ?_
  · intro i a ha
    exact Submodule.mem_iSup_of_mem i (h i a ha)
  · simp
  · intro a b ha hb
    rw [map_add]
    exact Submodule.add_mem _ ha hb

theorem derivationPreservesIdeal_iInf {ι : Sort*} (I : ι → Ideal S) (h : ∀ i, DerivationPreservesIdeal θ (I i)) : DerivationPreservesIdeal θ (⨅ i, I i) := by
  intro x hx
  rw [Submodule.mem_iInf] at hx ⊢
  exact fun i => h i x (hx i)

theorem derivationPreservesIdeal_prod {ι : Type*} (s : Finset ι) (I : ι → Ideal S) (h : ∀ i ∈ s, DerivationPreservesIdeal θ (I i)) :
    DerivationPreservesIdeal θ (∏ i ∈ s, I i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Ideal.one_eq_top]; exact derivationPreservesIdeal_top θ
  | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact derivationPreservesIdeal_mul θ (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem derivationPreservesIdeal_colon {J F : Ideal S} (hJ : DerivationPreservesIdeal θ J) (hF : DerivationPreservesIdeal θ F) :
    DerivationPreservesIdeal θ (J.colon (F : Set S)) := by
  intro a ha
  rw [Submodule.mem_colon] at ha ⊢
  intro f hf
  have h1 : θ (a * f) ∈ J := hJ _ (by simpa [smul_eq_mul] using ha f hf)
  have h2 : a * θ f ∈ J := by simpa [smul_eq_mul] using ha (θ f) (hF f hf)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h1
  have h3 : f * θ a ∈ J := by simpa using J.sub_mem h1 h2
  rw [smul_eq_mul, mul_comm]
  exact h3

theorem derivationPreservesIdeal_derivIdeal {J : Ideal S} (hJ : DerivationPreservesIdeal θ J) : DerivationPreservesIdeal θ (derivIdeal k J) := by
  have hsp : derivIdeal k J =
      Ideal.span ((J : Set S) ∪ {x : S | ∃ D : Derivation k S S, ∃ y ∈ J, D y = x}) := by
    rw [Ideal.span_union, Ideal.span_eq]
    rfl
  rw [hsp]
  refine derivationPreservesIdeal_span θ ?_
  rw [← hsp]
  rintro g (hg | ⟨D, y, hy, rfl⟩)
  · exact derivation_apply_mem_derivIdeal k J θ hg
  · have hc : θ (D y) = ⁅θ, D⁆ y + D (θ y) := by
      rw [Derivation.commutator_apply]; ring
    rw [hc]
    exact Submodule.add_mem _ (derivation_apply_mem_derivIdeal k J _ hy)
      (derivation_apply_mem_derivIdeal k J D (hJ y hy))

theorem derivationPreservesIdeal_derivIdealIter {J : Ideal S} (hJ : DerivationPreservesIdeal θ J) : ∀ r : ℕ, DerivationPreservesIdeal θ (derivIdealIter k r J)
  | 0 => hJ
  | r + 1 => by rw [derivIdealIter_succ]; exact derivationPreservesIdeal_derivIdeal θ (derivationPreservesIdeal_derivIdealIter hJ r)

theorem derivationPreservesIdeal_tuneMonomial {J : Ideal S} (hJ : DerivationPreservesIdeal θ J) (m : ℕ) (c : ℕ → ℕ) :
    DerivationPreservesIdeal θ (tuneMonomial k J m c) := by
  rw [tuneMonomial_def]
  exact derivationPreservesIdeal_prod θ _ _ fun j _ => derivationPreservesIdeal_pow θ (derivationPreservesIdeal_derivIdealIter θ hJ j) _

theorem derivationPreservesIdeal_tunedIdeal {J : Ideal S} (hJ : DerivationPreservesIdeal θ J) (m s : ℕ) :
    DerivationPreservesIdeal θ (tunedIdeal k J m s) := by
  rw [tunedIdeal_def]
  exact derivationPreservesIdeal_iSup θ _ fun c => derivationPreservesIdeal_iSup θ _ fun _ => derivationPreservesIdeal_tuneMonomial θ hJ m c

end Helpers

theorem preservedIdealsLatticeClosed : PreservedIdealsLatticeClosed.{u, v, w} := by
  intro k _ S _ _ θ
  refine ⟨derivationPreservesIdeal_top θ, derivationPreservesIdeal_bot θ, fun I J hI hJ => ⟨derivationPreservesIdeal_sup θ hI hJ, derivationPreservesIdeal_inf θ hI hJ,
    derivationPreservesIdeal_mul θ hI hJ⟩, fun I n hI => derivationPreservesIdeal_pow θ hI n, fun ι I h => derivationPreservesIdeal_iSup θ I h,
    fun ι I h => derivationPreservesIdeal_iInf θ I h, fun ι s I h => derivationPreservesIdeal_prod θ s I h, fun s h => derivationPreservesIdeal_span θ h⟩

theorem colonAndSaturationPreserved : ColonAndSaturationPreserved.{u, v} := by
  intro k _ S _ _ θ J F hJ hF
  exact ⟨derivationPreservesIdeal_colon θ hJ hF, derivationPreservesIdeal_iSup θ _ fun n => derivationPreservesIdeal_colon θ hJ (derivationPreservesIdeal_pow θ hF n)⟩

theorem derivIdealsPreserved : DerivIdealsPreserved.{u, v} := by
  intro k _ S _ _ θ J hJ
  exact ⟨derivationPreservesIdeal_derivIdeal θ hJ, derivationPreservesIdeal_derivIdealIter θ hJ, derivationPreservesIdeal_tuneMonomial θ hJ,
    derivationPreservesIdeal_tunedIdeal θ hJ⟩

theorem exists_not_mem_mul_mem_of_minimalPrimes {S : Type*} [CommRing S] {J P : Ideal S}
    (hJ : J.IsRadical) (hP : P ∈ J.minimalPrimes) {a : S} (ha : a ∈ P) :
    ∃ b ∉ P, a * b ∈ J := by
  by_contra hcon
  push Not at hcon
  have hPp : P.IsPrime := hP.1.1
  let T : Submonoid S := P.primeCompl ⊔ Submonoid.powers a
  have hdis : Disjoint (J : Set S) (T : Set S) := by
    rw [Set.disjoint_left]
    intro x hxJ hxT
    obtain ⟨b, hb, z, ⟨n, rfl⟩, rfl⟩ := Submonoid.mem_sup.mp hxT
    have hbP : b ∉ P := hb
    simp only at hxJ
    rcases n with _ | n
    · rw [pow_zero, mul_one] at hxJ
      exact hbP (hP.1.2 hxJ)
    · apply hcon b hbP
      apply hJ
      refine ⟨n + 1, ?_⟩
      have : (a * b) ^ (n + 1) = b ^ n * (b * a ^ (n + 1)) := by ring
      rw [this]
      exact J.mul_mem_left _ hxJ
  obtain ⟨Q, hQ, hJQ, hQT⟩ := Ideal.exists_le_prime_disjoint J T hdis
  have hQP : Q ≤ P := by
    intro x hx
    by_contra hxP
    have : x ∈ (T : Set S) := Submonoid.mem_sup_left (show x ∈ P.primeCompl from hxP)
    exact Set.disjoint_left.mp hQT hx this
  have hPQ : P ≤ Q := hP.2 ⟨hQ, hJQ⟩ hQP
  have haT : a ∈ (T : Set S) := Submonoid.mem_sup_right (Submonoid.mem_powers a)
  exact Set.disjoint_left.mp hQT (hPQ ha) haT

theorem minimalPrimeOfRadicalPreserved : MinimalPrimeOfRadicalPreserved.{u, v} := by
  intro k _ S _ _ θ J P hJ hP hθ a ha
  have hPp : P.IsPrime := hP.1.1
  obtain ⟨b, hb, hab⟩ := exists_not_mem_mul_mem_of_minimalPrimes hJ hP ha
  have h1 : θ (a * b) ∈ P := hP.1.2 (hθ _ hab)
  rw [Derivation.leibniz] at h1
  simp only [smul_eq_mul] at h1
  have h2 : a * θ b ∈ P := P.mul_mem_right _ ha
  have h3 : b * θ a ∈ P := by simpa using P.sub_mem h1 h2
  exact (hPp.mem_or_mem h3).resolve_left hb

theorem derivationKillsIdempotent : DerivationKillsIdempotent.{u, v} := by
  intro k _ S _ _ θ e he
  have h0 : θ e = 0 := by
    have h1 : θ e = 2 * e * θ e := by
      conv_lhs => rw [← he.eq]
      rw [Derivation.leibniz]; simp only [smul_eq_mul]; ring
    have h2 : e * θ e = 0 := by
      have : e * θ e = 2 * (e * θ e) := by
        calc e * θ e = e * (2 * e * θ e) := by rw [← h1]
          _ = 2 * (e * e) * θ e := by ring
          _ = 2 * (e * θ e) := by rw [he.eq]; ring
      linear_combination -this
    rw [h1, mul_assoc, h2, mul_zero]
  refine ⟨h0, fun a ha => ?_⟩
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.mp ha
  rw [Derivation.leibniz, h0, smul_zero, zero_add, smul_eq_mul]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self e)

theorem derivationPreservesIdeal_map {k : Type*} [CommRing k] {S : Type*} [CommRing S] [Algebra k S] {T : Type*}
    [CommRing T] [Algebra k T] (θ : Derivation k S S) (θ' : Derivation k T T) (f : S →+* T)
    (hf : ∀ s : S, θ' (f s) = f (θ s)) (J : Ideal S) (hJ : DerivationPreservesIdeal θ J) : DerivationPreservesIdeal θ' (J.map f) := by
  rw [Ideal.map]
  refine derivationPreservesIdeal_span θ' ?_
  rintro _ ⟨x, hx, rfl⟩
  rw [hf]
  exact Ideal.subset_span ⟨θ x, hJ x hx, rfl⟩

theorem preservedIdealMapComapOfIntertwining : PreservedIdealMapComapOfIntertwining.{u, v, w} := by
  intro k _ S _ _ T _ _ θ θ' f hf
  refine ⟨derivationPreservesIdeal_map θ θ' f hf, fun J' hJ' a ha => ?_⟩
  rw [Ideal.mem_comap] at ha ⊢
  rw [← hf]
  exact hJ' _ ha

theorem localizationMapPreservesIdealMap : LocalizationMapPreservesIdealMap.{u, v} := by
  intro k _ S _ _ S' _ _ _ _ M _ θ J hJ
  exact derivationPreservesIdeal_map θ _ (algebraMap S S') (fun s => Derivation.localizationMap_algebraMap θ M s) J hJ

section MC

open Hironaka

theorem mul_sup_le_of_mul_le {R : Type*} [CommRing R] (B X Y T : Ideal R)
    (hX : B * X ≤ T) (hY : B * Y ≤ T) : B * (X ⊔ Y) ≤ T := by
  refine Ideal.mul_le.mpr ?_
  intro b hb z hz
  rcases Submodule.mem_sup.mp hz with ⟨x, hx, y, hy, rfl⟩
  rw [mul_add]
  exact Submodule.add_mem T (hX (Ideal.mul_mem_mul hb hx)) (hY (Ideal.mul_mem_mul hb hy))

theorem derivIdeal_one {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] : derivIdeal A (1 : Ideal R) = 1 := by
  rw [Ideal.one_eq_top]
  exact derivIdeal_top A

theorem tuneWeight_eq_add_of_succ (m i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (hne : ∀ j, j ≠ i → d j = c j) (hdi : d i + 1 = c i) :
    tuneWeight m c = tuneWeight m d + (m - i) := by
  have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
  have keyc : tuneWeight m c
      = (m - i) * c i + ∑ j ∈ (Finset.range m).erase i, (m - j) * c j := by
    rw [tuneWeight_def]
    exact (Finset.add_sum_erase (Finset.range m) (fun j => (m - j) * c j) hmem).symm
  have keyd : tuneWeight m d
      = (m - i) * d i + ∑ j ∈ (Finset.range m).erase i, (m - j) * d j := by
    rw [tuneWeight_def]
    exact (Finset.add_sum_erase (Finset.range m) (fun j => (m - j) * d j) hmem).symm
  have h3 : ∑ j ∈ (Finset.range m).erase i, (m - j) * d j
      = ∑ j ∈ (Finset.range m).erase i, (m - j) * c j :=
    Finset.sum_congr rfl fun j hj => by rw [hne j (Finset.ne_of_mem_erase hj)]
  rw [keyc, keyd, h3, ← hdi]
  ring

theorem tuneMonomial_eq_mul_of_succ {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] (J : Ideal R) (m i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (hne : ∀ j, j ≠ i → d j = c j) (hdi : d i = c i + 1) :
    tuneMonomial A J m d = derivIdealIter A i J * tuneMonomial A J m c := by
  have hmem : i ∈ Finset.range m := Finset.mem_range.mpr hi
  have keyd : tuneMonomial A J m d
      = derivIdealIter A i J ^ d i *
        ∏ j ∈ (Finset.range m).erase i, derivIdealIter A j J ^ d j := by
    rw [tuneMonomial_def]
    exact (Finset.mul_prod_erase (Finset.range m) (fun j => derivIdealIter A j J ^ d j) hmem).symm
  have keyc : tuneMonomial A J m c
      = derivIdealIter A i J ^ c i *
        ∏ j ∈ (Finset.range m).erase i, derivIdealIter A j J ^ c j := by
    rw [tuneMonomial_def]
    exact (Finset.mul_prod_erase (Finset.range m) (fun j => derivIdealIter A j J ^ c j) hmem).symm
  have h3 : ∏ j ∈ (Finset.range m).erase i, derivIdealIter A j J ^ d j
      = ∏ j ∈ (Finset.range m).erase i, derivIdealIter A j J ^ c j :=
    Finset.prod_congr rfl fun j hj => by rw [hne j (Finset.ne_of_mem_erase hj)]
  rw [keyd, keyc, h3, hdi, pow_succ]
  simp only [mul_comm, mul_assoc]

theorem derivIdealIter_succ_mul_tuneMonomial_le {A : Type*} [CommRing A] {R : Type*}
    [CommRing R] [Algebra A R] (J : Ideal R) (m s i : ℕ) (hi : i < m) (c d : ℕ → ℕ)
    (hne : ∀ j, j ≠ i → d j = c j) (hdi : d i + 1 = c i) (hc : s + 1 ≤ tuneWeight m c) :
    derivIdealIter A (i + 1) J * tuneMonomial A J m d ≤ tunedIdeal A J m s := by
  have hw : tuneWeight m c = tuneWeight m d + (m - i) :=
    tuneWeight_eq_add_of_succ m i hi c d hne hdi
  rcases Nat.lt_or_ge (i + 1) m with hlt | hge
  · have hmono : tuneMonomial A J m (fun j => if j = i + 1 then d j + 1 else d j)
        = derivIdealIter A (i + 1) J * tuneMonomial A J m d :=
      tuneMonomial_eq_mul_of_succ J m (i + 1) hlt d (fun j => if j = i + 1 then d j + 1 else d j)
        (fun j hj => by simp [hj]) (by simp)
    have hw' : tuneWeight m (fun j => if j = i + 1 then d j + 1 else d j)
        = tuneWeight m d + (m - (i + 1)) :=
      tuneWeight_eq_add_of_succ m (i + 1) hlt (fun j => if j = i + 1 then d j + 1 else d j) d
        (fun j hj => by simp [hj]) (by simp)
    refine le_trans (le_of_eq hmono.symm)
      (tuneMonomial_le_tunedIdeal A J m s (fun j => if j = i + 1 then d j + 1 else d j) ?_)
    omega
  · have hle : derivIdealIter A (i + 1) J * tuneMonomial A J m d ≤ tuneMonomial A J m d :=
      Ideal.mul_le.mpr fun r _ t ht => Ideal.mul_mem_left _ r ht
    refine le_trans hle (tuneMonomial_le_tunedIdeal A J m s d ?_)
    omega

theorem mul_derivIdeal_prod_le {A : Type*} [CommRing A] {R : Type*} [CommRing R]
    [Algebra A R] (J T : Ideal R) (c : ℕ → ℕ) :
    ∀ (n : ℕ) (B : Ideal R),
      B * (∏ j ∈ Finset.range n, derivIdealIter A j J ^ c j) ≤ T →
      (∀ i, i < n → ∀ d : ℕ → ℕ, (∀ j, j ≠ i → d j = c j) → d i + 1 = c i →
        B * (derivIdealIter A (i + 1) J *
          ∏ j ∈ Finset.range n, derivIdealIter A j J ^ d j) ≤ T) →
      B * derivIdeal A (∏ j ∈ Finset.range n, derivIdealIter A j J ^ c j) ≤ T := by
  intro n
  induction n with
  | zero =>
      intro B h1 _
      rw [Finset.range_zero, Finset.prod_empty, derivIdeal_one, mul_one]
      rw [Finset.range_zero, Finset.prod_empty, mul_one] at h1
      exact h1
  | succ n ih =>
      intro B h1 h2
      rw [Finset.prod_range_succ] at h1
      rw [Finset.prod_range_succ]
      refine le_trans (Ideal.mul_mono le_rfl (derivIdeal_mul_le A _ _)) ?_
      refine mul_sup_le_of_mul_le B _ _ T ?_ ?_
      · rcases Nat.eq_zero_or_pos (c n) with h0 | hpos
        · rw [h0, pow_zero, mul_one] at h1
          rw [h0, pow_zero, derivIdeal_one, mul_one]
          exact h1
        · obtain ⟨e, he⟩ : ∃ e, c n = e + 1 := ⟨c n - 1, by omega⟩
          have hq1 : (∏ j ∈ Finset.range n, derivIdealIter A j J ^ (if j = n then e else c j))
              = ∏ j ∈ Finset.range n, derivIdealIter A j J ^ c j :=
            Finset.prod_congr rfl fun j hj => by
              rw [if_neg (Nat.ne_of_lt (Finset.mem_range.mp hj))]
          have hq2 : derivIdealIter A n J ^ (if n = n then e else c n)
              = derivIdealIter A n J ^ e := by simp
          have hprod : (∏ j ∈ Finset.range (n + 1),
                derivIdealIter A j J ^ (if j = n then e else c j))
              = (∏ j ∈ Finset.range n, derivIdealIter A j J ^ c j) *
                derivIdealIter A n J ^ e := by
            rw [Finset.prod_range_succ, hq1, hq2]
          have hd : B * (derivIdealIter A (n + 1) J *
              ((∏ j ∈ Finset.range n, derivIdealIter A j J ^ c j) *
                derivIdealIter A n J ^ e)) ≤ T := by
            rw [← hprod]
            exact h2 n (Nat.lt_succ_self n) (fun j => if j = n then e else c j)
              (fun j hj => by simp [hj]) (by simp [he])
          have hstep : derivIdeal A (derivIdealIter A n J ^ c n)
              ≤ derivIdealIter A n J ^ e * derivIdealIter A (n + 1) J := by
            rw [he, derivIdealIter_succ]
            exact derivIdeal_pow_succ_le A (derivIdealIter A n J) e
          refine le_trans (Ideal.mul_mono le_rfl (Ideal.mul_mono le_rfl hstep)) ?_
          refine le_trans (le_of_eq ?_) hd
          simp only [mul_comm, mul_left_comm, mul_assoc]
      · have heq : B * (derivIdealIter A n J ^ c n *
            derivIdeal A (∏ j ∈ Finset.range n, derivIdealIter A j J ^ c j))
            = (B * derivIdealIter A n J ^ c n) *
              derivIdeal A (∏ j ∈ Finset.range n, derivIdealIter A j J ^ c j) :=
          (mul_assoc _ _ _).symm
        rw [heq]
        refine ih (B * derivIdealIter A n J ^ c n) ?_ ?_
        · refine le_trans (le_of_eq ?_) h1
          simp only [mul_comm, mul_assoc]
        · intro i hi d hne hdi
          have hd := h2 i (Nat.lt_succ_of_lt hi) d hne hdi
          rw [Finset.prod_range_succ, hne n (by omega : n ≠ i)] at hd
          refine le_trans (le_of_eq ?_) hd
          simp only [mul_comm, mul_left_comm, mul_assoc]

theorem derivIdealIter_mul_derivIdeal_tunedIdeal_le (k : Type*) [CommRing k] {S : Type*} [CommRing S] [Algebra k S]
    (J : Ideal S) (m s : ℕ) :
    derivIdealIter k (m - 1) J * derivIdeal k (tunedIdeal k J m s) ≤ tunedIdeal k J m s := by
  rw [tunedIdeal_def k J m s]
  refine le_trans (Ideal.mul_mono_right (derivIdeal_iSup_le k _)) ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun c => ?_
  refine le_trans (Ideal.mul_mono_right (derivIdeal_iSup_le k _)) ?_
  rw [Submodule.mul_iSup]
  refine iSup_le fun hc => ?_
  rw [← tunedIdeal_def, tuneMonomial_def]
  refine mul_derivIdeal_prod_le J _ c m _ ?_ ?_
  · rw [← tuneMonomial_def]
    exact le_trans Ideal.mul_le_right (tuneMonomial_le_tunedIdeal k J m s c hc)
  · intro i hi d hne hdi
    rw [← tuneMonomial_def]
    have hw := tuneWeight_eq_add_of_succ m i hi c d hne hdi
    let d1 : ℕ → ℕ := fun j => if j = m - 1 then d j + 1 else d j
    have h1 : tuneMonomial k J m d1 = derivIdealIter k (m - 1) J * tuneMonomial k J m d :=
      tuneMonomial_eq_mul_of_succ J m (m - 1) (by omega) d d1 (fun j hj => by simp [d1, hj])
        (by simp [d1])
    have hw1 : tuneWeight m d1 = tuneWeight m d + (m - (m - 1)) :=
      tuneWeight_eq_add_of_succ m (m - 1) (by omega) d1 d (fun j hj => by simp [d1, hj])
        (by simp [d1])
    rcases Nat.lt_or_ge (i + 1) m with hlt | hge
    · let d2 : ℕ → ℕ := fun j => if j = i + 1 then d1 j + 1 else d1 j
      have h2 : tuneMonomial k J m d2 = derivIdealIter k (i + 1) J * tuneMonomial k J m d1 :=
        tuneMonomial_eq_mul_of_succ J m (i + 1) hlt d1 d2 (fun j hj => by simp [d2, hj])
          (by simp [d2])
      have hw2 : tuneWeight m d2 = tuneWeight m d1 + (m - (i + 1)) :=
        tuneWeight_eq_add_of_succ m (i + 1) hlt d2 d1 (fun j hj => by simp [d2, hj])
          (by simp [d2])
      have heq : derivIdealIter k (m - 1) J * (derivIdealIter k (i + 1) J * tuneMonomial k J m d)
          = tuneMonomial k J m d2 := by
        rw [h2, h1]; ring
      rw [heq]
      exact tuneMonomial_le_tunedIdeal k J m s d2 (by omega)
    · calc derivIdealIter k (m - 1) J * (derivIdealIter k (i + 1) J * tuneMonomial k J m d)
          ≤ derivIdealIter k (m - 1) J * tuneMonomial k J m d :=
            Ideal.mul_mono_right Ideal.mul_le_right
        _ = tuneMonomial k J m d1 := h1.symm
        _ ≤ tunedIdeal k J m s := tuneMonomial_le_tunedIdeal k J m s d1 (by omega)

theorem maxContactInequality : MaxContactInequality.{u, v} := by
  intro k _ S _ _ J m s
  refine ⟨derivIdealIter_mul_derivIdeal_tunedIdeal_le k J m s, fun a ha d x hx => ?_⟩
  rw [Derivation.smul_apply, smul_eq_mul]
  exact derivIdealIter_mul_derivIdeal_tunedIdeal_le k J m s
    (Ideal.mul_mem_mul ha (derivation_apply_mem_derivIdeal k _ d hx))

end MC

end Foliation.EquivariantResolution
