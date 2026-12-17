import LargeCharacteristic.Statement

universe u

open CategoryTheory AlgebraicGeometry MvPolynomial IsLocalRing

namespace LargeCharacteristic

namespace CoordinateAxes

variable (k : Type u) [Field k]

abbrev coordRing : Type u :=
  MvPolynomial (Fin 2) k ⧸ Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) k)}

noncomputable abbrev coord (i : Fin 2) : coordRing k :=
  Ideal.Quotient.mk (Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) k)}) (X i)

noncomputable abbrev origin : Ideal (coordRing k) :=
  Ideal.span {coord k 0, coord k 1}

theorem coord_mul_coord : coord k 0 * coord k 1 = 0 := by
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

theorem isRadical_span :
    (Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) k)}).IsRadical := by
  intro f hf
  obtain ⟨n, hn⟩ := (Ideal.mem_radical_iff).1 hf
  rw [Ideal.mem_span_singleton] at hn ⊢
  have h0 : (X 0 : MvPolynomial (Fin 2) k) ∣ f :=
    (X_prime (i := 0)).dvd_of_dvd_pow (dvd_trans (dvd_mul_right _ _) hn)
  have h1 : (X 1 : MvPolynomial (Fin 2) k) ∣ f :=
    (X_prime (i := 1)).dvd_of_dvd_pow (dvd_trans (dvd_mul_left _ _) hn)
  obtain ⟨g, rfl⟩ := h0
  rcases (X_prime (i := 1)).dvd_or_dvd h1 with h | h
  · exfalso
    obtain ⟨c, hc⟩ := h
    have := congrArg (MvPolynomial.eval ![(1 : k), 0]) hc
    simp at this
  · exact mul_dvd_mul_left _ h

instance isReduced : IsReduced (coordRing k) :=
  (Ideal.isRadical_iff_quotient_reduced _).1 (isRadical_span k)

theorem ringKrullDim_le : ringKrullDim (coordRing k) ≤ 1 := by
  have hr : (X 0 * X 1 : MvPolynomial (Fin 2) k) ∈ nonZeroDivisors _ :=
    mem_nonZeroDivisors_of_ne_zero (mul_ne_zero (X_ne_zero _) (X_ne_zero _))
  have h := ringKrullDim_quotient_succ_le_of_nonZeroDivisor hr
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin] at h
  generalize ringKrullDim (coordRing k) = a at h ⊢
  induction a using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe a =>
    induction a using ENat.recTopCoe with
    | top =>
      exfalso
      norm_cast at h
    | coe n =>
      rw [zero_add] at h
      have h' : ((n : ℕ∞) : WithBot ℕ∞) + 1 ≤ ((2 : ℕ∞) : WithBot ℕ∞) := by simpa using h
      rw [← WithBot.coe_one, ← WithBot.coe_add, WithBot.coe_le_coe] at h'
      have h2 : ((n + 1 : ℕ) : ℕ∞) ≤ ((2 : ℕ) : ℕ∞) := by simpa using h'
      have h3 : n ≤ 1 := by have := ENat.natCast_le_natCast.1 h2; omega
      rw [← WithBot.coe_one, WithBot.coe_le_coe]
      exact_mod_cast h3

noncomputable def lift {S : Type*} [CommRing S] [Algebra k S] (a : Fin 2 → S)
    (h : a 0 * a 1 = 0) : coordRing k →ₐ[k] S :=
  Ideal.Quotient.liftₐ _ (aeval a) (by
    intro f hf
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.1 hf
    simp [h])

@[simp]
theorem lift_coord {S : Type*} [CommRing S] [Algebra k S] (a : Fin 2 → S)
    (h : a 0 * a 1 = 0) (i : Fin 2) : lift k a h (coord k i) = a i := by
  show aeval a (X i) = a i
  exact aeval_X a i

noncomputable def ev : coordRing k →ₐ[k] k :=
  lift k 0 (by simp)

theorem mk_origin_eq (r : coordRing k) :
    Ideal.Quotient.mk (origin k) r = Ideal.Quotient.mk (origin k) (algebraMap k _ (ev k r)) := by
  have hext : Ideal.Quotient.mkₐ k (origin k) =
      (Algebra.ofId k (coordRing k ⧸ origin k)).comp (ev k) := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro i
    have hi : coord k i ∈ origin k := by
      fin_cases i
      · exact Ideal.subset_span (by simp)
      · exact Ideal.subset_span (by simp)
    have h2 : ev k (coord k i) = 0 := by simp [ev]
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    rw [show Ideal.Quotient.mk _ (X i) = coord k i from rfl, h2, map_zero,
      Ideal.Quotient.eq_zero_iff_mem.2 hi]
  have := congrArg (fun f => f r) hext
  simpa using this

theorem ev_eq_zero_iff (r : coordRing k) : ev k r = 0 ↔ r ∈ origin k := by
  constructor
  · intro h
    have := mk_origin_eq k r
    rw [h, map_zero, map_zero] at this
    exact Ideal.Quotient.eq_zero_iff_mem.1 this
  · intro h
    have hle : origin k ≤ RingHom.ker (ev k) := by
      rw [Ideal.span_le]
      rintro _ (rfl | rfl) <;> simp [ev]
    exact hle h

theorem origin_eq_ker : origin k = RingHom.ker (ev k) := by
  ext r
  rw [RingHom.mem_ker, ev_eq_zero_iff]

instance origin_isMaximal : (origin k).IsMaximal := by
  rw [origin_eq_ker]
  exact RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap k _ c, by simp⟩

theorem algHom_ext {S : Type*} [CommRing S] [Algebra k S] {f g : coordRing k →ₐ[k] S}
    (h0 : f (coord k 0) = g (coord k 0)) (h1 : f (coord k 1) = g (coord k 1)) : f = g := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro i
  fin_cases i
  · exact h0
  · exact h1

@[simp]
theorem ev_coord (i : Fin 2) : ev k (coord k i) = 0 := by
  simp [ev]

noncomputable def toDualFst : coordRing k →ₐ[k] DualNumber k :=
  lift k ![DualNumber.eps, 0] (by simp)

noncomputable def toDualSnd : coordRing k →ₐ[k] DualNumber k :=
  lift k ![0, DualNumber.eps] (by simp)

theorem toDualFst_coord_zero : toDualFst k (coord k 0) = DualNumber.eps := by
  simp [toDualFst]

theorem toDualFst_coord_one : toDualFst k (coord k 1) = 0 := by
  simp [toDualFst]

theorem toDualSnd_coord_zero : toDualSnd k (coord k 0) = 0 := by
  simp [toDualSnd]

theorem toDualSnd_coord_one : toDualSnd k (coord k 1) = DualNumber.eps := by
  simp [toDualSnd]

theorem fst_toDualFst (r : coordRing k) : (toDualFst k r).fst = ev k r := by
  have h : (TrivSqZeroExt.fstHom k k k).comp (toDualFst k) = ev k := by
    apply algHom_ext
    · rw [AlgHom.comp_apply, toDualFst_coord_zero, ev_coord]
      simp
    · rw [AlgHom.comp_apply, toDualFst_coord_one, ev_coord]
      simp
  exact congrArg (fun f => f r) h

theorem fst_toDualSnd (r : coordRing k) : (toDualSnd k r).fst = ev k r := by
  have h : (TrivSqZeroExt.fstHom k k k).comp (toDualSnd k) = ev k := by
    apply algHom_ext
    · rw [AlgHom.comp_apply, toDualSnd_coord_zero, ev_coord]
      simp
    · rw [AlgHom.comp_apply, toDualSnd_coord_one, ev_coord]
      simp
  exact congrArg (fun f => f r) h

theorem ev_ne_zero_of_mem_primeCompl (s : coordRing k) (hs : s ∈ (origin k).primeCompl) :
    ev k s ≠ 0 :=
  fun h => hs ((ev_eq_zero_iff k s).1 h)

theorem isUnit_of_fst_eq_ev (f : coordRing k →ₐ[k] DualNumber k)
    (hf : ∀ r, (f r).fst = ev k r) (s : (origin k).primeCompl) : IsUnit (f.toRingHom s) := by
  show IsUnit (f s)
  rw [TrivSqZeroExt.isUnit_iff_isUnit_fst, hf]
  exact isUnit_iff_ne_zero.2 (ev_ne_zero_of_mem_primeCompl k s s.2)

variable {k} in

theorem fst_of_mul_eq (A : Type*) [CommRing A] [Algebra (coordRing k) A]
    [IsLocalization.AtPrime A (origin k)] (Φ : A →+* DualNumber k)
    (hΦ : ∀ r, (Φ (algebraMap _ A r)).fst = ev k r) (z : A) (r : coordRing k)
    (s : (origin k).primeCompl)
    (h : z * algebraMap (coordRing k) A s = algebraMap (coordRing k) A r) :
    (Φ z).fst * ev k s = ev k r := by
  have := congrArg (fun w => (Φ w).fst) h
  simp only [map_mul, TrivSqZeroExt.fst_mul, hΦ] at this
  exact this

theorem not_isRegularLocalRing_of_origin (A : Type*) [CommRing A] [Algebra (coordRing k) A]
    [IsLocalization.AtPrime A (origin k)] : ¬ IsRegularLocalRing A := by
  intro hA
  have hloc : IsLocalRing A := IsLocalization.AtPrime.isLocalRing A (origin k)
  let Φ0 : A →+* DualNumber k := IsLocalization.lift (M := (origin k).primeCompl) (S := A)
    (isUnit_of_fst_eq_ev k (toDualFst k) (fst_toDualFst k))
  let Φ1 : A →+* DualNumber k := IsLocalization.lift (M := (origin k).primeCompl) (S := A)
    (isUnit_of_fst_eq_ev k (toDualSnd k) (fst_toDualSnd k))
  have hΦ0 : ∀ r, Φ0 (algebraMap _ A r) = toDualFst k r := fun r => IsLocalization.lift_eq _ r
  have hΦ1 : ∀ r, Φ1 (algebraMap _ A r) = toDualSnd k r := fun r => IsLocalization.lift_eq _ r
  have hΦ0' : ∀ r, (Φ0 (algebraMap _ A r)).fst = ev k r := fun r => by
    rw [hΦ0, fst_toDualFst]
  have hΦ1' : ∀ r, (Φ1 (algebraMap _ A r)).fst = ev k r := fun r => by
    rw [hΦ1, fst_toDualSnd]

  have hsame : ∀ z : A, (Φ0 z).fst = (Φ1 z).fst := by
    intro z
    obtain ⟨⟨r, s⟩, hz⟩ := IsLocalization.surj (origin k).primeCompl z
    have e0 := fst_of_mul_eq A Φ0 hΦ0' z r s hz
    have e1 := fst_of_mul_eq A Φ1 hΦ1' z r s hz
    exact mul_right_cancel₀ (ev_ne_zero_of_mem_primeCompl k s s.2) (e0.trans e1.symm)
  have hmax : ∀ z ∈ maximalIdeal A, (Φ0 z).fst = 0 ∧ (Φ1 z).fst = 0 := by
    intro z hz
    obtain ⟨⟨r, s⟩, hzs⟩ := IsLocalization.surj (origin k).primeCompl z
    have hr : r ∈ origin k := by
      rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff A (origin k) r]
      rw [← hzs]
      exact Ideal.mul_mem_right _ _ hz
    have hr0 : ev k r = 0 := (ev_eq_zero_iff k r).2 hr
    have hs := ev_ne_zero_of_mem_primeCompl k s s.2
    have e0 := fst_of_mul_eq A Φ0 hΦ0' z r s hzs
    have e1 := fst_of_mul_eq A Φ1 hΦ1' z r s hzs
    rw [hr0] at e0 e1
    exact ⟨(mul_eq_zero.1 e0).resolve_right hs, (mul_eq_zero.1 e1).resolve_right hs⟩

  have := hA
  have hdim : ringKrullDim A ≤ 1 := by
    rw [IsLocalization.AtPrime.ringKrullDim_eq_height (origin k) A]
    exact Ideal.height_le_ringKrullDim_of_isPrime.trans (ringKrullDim_le k)
  have hrank : ((maximalIdeal A).spanFinrank : WithBot ℕ∞) ≤ 1 := by
    rw [IsRegularLocalRing.spanFinrank_maximalIdeal]
    exact hdim
  have hle : (maximalIdeal A).spanFinrank ≤ 1 := by exact_mod_cast hrank
  obtain ⟨s, hs, hspan⟩ :=
    Submodule.FG.exists_span_set_encard_eq_spanFinrank (IsNoetherian.noetherian (maximalIdeal A))
  have hs1 : s.encard ≤ 1 := by
    rw [hs]
    exact_mod_cast hle
  obtain ⟨f, hf⟩ : ∃ f : A, maximalIdeal A = Ideal.span {f} := by
    rcases Set.encard_le_one_iff_eq.1 hs1 with rfl | ⟨f, rfl⟩
    · refine ⟨0, ?_⟩
      rw [← hspan, Submodule.span_empty, eq_comm, Ideal.span_singleton_eq_bot]
    · exact ⟨f, hspan.symm⟩
  have hfm : f ∈ maximalIdeal A := hf ▸ Ideal.mem_span_singleton_self f
  have hx : algebraMap _ A (coord k 0) ∈ maximalIdeal A :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A (origin k) _).2
      (Ideal.subset_span (by simp))
  have hy : algebraMap _ A (coord k 1) ∈ maximalIdeal A :=
    (IsLocalization.AtPrime.to_map_mem_maximal_iff A (origin k) _).2
      (Ideal.subset_span (by simp))
  rw [hf] at hx hy
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 hx
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 hy
  obtain ⟨hf0, hf1⟩ := hmax f hfm

  have e0 : (Φ0 a).fst * (Φ0 f).snd = 1 := by
    have := congrArg (fun w => (Φ0 w).snd) ha
    simp only [map_mul, DualNumber.snd_mul, hf0, mul_zero, add_zero] at this
    rw [this, hΦ0, toDualFst_coord_zero]
    exact DualNumber.snd_eps
  have e1 : (Φ1 a).fst * (Φ1 f).snd = 0 := by
    have := congrArg (fun w => (Φ1 w).snd) ha
    simp only [map_mul, DualNumber.snd_mul, hf1, mul_zero, add_zero] at this
    rw [this, hΦ1, toDualSnd_coord_zero]
    rfl
  have e2 : (Φ1 b).fst * (Φ1 f).snd = 1 := by
    have := congrArg (fun w => (Φ1 w).snd) hb
    simp only [map_mul, DualNumber.snd_mul, hf1, mul_zero, add_zero] at this
    rw [this, hΦ1, toDualSnd_coord_one]
    exact DualNumber.snd_eps
  rw [← hsame a] at e1
  have ha0 : (Φ0 a).fst ≠ 0 := left_ne_zero_of_mul_eq_one e0
  have hf1' : (Φ1 f).snd ≠ 0 := right_ne_zero_of_mul_eq_one e2
  exact mul_ne_zero ha0 hf1' e1

theorem exists_coord_notMem (P : Ideal (coordRing k)) [P.IsPrime] (hP : P ≠ origin k) :
    coord k 0 ∉ P ∨ coord k 1 ∉ P := by
  by_contra h
  push Not at h
  have hle : origin k ≤ P := by
    rw [Ideal.span_le]
    rintro _ (rfl | rfl)
    · exact h.1
    · exact h.2
  exact hP ((origin_isMaximal k).eq_of_le (Ideal.IsPrime.ne_top ‹_›) hle).symm

theorem isRegularLocalRing_of_coord_notMem (i j : Fin 2) (hij : i ≠ j)
    (P : Ideal (coordRing k)) [P.IsPrime] (hj : coord k j ∉ P)
    (A : Type*) [CommRing A] [Algebra (coordRing k) A] [IsLocalization.AtPrime A P] :
    IsRegularLocalRing A := by
  have hmul : coord k i * coord k j = 0 := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact coord_mul_coord k
    · rw [mul_comm]
      exact coord_mul_coord k
    · exact absurd rfl hij
  have hl : ∀ l : Fin 2, l = i ∨ l = j := by
    intro l
    fin_cases l <;> fin_cases i <;> fin_cases j <;> simp_all
  have hunit : ∀ r : coordRing k, r ∉ P → IsUnit (algebraMap (coordRing k) A r) :=
    fun r hr => (IsLocalization.AtPrime.isUnit_to_map_iff A P r).2 hr
  have hxi : algebraMap (coordRing k) A (coord k i) = 0 := by
    have := congrArg (algebraMap (coordRing k) A) hmul
    rw [map_mul, map_zero] at this
    exact ((hunit _ hj).mul_left_eq_zero).1 this

  let θ : coordRing k →ₐ[k] Polynomial k := lift k (Pi.single j Polynomial.X) (by
    fin_cases j <;> simp)
  let ι : Polynomial k →ₐ[k] coordRing k := Polynomial.aeval (coord k j)
  have hθj : θ (coord k j) = Polynomial.X := by simp [θ]
  have hθi : θ (coord k i) = 0 := by simp [θ, hij]
  have hθι : ∀ p, θ (ι p) = p := by
    have h : θ.comp ι = AlgHom.id k _ := Polynomial.algHom_ext (by simp [ι, hθj])
    exact fun p => congrArg (fun g => g p) h
  have hιθ : ∀ r, algebraMap (coordRing k) A (ι (θ r)) = algebraMap (coordRing k) A r := by
    have h : (algebraMap (coordRing k) A).comp (ι.comp θ).toRingHom =
        algebraMap (coordRing k) A := by
      apply Ideal.Quotient.ringHom_ext
      apply MvPolynomial.ringHom_ext
      · intro c
        have hc : Ideal.Quotient.mk (Ideal.span {(X 0 * X 1 : MvPolynomial (Fin 2) k)}) (C c) =
            algebraMap k (coordRing k) c := rfl
        simp only [RingHom.comp_apply, hc, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          AlgHom.commutes]
      · intro l
        show algebraMap (coordRing k) A (ι (θ (coord k l))) = algebraMap (coordRing k) A (coord k l)
        rcases hl l with rfl | rfl
        · rw [hθi, map_zero, map_zero, hxi]
        · rw [hθj]
          simp [ι]
    exact fun r => congrArg (fun g => g r) h

  let Q : Ideal (Polynomial k) := P.comap ι
  let _ : Algebra (Polynomial k) A := ((algebraMap (coordRing k) A).comp ι.toRingHom).toAlgebra
  have halg : ∀ p, algebraMap (Polynomial k) A p = algebraMap (coordRing k) A (ι p) :=
    fun p => rfl
  have hkey : ∀ r : coordRing k, r ∉ P → θ r ∈ Q.primeCompl := by
    intro r hr hθ
    have hu := hunit r hr
    rw [← hιθ] at hu
    exact (IsLocalization.AtPrime.isUnit_to_map_iff A P _).1 hu hθ
  have hQ : IsLocalization.AtPrime A Q := by
    refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
    · rintro ⟨q, hq⟩
      rw [halg]
      exact hunit _ hq
    · intro z
      obtain ⟨⟨r, s⟩, hz⟩ := IsLocalization.surj P.primeCompl z
      refine ⟨⟨θ r, ⟨θ s, hkey s s.2⟩⟩, ?_⟩
      simp only [halg, hιθ]
      exact hz
    · intro p q hpq
      rw [halg, halg] at hpq
      obtain ⟨c, hc⟩ := IsLocalization.exists_of_eq (M := P.primeCompl) hpq
      refine ⟨⟨θ c, hkey c c.2⟩, ?_⟩
      have := congrArg θ hc
      simp only [map_mul, hθι] at this
      exact this
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv Q.primeCompl (Localization.AtPrime Q) A).toRingEquiv

theorem isRegularLocalRing_iff (P : Ideal (coordRing k)) [P.IsPrime]
    (A : Type*) [CommRing A] [Algebra (coordRing k) A] [IsLocalization.AtPrime A P] :
    IsRegularLocalRing A ↔ P ≠ origin k := by
  constructor
  · rintro h rfl
    exact not_isRegularLocalRing_of_origin k A h
  · intro hP
    rcases exists_coord_notMem k P hP with h | h
    · exact isRegularLocalRing_of_coord_notMem k 1 0 (by decide) P h A
    · exact isRegularLocalRing_of_coord_notMem k 0 1 (by decide) P h A

noncomputable abbrev toSpec : Spec (CommRingCat.of (coordRing k)) ⟶ Spec (CommRingCat.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (coordRing k)))

theorem resolutionHypotheses : ResolutionHypotheses 1 (toSpec k) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · show IsReduced (Spec (CommRingCat.of (coordRing k)))
    infer_instance
  · infer_instance
  · rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.2 inferInstance
  · infer_instance
  · have h := PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim (R := coordRing k)
    calc topologicalKrullDim (Spec (CommRingCat.of (coordRing k)))
        = ringKrullDim (coordRing k) := h
      _ ≤ 1 := ringKrullDim_le k
      _ = ((1 : ℕ) : WithBot ℕ∞) := by simp

theorem isRegularLocalRing_stalk_iff (x : Spec (CommRingCat.of (coordRing k))) :
    IsRegularLocalRing ((Spec (CommRingCat.of (coordRing k))).presheaf.stalk x) ↔
      x.asIdeal ≠ origin k := by
  let _ : Algebra (coordRing k) ((Spec (CommRingCat.of (coordRing k))).presheaf.stalk x) :=
    StructureSheaf.stalkAlgebra _ x
  have _ : (x.asIdeal : Ideal (coordRing k)).IsPrime := x.isPrime
  have : IsLocalization.AtPrime ((Spec (CommRingCat.of (coordRing k))).presheaf.stalk x)
      x.asIdeal :=
    StructureSheaf.IsLocalization.to_stalk _ x
  exact isRegularLocalRing_iff k x.asIdeal _

theorem mem_singularLocus_iff (x : Spec (CommRingCat.of (coordRing k))) :
    x ∈ singularLocus (Spec (CommRingCat.of (coordRing k))) ↔ x.asIdeal = origin k := by
  rw [LargeCharacteristic.mem_singularLocus_iff, isRegularLocalRing_stalk_iff, not_not]

theorem not_isRegularScheme : ¬ IsRegularScheme (Spec (CommRingCat.of (coordRing k))) := by
  intro h
  let x : Spec (CommRingCat.of (coordRing k)) := (⟨origin k, inferInstance⟩ : PrimeSpectrum _)
  exact (isRegularLocalRing_stalk_iff k x).1 (h x) rfl

end CoordinateAxes

end LargeCharacteristic
