import Desingularization.MathlibCompat.PolynomialCoefficients
import Mathlib

noncomputable section

universe u

open MvPolynomial

namespace LargeCharacteristic.CharZero

theorem limitLemmaTransfer_isJacobsonRing_int : IsJacobsonRing ℤ := by
  rw [isJacobsonRing_iff_prime_eq]
  intro P hP
  by_cases h0 : P = ⊥
  · subst h0
    refine le_antisymm (fun x hx => ?_) Ideal.le_jacobson
    rw [Ideal.jacobson, Ideal.mem_sInf] at hx
    rw [Ideal.mem_bot]
    by_contra hne
    obtain ⟨q, hle, hq⟩ := Nat.exists_infinite_primes (x.natAbs + 1)
    have hqi : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq
    have hspan : (Ideal.span {(q : ℤ)}).IsPrime :=
      (Ideal.span_singleton_prime (by exact_mod_cast hq.ne_zero)).mpr hqi
    have hmax : (Ideal.span {(q : ℤ)}).IsMaximal :=
      IsPrime.to_maximal_ideal (by
        rw [Ne, Ideal.span_singleton_eq_bot]
        exact_mod_cast hq.ne_zero)
    have hmem : x ∈ Ideal.span {(q : ℤ)} := hx ⟨bot_le, hmax⟩
    rw [Ideal.mem_span_singleton] at hmem
    have h1 : q ∣ x.natAbs := Int.natCast_dvd.mp hmem
    have h2 := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) h1
    omega
  · haveI : P.IsMaximal := IsPrime.to_maximal_ideal h0
    exact Ideal.jacobson_eq_self_of_isMaximal

theorem limitLemmaTransfer_exists_ringHom {R : Type u} [CommRing R] [Algebra ℤ R]
    [Algebra.FiniteType ℤ R]
    {k : Type*} [Field k] [CharZero k] (ρ : R →+* k) {x : R} (hx : ρ x ≠ 0) (p₀ : ℕ) :
    ∃ (p : ℕ) (F : Type u) (_ : Field F) (_ : IsAlgClosed F) (_ : CharP F p), p.Prime ∧ p₀ ≤ p ∧
      ∃ τ : R →+* F, RingHom.ker ρ ≤ RingHom.ker τ ∧ τ x ≠ 0 := by
  classical
  haveI := limitLemmaTransfer_isJacobsonRing_int
  haveI : IsJacobsonRing R := isJacobsonRing_of_finiteType (A := ℤ)
  set y : R := x * ((p₀.factorial : ℕ) : R) with hy
  have hρy : ρ y ≠ 0 := by
    rw [hy, map_mul, map_natCast]
    exact mul_ne_zero hx (by exact_mod_cast (Nat.factorial_pos p₀).ne')
  have hPrime : (RingHom.ker ρ).IsPrime := RingHom.ker_isPrime ρ
  have hjac : (RingHom.ker ρ).jacobson = RingHom.ker ρ :=
    IsJacobsonRing.out inferInstance hPrime.isRadical
  have hyn : y ∉ (RingHom.ker ρ).jacobson := by
    rw [hjac, RingHom.mem_ker]
    exact hρy
  obtain ⟨J, ⟨hJle, hJmax⟩, hyJ⟩ : ∃ J : Ideal R, (RingHom.ker ρ ≤ J ∧ J.IsMaximal) ∧ y ∉ J := by
    by_contra hno
    push_neg at hno
    exact hyn (Ideal.mem_sInf.mpr fun J hJ => hno J hJ)
  letI : Field (R ⧸ J) := Ideal.Quotient.field J
  haveI : Algebra.FiniteType ℤ (R ⧸ J) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℤ J)
      Ideal.Quotient.mk_surjective
  haveI : Algebra.IsIntegral ℤ (R ⧸ J) := by
    have := finite_of_finite_type_of_isJacobsonRing ℤ (R ⧸ J)
    exact Algebra.IsIntegral.of_finite ℤ (R ⧸ J)
  have hkmax : (RingHom.ker (algebraMap ℤ (R ⧸ J))).IsMaximal :=
    Ideal.isMaximal_under_of_isIntegral_of_isMaximal (⊥ : Ideal (R ⧸ J))
  set p := ringChar (R ⧸ J) with hpdef
  haveI hcp : CharP (R ⧸ J) p := ringChar.charP _
  have hp0 : p ≠ 0 := by
    intro hp
    haveI : CharZero (R ⧸ J) := by
      rw [hp] at hcp
      exact CharP.charP_to_charZero (R ⧸ J)
    have hbot : RingHom.ker (algebraMap ℤ (R ⧸ J)) = ⊥ :=
      (RingHom.injective_iff_ker_eq_bot _).mp (algebraMap ℤ (R ⧸ J)).injective_int
    have hle : RingHom.ker (algebraMap ℤ (R ⧸ J)) ≤ Ideal.span {(2 : ℤ)} := by
      rw [hbot]; exact bot_le
    have hne : Ideal.span {(2 : ℤ)} ≠ ⊤ := by
      rw [Ne, Ideal.span_singleton_eq_top]
      decide
    have heq := hkmax.eq_of_le hne hle
    rw [hbot] at heq
    have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := heq ▸ Ideal.mem_span_singleton_self 2
    simp at h2
  have hpp : p.Prime := (CharP.char_is_prime_or_zero (R ⧸ J) p).resolve_right hp0
  have hfac : ((p₀.factorial : ℕ) : R ⧸ J) ≠ 0 := by
    intro h0
    apply hyJ
    rw [← Ideal.Quotient.eq_zero_iff_mem, hy, map_mul, map_natCast, h0, mul_zero]
  have hlt : p₀ < p := by
    by_contra hle
    push_neg at hle
    exact hfac ((CharP.cast_eq_zero_iff (R ⧸ J) p _).mpr ((Nat.Prime.dvd_factorial hpp).mpr hle))
  haveI : CharP (AlgebraicClosure (R ⧸ J)) p :=
    charP_of_injective_algebraMap (algebraMap (R ⧸ J) (AlgebraicClosure (R ⧸ J))).injective p
  refine ⟨p, AlgebraicClosure (R ⧸ J), inferInstance, inferInstance, inferInstance, hpp, hlt.le,
    (algebraMap (R ⧸ J) (AlgebraicClosure (R ⧸ J))).comp (Ideal.Quotient.mk J), ?_, ?_⟩
  · intro a ha
    rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (hJle ha), map_zero]
  · rw [RingHom.comp_apply]
    intro h0
    have hmk : Ideal.Quotient.mk J x = 0 :=
      (algebraMap (R ⧸ J) (AlgebraicClosure (R ⧸ J))).injective (h0.trans (map_zero _).symm)
    rw [Ideal.Quotient.eq_zero_iff_mem] at hmk
    exact hyJ (by rw [hy]; exact J.mul_mem_right _ hmk)

theorem limitLemmaTransfer {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {D : Type}
    [Finite D] (ρ : MvPolynomial D ℤ →+* k) {s : MvPolynomial D ℤ} (hs : ρ s ≠ 0) {Θ : Type}
    [Finite Θ] {V : Θ → Type} [∀ θ, Finite (V θ)]
    (E : ∀ θ, Set (MvPolynomial (V θ) (MvPolynomial D ℤ))) (p₀ : ℕ)
    (h : ∀ (p : ℕ) (F : Type u) [Field F] [IsAlgClosed F] [CharP F p], p.Prime → p₀ ≤ p →
      ∀ ρF : MvPolynomial D ℤ →+* F, RingHom.ker ρ ≤ RingHom.ker ρF → ρF s ≠ 0 →
        ∃ θ, ∃ z : V θ → F, ∀ e ∈ E θ, eval₂ ρF z e = 0) :
    ∃ θ, ∃ z : V θ → k, ∀ e ∈ E θ, eval₂ ρ z e = 0 := by
  classical
  by_contra hno
  push_neg at hno
  have hcert : ∀ θ, (1 : MvPolynomial (V θ) k) ∈
      Submodule.span (MvPolynomial (V θ) k) (MvPolynomial.map ρ '' E θ) := by
    intro θ
    by_contra h1
    have htop : Ideal.span (MvPolynomial.map ρ '' E θ) ≠ ⊤ := fun ht => h1 (by
      change (1 : MvPolynomial (V θ) k) ∈ Ideal.span (MvPolynomial.map ρ '' E θ)
      rw [ht]; exact Submodule.mem_top)
    have hrad : (Ideal.span (MvPolynomial.map ρ '' E θ)).radical ≠ ⊤ := by
      rwa [Ne, Ideal.radical_eq_top]
    rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := k)] at hrad
    obtain ⟨z, hz⟩ :
        (MvPolynomial.zeroLocus k (Ideal.span (MvPolynomial.map ρ '' E θ))).Nonempty := by
      by_contra hem
      rw [Set.not_nonempty_iff_eq_empty] at hem
      apply hrad
      rw [hem, Ideal.eq_top_iff_one, MvPolynomial.mem_vanishingIdeal_iff]
      intro x hx
      exact absurd hx (Set.notMem_empty x)
    obtain ⟨e, he, hne⟩ := hno θ z
    apply hne
    have h2 := hz (MvPolynomial.map ρ e) (Ideal.subset_span ⟨e, he, rfl⟩)
    rwa [MvPolynomial.aeval_def, MvPolynomial.eval₂_map, Algebra.algebraMap_self,
      RingHom.id_comp] at h2
  choose n c g hg using fun θ => Submodule.mem_span_set'.mp (hcert θ)
  have hg' : ∀ θ i, ∃ e ∈ E θ, MvPolynomial.map ρ e = (g θ i : MvPolynomial (V θ) k) :=
    fun θ i => (g θ i).2
  choose e he hge using hg'
  let D' : Type u := ULift.{u} (D ⊕ (Σ θ : Θ, Σ i : Fin (n θ), (c θ i).support))
  let val : D' → k := fun t => Sum.elim (fun d => ρ (X d))
    (fun q => MvPolynomial.coeff q.2.2.1 (c q.1 q.2.1)) t.down
  let ρ' : MvPolynomial D' ℤ →+* k := MvPolynomial.eval₂Hom (Int.castRingHom k) val
  let ι : MvPolynomial D ℤ →+* MvPolynomial D' ℤ :=
    (rename (fun d : D => (ULift.up (Sum.inl d) : D'))).toRingHom
  have hρ : ρ'.comp ι = ρ := by
    apply MvPolynomial.ringHom_ext
    · intro r
      have h1 := eq_intCast ((ρ'.comp ι).comp C) r
      have h2 := eq_intCast (ρ.comp C) r
      simp only [RingHom.comp_apply] at h1 h2
      rw [RingHom.comp_apply, h1, h2]
    · intro d
      simp [ρ', ι, val]
  have hρa : ∀ a, ρ' (ι a) = ρ a := fun a => RingHom.congr_fun hρ a
  haveI : Finite D' := by dsimp only [D']; infer_instance
  obtain ⟨p, F, _, _, _, hp, hp₀, τ, hker, hτ⟩ :=
    limitLemmaTransfer_exists_ringHom ρ' (x := ι s) (by rw [hρa]; exact hs) p₀
  have hkerF : RingHom.ker ρ ≤ RingHom.ker (τ.comp ι) := by
    intro a ha
    rw [RingHom.mem_ker] at ha ⊢
    rw [RingHom.comp_apply]
    apply hker
    rw [RingHom.mem_ker, hρa]
    exact ha
  obtain ⟨θ, z, hz⟩ := h p F hp hp₀ (τ.comp ι) hkerF hτ
  let ch : Fin (n θ) → MvPolynomial (V θ) (MvPolynomial D' ℤ) := fun i =>
    ∑ m ∈ (c θ i).support.attach,
      MvPolynomial.monomial (R := MvPolynomial D' ℤ) m.1 (X (ULift.up (Sum.inr ⟨θ, i, m⟩)))
  have hch : ∀ i, MvPolynomial.map ρ' (ch i) = c θ i := by
    intro i
    simp only [ch, map_sum, MvPolynomial.map_monomial]
    conv_rhs => rw [(c θ i).as_sum]
    rw [← Finset.sum_attach (c θ i).support (fun m => monomial m (MvPolynomial.coeff m (c θ i)))]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1
    simp [ρ', val]
  let P : MvPolynomial (V θ) (MvPolynomial D' ℤ) :=
    ∑ i, ch i * MvPolynomial.map ι (e θ i) - 1
  have hP : MvPolynomial.map ρ' P = 0 := by
    simp only [P, map_sub, map_sum, map_mul, map_one, MvPolynomial.map_map, hch, hρ, hge]
    rw [sub_eq_zero, ← hg θ]
    simp only [smul_eq_mul]
  have hP' : MvPolynomial.map τ P = 0 := by
    ext m
    rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply]
    apply hker
    rw [RingHom.mem_ker, ← MvPolynomial.coeff_map, hP, MvPolynomial.coeff_zero_apply]
  have h2 : MvPolynomial.eval₂Hom τ z P = 0 := by
    rw [MvPolynomial.coe_eval₂Hom, ← MvPolynomial.eval_map, hP', map_zero]
  simp only [P, map_sub, map_sum, map_mul, map_one, MvPolynomial.coe_eval₂Hom,
    MvPolynomial.eval₂_map] at h2
  have h0 : ∀ i, eval₂ (τ.comp ι) z (e θ i) = 0 := fun i => hz _ (he θ i)
  simp only [h0, mul_zero, Finset.sum_const_zero, zero_sub, neg_eq_zero] at h2
  exact one_ne_zero h2

end LargeCharacteristic.CharZero

end
