import LargeCharacteristic.CharZero.LimitLemmaSetting

noncomputable section

universe u

namespace LargeCharacteristic.CharZero

open MvPowerSeries Module LargeCharacteristic.LimitLemma

theorem limitLemmaSpread_exists_scale {ι : Type*} [Fintype ι] {F : Type*} [Field F]
    (v : ι → LaurentSeries F) :
    ∃ (N : ℕ) (u : ι → PowerSeries F),
      ∀ i, HahnSeries.ofPowerSeries ℤ F (u i) = HahnSeries.single (N : ℤ) 1 * v i := by
  classical
  by_cases hv : v = 0
  · exact ⟨0, 0, fun i => by simp [hv]⟩
  obtain ⟨N, u, hu, -⟩ := limitLemmaLattice_exists_scale v hv
  refine ⟨N.toNat, fun i => PowerSeries.X ^ ((N.toNat : ℤ) - N).toNat * u i, fun i => ?_⟩
  rw [map_mul, HahnSeries.ofPowerSeries_X_pow, hu, ← mul_assoc, HahnSeries.single_mul_single,
    mul_one]
  rw [show ((((N.toNat : ℤ) - N).toNat : ℕ) : ℤ) + N = (N.toNat : ℤ) by omega]

theorem limitLemmaSpread_prod_mem_pow {σ : Type*} [Fintype σ] {L : Type*} [Field L]
    {Y : σ → MvPowerSeries σ L} (hY : ∀ i, Y i ∈ seriesMaximalIdeal σ L) {b : σ →₀ ℕ} {M : ℕ}
    (hb : M ≤ b.degree) : ∏ i, Y i ^ b i ∈ seriesMaximalIdeal σ L ^ M := by
  have h1 : ∏ i, Y i ^ b i ∈ seriesMaximalIdeal σ L ^ b.degree := by
    rw [Finsupp.degree_eq_sum, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun i _ => Ideal.pow_mem_pow (hY i) _
  exact Ideal.pow_le_pow_right hb h1

theorem limitLemmaSpread_trunc_ideal_le {σ : Type*} [Fintype σ] {L : Type*} [Field L]
    (C : Centre σ L) (a : ℝ) (M : ℕ) (Y' : σ → MvPowerSeries σ L)
    (hY' : ∀ i, limitLemmaCount_trunc L M (Y' i) = limitLemmaCount_trunc L M (C.Y i)) :
    ((C.ideal a).restrictScalars L).map (limitLemmaCount_trunc L M) ≤
      Submodule.span L {x | ∃ ε δ : limitLemmaCount_exps σ M, a ≤ exponentWeight C.w δ.1 ∧
        x = limitLemmaCount_trunc L M (monomial ε.1 1 * ∏ i, Y' i ^ δ.1 i)} := by
  classical
  set Sp := Submodule.span L {x | ∃ ε δ : limitLemmaCount_exps σ M, a ≤ exponentWeight C.w δ.1 ∧
        x = limitLemmaCount_trunc L M (monomial ε.1 1 * ∏ i, Y' i ^ δ.1 i)} with hSp
  have key : ∀ g ∈ C.ideal a, ∀ r : MvPowerSeries σ L, limitLemmaCount_trunc L M (r * g) ∈ Sp := by
    intro g hg
    rw [Centre.ideal] at hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      intro r
      by_cases hbM : b ∈ limitLemmaCount_exps σ M
      · have h1 : limitLemmaCount_trunc L M (r * familyMonomial C.Y b) =
            limitLemmaCount_trunc L M
              (limitLemmaCount_lift L M (limitLemmaCount_trunc L M r) * ∏ i, Y' i ^ b i) := by
          apply limitLemmaCount_trunc_mul
          · rw [limitLemmaCount_trunc_lift]
          · unfold familyMonomial
            exact limitLemmaCount_trunc_prod L M _ fun i _ =>
              limitLemmaCount_trunc_pow L M (hY' i).symm (b i)
        rw [h1]
        have h2 : limitLemmaCount_lift L M (limitLemmaCount_trunc L M r) * ∏ i, Y' i ^ b i =
            ∑ ε : limitLemmaCount_exps σ M, coeff ε.1 r • (monomial ε.1 1 * ∏ i, Y' i ^ b i) := by
          show (∑ ε : limitLemmaCount_exps σ M, monomial ε.1 (coeff ε.1 r)) * ∏ i, Y' i ^ b i = _
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ε _ => ?_
          rw [smul_eq_C_mul, ← mul_assoc, ← monomial_zero_eq_C, monomial_mul_monomial, zero_add,
            mul_one]
        rw [h2, map_sum]
        refine Submodule.sum_mem _ fun ε _ => ?_
        rw [map_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨ε, ⟨b, hbM⟩, hb, rfl⟩)
      · have hmem : r * familyMonomial C.Y b ∈ seriesMaximalIdeal σ L ^ M :=
          Ideal.mul_mem_left _ _ (limitLemmaSpread_prod_mem_pow C.isParameters.mem_maximalIdeal
            (by rw [limitLemmaCount_mem_exps] at hbM; omega))
        rw [(limitLemmaCount_trunc_eq_zero_iff M _).mpr hmem]
        exact Sp.zero_mem
    | zero => intro r; simp
    | add x y _ _ hx hy => intro r; rw [mul_add, map_add]; exact Sp.add_mem (hx r) (hy r)
    | smul c x _ hx => intro r; rw [smul_eq_mul, ← mul_assoc]; exact hx (r * c)
  rintro _ ⟨g, hg, rfl⟩
  simpa using key g hg 1

theorem limitLemmaSpread_trunc_scale {σ : Type*} [Fintype σ] {R : Type*} [CommRing R] (M : ℕ)
    (c : R) (Z : σ → MvPowerSeries σ R) (ε δ : σ →₀ ℕ) :
    limitLemmaCount_trunc R M (monomial ε 1 * ∏ i, (C c * Z i) ^ δ i) =
      c ^ δ.degree • limitLemmaCount_trunc R M (monomial ε 1 * ∏ i, Z i ^ δ i) := by
  rw [← map_smul, smul_eq_C_mul]
  congr 1
  simp only [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, Finset.prod_pow_eq_pow_sum,
    Finsupp.degree_eq_sum]
  ring

def limitLemmaSpread_psi {A L : Type*} [CommRing A] [CommRing L] (φ : A →+* L) :
    Polynomial A →+* PowerSeries L :=
  (Polynomial.coeToPowerSeries.ringHom).comp (Polynomial.mapRingHom φ)

theorem limitLemmaSpread_coeff_psi {A L : Type*} [CommRing A] [CommRing L] (φ : A →+* L)
    (P : Polynomial A) (j : ℕ) : PowerSeries.coeff j (limitLemmaSpread_psi φ P) = φ (P.coeff j) := by
  simp [limitLemmaSpread_psi, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe]

theorem limitLemmaSpread_mk_eq_iff {L : Type*} [CommRing L] (N : ℕ) (f g : PowerSeries L) :
    Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries L) ^ N}) f =
        Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries L) ^ N}) g ↔
      ∀ j < N, PowerSeries.coeff j f = PowerSeries.coeff j g := by
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero]

theorem limitLemmaSpread_coeff_sum_monomial {A : Type*} [CommRing A] (NN : ℕ) (x : Fin NN → A)
    (j : ℕ) : (∑ j' : Fin NN, Polynomial.monomial (j' : ℕ) (x j')).coeff j =
      if h : j < NN then x ⟨j, h⟩ else 0 := by
  classical
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩]
    · simp
    · intro b _ hb
      rw [if_neg]
      intro hbj
      exact hb (Fin.ext hbj)
    · simp
  · apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    intro hbj
    exact h (hbj ▸ b.2)

theorem limitLemmaSpread {n : ℕ} {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    (C : Centre (Fin n) (LaurentSeries k)) (Lev : Finset ℝ) {M : ℕ} (hM2 : 2 ≤ M)
    (hM : ∀ a ∈ Lev, ∀ i, a ≤ M * C.w i) :
    ∃ (D : Type) (_ : Finite D) (ρ : MvPolynomial D ℤ →+* k) (s : MvPolynomial D ℤ) (r : Lev → ℕ)
      (u : ∀ a : Lev, Fin (r a) → limitLemmaCount_exps (Fin n) M → MvPolynomial D ℤ), ρ s ≠ 0 ∧
      (∀ a : Lev, Submodule.span k (Set.range fun l γ => ρ (u a l γ)) =
          (((limitLemmaSetting_mk (p := 0) k C).Fbar a).restrictScalars k).map
            (limitLemmaCount_trunc k M)) ∧
      ∀ (p : ℕ) (F : Type u) [Field F] [IsAlgClosed F] [CharP F p]
        (ρF : MvPolynomial D ℤ →+* F), RingHom.ker ρ ≤ RingHom.ker ρF → ρF s ≠ 0 →
        ∃ CF : Centre (Fin n) (LaurentSeries F), CF.w = C.w ∧
          ∀ a : Lev, Submodule.span F (Set.range fun l γ => ρF (u a l γ)) =
            (((limitLemmaSetting_mk (p := p) F CF).Fbar a).restrictScalars F).map
              (limitLemmaCount_trunc F M) := by
  classical
  have hM0 : 0 < M := by omega

  have hbasis : ∀ a : Lev, ∃ (r : ℕ) (v : Fin r → limitLemmaCount_exps (Fin n) M → PowerSeries k),
      (∀ l, (fun γ => HahnSeries.ofPowerSeries ℤ k (v l γ)) ∈
        ((C.ideal a).restrictScalars (LaurentSeries k)).map
          (limitLemmaCount_trunc (LaurentSeries k) M)) ∧
      LinearIndependent k (fun l γ => PowerSeries.constantCoeff (v l γ)) ∧
      Submodule.span k (Set.range fun l γ => PowerSeries.constantCoeff (v l γ)) =
        (((limitLemmaSetting_mk (p := 0) k C).Fbar a).restrictScalars k).map
          (limitLemmaCount_trunc k M) := by
    intro a
    obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent k
      {x : limitLemmaCount_exps (Fin n) M → k | ∃ v : limitLemmaCount_exps (Fin n) M → PowerSeries k,
        (fun γ => HahnSeries.ofPowerSeries ℤ k (v γ)) ∈
          ((C.ideal a).restrictScalars (LaurentSeries k)).map
            (limitLemmaCount_trunc (LaurentSeries k) M) ∧
        x = fun γ => PowerSeries.constantCoeff (v γ)}
    haveI : Finite b := hli.finite
    haveI : Fintype b := Fintype.ofFinite b
    let e := Fintype.equivFin b
    have hlift : ∀ x : b, ∃ v : limitLemmaCount_exps (Fin n) M → PowerSeries k,
        (fun γ => HahnSeries.ofPowerSeries ℤ k (v γ)) ∈
          ((C.ideal a).restrictScalars (LaurentSeries k)).map
            (limitLemmaCount_trunc (LaurentSeries k) M) ∧
        (x : limitLemmaCount_exps (Fin n) M → k) = fun γ => PowerSeries.constantCoeff (v γ) :=
      fun x => hbs x.2
    choose V hVW hVred using hlift
    have hfun : (fun l γ => PowerSeries.constantCoeff (V (e.symm l) γ)) =
        ((↑) : b → limitLemmaCount_exps (Fin n) M → k) ∘ e.symm := by
      funext l
      exact (hVred (e.symm l)).symm
    refine ⟨Fintype.card b, fun l => V (e.symm l), fun l => hVW _, ?_, ?_⟩
    · rw [hfun]
      exact hli.comp _ e.symm.injective
    · rw [limitLemmaSetting_trunc_Fbar C hM0 (hM a a.2), limitLemmaLattice_redSpan, ← hspan, hfun,
        Set.range_comp, Set.range_eq_univ.mpr e.symm.surjective, Set.image_univ, Subtype.range_coe]
  choose r v hvW hvli hvspan using hbasis

  obtain ⟨N, yo, hyo⟩ := limitLemmaSpread_exists_scale
    (fun q : Fin n × limitLemmaCount_exps (Fin n) M => coeff q.2.1 (C.Y q.1))
  let Yo : Fin n → MvPowerSeries (Fin n) (PowerSeries k) := fun i =>
    limitLemmaCount_lift (PowerSeries k) M (fun γ => yo (i, γ))
  let Z : limitLemmaCount_exps (Fin n) M × limitLemmaCount_exps (Fin n) M →
      limitLemmaCount_exps (Fin n) M → PowerSeries k := fun π =>
    limitLemmaCount_trunc (PowerSeries k) M (monomial π.1.1 1 * ∏ i, Yo i ^ π.2.1 i)
  have hZmap : ∀ π : limitLemmaCount_exps (Fin n) M × limitLemmaCount_exps (Fin n) M,
      (fun γ => HahnSeries.ofPowerSeries ℤ k (Z π γ)) =
        limitLemmaCount_trunc (LaurentSeries k) M (monomial π.1.1 1 *
          ∏ i, MvPowerSeries.map (HahnSeries.ofPowerSeries ℤ k) (Yo i) ^ π.2.1 i) := by
    intro π
    have h1 : monomial π.1.1 (1 : LaurentSeries k) *
        ∏ i, MvPowerSeries.map (HahnSeries.ofPowerSeries ℤ k) (Yo i) ^ π.2.1 i =
        MvPowerSeries.map (HahnSeries.ofPowerSeries ℤ k) (monomial π.1.1 1 * ∏ i, Yo i ^ π.2.1 i) := by
      simp only [map_mul, map_prod, map_pow, MvPowerSeries.map_monomial, map_one]
    rw [h1, limitLemmaCount_trunc_map]
  have hWspan : ∀ a : Lev, ((C.ideal a).restrictScalars (LaurentSeries k)).map
      (limitLemmaCount_trunc (LaurentSeries k) M) ≤
      Submodule.span (LaurentSeries k) (Set.range fun π : {π : limitLemmaCount_exps (Fin n) M ×
        limitLemmaCount_exps (Fin n) M // (a : ℝ) ≤ exponentWeight C.w π.2.1} =>
          fun γ => HahnSeries.ofPowerSeries ℤ k (Z π.1 γ)) := by
    intro a
    have hY' : ∀ i, limitLemmaCount_trunc (LaurentSeries k) M
        (MvPowerSeries.C (HahnSeries.single (-(N : ℤ)) (1 : k)) *
          MvPowerSeries.map (HahnSeries.ofPowerSeries ℤ k) (Yo i)) =
        limitLemmaCount_trunc (LaurentSeries k) M (C.Y i) := by
      intro i
      funext γ
      simp only [limitLemmaCount_trunc_apply, coeff_C_mul, coeff_map, Yo, limitLemmaCount_coeff_lift,
        dif_pos γ.2]
      rw [hyo, ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel, mul_one,
        ← HahnSeries.C_apply, HahnSeries.C_one, one_mul]
    refine (limitLemmaSpread_trunc_ideal_le C a M _ hY').trans ?_
    rw [Submodule.span_le]
    rintro _ ⟨ε, δ, hδ, rfl⟩
    rw [limitLemmaSpread_trunc_scale]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨⟨(ε, δ), hδ⟩, hZmap (ε, δ)⟩

  have hrep : ∀ (a : Lev) (l : Fin (r a)), ∃ c : {π : limitLemmaCount_exps (Fin n) M ×
      limitLemmaCount_exps (Fin n) M // (a : ℝ) ≤ exponentWeight C.w π.2.1} → LaurentSeries k,
      ∑ π, c π • (fun γ => HahnSeries.ofPowerSeries ℤ k (Z π.1 γ)) =
        fun γ => HahnSeries.ofPowerSeries ℤ k (v a l γ) := by
    intro a l
    exact (Submodule.mem_span_range_iff_exists_fun _).mp (hWspan a (hvW a l))
  choose c hc using hrep
  obtain ⟨R, cO, hcO⟩ := limitLemmaSpread_exists_scale
    (fun q : (Σ a : Lev, Fin (r a) × {π : limitLemmaCount_exps (Fin n) M ×
      limitLemmaCount_exps (Fin n) M // (a : ℝ) ≤ exponentWeight C.w π.2.1}) => c q.1 q.2.1 q.2.2)
  have hG : ∀ (a : Lev) (l : Fin (r a)) (γ : limitLemmaCount_exps (Fin n) M),
      ∑ π, cO ⟨a, l, π⟩ * Z π.1 γ = PowerSeries.X ^ R * v a l γ := by
    intro a l γ
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k)
    have h1 := congrFun (hc a l) γ
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h1
    rw [map_sum, map_mul, HahnSeries.ofPowerSeries_X_pow, ← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [map_mul, hcO, mul_assoc]

  have hsing : ∀ j : Fin n, Finsupp.single j 1 ∈ limitLemmaCount_exps (Fin n) M := fun j =>
    limitLemmaCount_mem_exps.mpr (by rw [Finsupp.degree_single]; omega)
  have hzero : (0 : Fin n →₀ ℕ) ∈ limitLemmaCount_exps (Fin n) M :=
    limitLemmaCount_mem_exps.mpr (by simp; omega)
  let Lmat : Matrix (Fin n) (Fin n) (PowerSeries k) := Matrix.of fun i j => yo (i, ⟨_, hsing j⟩)
  have hdet : Lmat.det ≠ 0 := by
    intro h0
    have h1 : (HahnSeries.ofPowerSeries ℤ k).mapMatrix Lmat =
        HahnSeries.single (N : ℤ) (1 : k) • Matrix.of fun i j => linearPart (C.Y i) j := by
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply,
        smul_eq_mul, Lmat, linearPart]
      rw [hyo]
    have h2 := congrArg (HahnSeries.ofPowerSeries ℤ k) h0
    rw [RingHom.map_det, h1, Matrix.det_smul, map_zero] at h2
    have hunit : IsUnit (Matrix.of fun i j => linearPart (C.Y i) j) :=
      Matrix.linearIndependent_rows_iff_isUnit.mp C.isParameters.linearIndependent
    have h3 := (Matrix.isUnit_iff_isUnit_det _).mp hunit
    rcases mul_eq_zero.mp h2 with h4 | h4
    · exact (pow_ne_zero _ (by simp : HahnSeries.single (N : ℤ) (1 : k) ≠ 0)) h4
    · exact h3.ne_zero h4
  obtain ⟨t, ht⟩ : ∃ t, PowerSeries.coeff t Lmat.det ≠ 0 := by
    by_contra h
    push_neg at h
    exact hdet (PowerSeries.ext fun j => by rw [h j, map_zero])

  have hdual : ∀ a : Lev, ∃ φd : Fin (r a) → limitLemmaCount_exps (Fin n) M → k,
      ∀ l l', ∑ γ, φd l' γ * PowerSeries.constantCoeff (v a l γ) = if l = l' then 1 else 0 := by
    intro a
    let vf : Fin (r a) → limitLemmaCount_exps (Fin n) M → k := fun l γ =>
      PowerSeries.constantCoeff (v a l γ)
    let f : (Fin (r a) → k) →ₗ[k] (limitLemmaCount_exps (Fin n) M → k) :=
      Fintype.linearCombination k vf
    have hker : LinearMap.ker f = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro x hx
      rw [Fintype.linearCombination_apply] at hx
      funext l
      exact Fintype.linearIndependent_iff.mp (hvli a) x hx l
    obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hker
    refine ⟨fun l' γ => g (Pi.single γ 1) l', fun l l' => ?_⟩
    have hvl : vf l = ∑ γ, vf l γ • (Pi.single γ 1 : limitLemmaCount_exps (Fin n) M → k) := by
      funext δ
      simp [Finset.sum_apply, Pi.single_apply]
    have hfl : f (Pi.single l 1) = vf l := by
      rw [Fintype.linearCombination_apply]
      simp [Pi.single_apply]
    have h1 : g (vf l) = Pi.single l 1 := by
      rw [← hfl, ← LinearMap.comp_apply, hg, LinearMap.id_apply]
    have h2 := congrFun h1 l'
    rw [hvl, map_sum] at h2
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
    rw [Pi.single_apply] at h2
    simp only [vf] at h2
    rw [show (if l = l' then (1 : k) else 0) = if l' = l then 1 else 0 by simp only [eq_comm], ← h2]
    refine Finset.sum_congr rfl fun γ _ => ?_
    ring
  choose φd hφd using hdual

  let NN := R + t + 1
  let D : Type := (Fin n × limitLemmaCount_exps (Fin n) M × Fin NN) ⊕
    ((Σ a : Lev, Fin (r a) × {π : limitLemmaCount_exps (Fin n) M × limitLemmaCount_exps (Fin n) M //
        (a : ℝ) ≤ exponentWeight C.w π.2.1} × Fin NN) ⊕
      (Σ a : Lev, Fin (r a) × limitLemmaCount_exps (Fin n) M))
  let d : D → k := Sum.elim (fun q => PowerSeries.coeff (q.2.2 : ℕ) (yo (q.1, q.2.1)))
    (Sum.elim (fun q => PowerSeries.coeff (q.2.2.2 : ℕ) (cO ⟨q.1, q.2.1, q.2.2.1⟩))
      (fun q => φd q.1 q.2.1 q.2.2))
  let ρ : MvPolynomial D ℤ →+* k := MvPolynomial.eval₂Hom (Int.castRingHom k) d
  let ygen : Fin n → limitLemmaCount_exps (Fin n) M → Polynomial (MvPolynomial D ℤ) := fun i γ =>
    ∑ j : Fin NN, Polynomial.monomial (j : ℕ) (MvPolynomial.X (Sum.inl (i, γ, j)))
  let cgen : ∀ a : Lev, Fin (r a) → {π : limitLemmaCount_exps (Fin n) M ×
      limitLemmaCount_exps (Fin n) M // (a : ℝ) ≤ exponentWeight C.w π.2.1} →
      Polynomial (MvPolynomial D ℤ) := fun a l π =>
    ∑ j : Fin NN, Polynomial.monomial (j : ℕ) (MvPolynomial.X (Sum.inr (Sum.inl ⟨a, l, π, j⟩)))
  let Ygen : Fin n → MvPowerSeries (Fin n) (Polynomial (MvPolynomial D ℤ)) := fun i =>
    limitLemmaCount_lift _ M (ygen i)
  let Zgen : limitLemmaCount_exps (Fin n) M × limitLemmaCount_exps (Fin n) M →
      limitLemmaCount_exps (Fin n) M → Polynomial (MvPolynomial D ℤ) := fun π =>
    limitLemmaCount_trunc _ M (monomial π.1.1 1 * ∏ i, Ygen i ^ π.2.1 i)
  let Ggen : ∀ a : Lev, Fin (r a) → limitLemmaCount_exps (Fin n) M →
      Polynomial (MvPolynomial D ℤ) := fun a l γ => ∑ π, cgen a l π * Zgen π.1 γ
  let u : ∀ a : Lev, Fin (r a) → limitLemmaCount_exps (Fin n) M → MvPolynomial D ℤ :=
    fun a l γ => (Ggen a l γ).coeff R
  let Lgen : Matrix (Fin n) (Fin n) (Polynomial (MvPolynomial D ℤ)) :=
    Matrix.of fun i j => ygen i ⟨_, hsing j⟩
  let s : MvPolynomial D ℤ := Lgen.det.coeff t

  have hy1 : ∀ i γ, ∀ j < NN, PowerSeries.coeff j (limitLemmaSpread_psi ρ (ygen i γ)) =
      PowerSeries.coeff j (yo (i, γ)) := by
    intro i γ j hj
    rw [limitLemmaSpread_coeff_psi, limitLemmaSpread_coeff_sum_monomial, dif_pos hj]
    simp [ρ, d]
  have hc1 : ∀ a l π, ∀ j < NN, PowerSeries.coeff j (limitLemmaSpread_psi ρ (cgen a l π)) =
      PowerSeries.coeff j (cO ⟨a, l, π⟩) := by
    intro a l π j hj
    rw [limitLemmaSpread_coeff_psi, limitLemmaSpread_coeff_sum_monomial, dif_pos hj]
    simp [ρ, d]
  let q := Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries k) ^ NN})
  have hqy : ∀ i γ, q (limitLemmaSpread_psi ρ (ygen i γ)) = q (yo (i, γ)) := fun i γ =>
    (limitLemmaSpread_mk_eq_iff NN _ _).mpr (hy1 i γ)
  have hqc : ∀ a l π, q (limitLemmaSpread_psi ρ (cgen a l π)) = q (cO ⟨a, l, π⟩) := fun a l π =>
    (limitLemmaSpread_mk_eq_iff NN _ _).mpr (hc1 a l π)
  have hqZ : ∀ π γ, q (limitLemmaSpread_psi ρ (Zgen π γ)) = q (Z π γ) := by
    intro π γ
    have h1 : (fun γ => (q.comp (limitLemmaSpread_psi ρ)) (Zgen π γ)) =
        limitLemmaCount_trunc _ M (monomial π.1.1 1 *
          ∏ i, MvPowerSeries.map (q.comp (limitLemmaSpread_psi ρ)) (Ygen i) ^ π.2.1 i) := by
      rw [show monomial π.1.1 (1 : PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ NN}) *
          ∏ i, MvPowerSeries.map (q.comp (limitLemmaSpread_psi ρ)) (Ygen i) ^ π.2.1 i =
          MvPowerSeries.map (q.comp (limitLemmaSpread_psi ρ)) (monomial π.1.1 1 * ∏ i, Ygen i ^ π.2.1 i)
        by simp only [map_mul, map_prod, map_pow, MvPowerSeries.map_monomial, map_one],
        limitLemmaCount_trunc_map]
    have h2 : (fun γ => q (Z π γ)) =
        limitLemmaCount_trunc _ M (monomial π.1.1 1 * ∏ i, MvPowerSeries.map q (Yo i) ^ π.2.1 i) := by
      rw [show monomial π.1.1 (1 : PowerSeries k ⧸ Ideal.span {(PowerSeries.X : PowerSeries k) ^ NN}) *
          ∏ i, MvPowerSeries.map q (Yo i) ^ π.2.1 i =
          MvPowerSeries.map q (monomial π.1.1 1 * ∏ i, Yo i ^ π.2.1 i)
        by simp only [map_mul, map_prod, map_pow, MvPowerSeries.map_monomial, map_one],
        limitLemmaCount_trunc_map]
    have h3 : limitLemmaCount_trunc _ M (monomial π.1.1 1 *
          ∏ i, MvPowerSeries.map (q.comp (limitLemmaSpread_psi ρ)) (Ygen i) ^ π.2.1 i) =
        limitLemmaCount_trunc _ M (monomial π.1.1 1 * ∏ i, MvPowerSeries.map q (Yo i) ^ π.2.1 i) := by
      apply limitLemmaCount_trunc_mul _ M rfl
      apply limitLemmaCount_trunc_prod _ M _ fun i _ => limitLemmaCount_trunc_pow _ M ?_ _
      rw [limitLemmaCount_trunc_map, limitLemmaCount_trunc_map]
      funext γ
      simp only [Ygen, Yo, limitLemmaCount_trunc_lift, RingHom.comp_apply]
      exact hqy i γ
    have h4 := congrFun (h1.trans (h3.trans h2.symm)) γ
    simpa using h4
  have hqG : ∀ a l γ, q (limitLemmaSpread_psi ρ (Ggen a l γ)) = q (PowerSeries.X ^ R * v a l γ) := by
    intro a l γ
    rw [← hG]
    simp only [Ggen, map_sum, map_mul, hqc, hqZ]
  have hu1 : ∀ a l γ, ρ (u a l γ) = PowerSeries.constantCoeff (v a l γ) := by
    intro a l γ
    have h1 := (limitLemmaSpread_mk_eq_iff NN _ _).mp (hqG a l γ) R (by omega)
    rw [limitLemmaSpread_coeff_psi, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
      PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
    exact h1
  have hu0 : ∀ a l γ, ∀ j < R, ρ ((Ggen a l γ).coeff j) = 0 := by
    intro a l γ j hj
    have h1 := (limitLemmaSpread_mk_eq_iff NN _ _).mp (hqG a l γ) j (by omega)
    rw [limitLemmaSpread_coeff_psi, PowerSeries.coeff_X_pow_mul', if_neg (by omega)] at h1
    exact h1
  have hs : ρ s ≠ 0 := by
    have h1 : q (limitLemmaSpread_psi ρ Lgen.det) = q Lmat.det := by
      rw [RingHom.map_det, RingHom.map_det, RingHom.map_det]
      congr 1
      ext i j
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Lgen, Lmat, Matrix.of_apply]
      exact hqy i _
    have h2 := (limitLemmaSpread_mk_eq_iff NN _ _).mp h1 t (by omega)
    rw [limitLemmaSpread_coeff_psi] at h2
    show ρ (Lgen.det.coeff t) ≠ 0
    rw [h2]
    exact ht
  have hyzero : ∀ i (j : Fin NN), ρ (MvPolynomial.X (Sum.inl (i, ⟨0, hzero⟩, j))) = 0 := by
    intro i j
    have h0 : yo (i, ⟨0, hzero⟩) = 0 := by
      apply HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := k)
      rw [hyo, map_zero]
      have hc0 : coeff (0 : Fin n →₀ ℕ) (C.Y i) = 0 := by
        rw [coeff_zero_eq_constantCoeff_apply]
        exact mem_seriesMaximalIdeal.mp (C.isParameters.mem_maximalIdeal i)
      simp only [hc0, mul_zero]
    simp [ρ, d, h0]
  have hdualρ : ∀ (a : Lev) (l l' : Fin (r a)),
      ρ (∑ γ, MvPolynomial.X (Sum.inr (Sum.inr ⟨a, l', γ⟩)) * u a l γ) = if l = l' then 1 else 0 := by
    intro a l l'
    rw [← hφd a l l', map_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [map_mul, hu1]
    simp [ρ, d]
  refine ⟨D, inferInstance, ρ, s, r, u, hs, fun a => ?_, ?_⟩
  · have hfun : (fun l γ => ρ (u a l γ)) = fun l γ => PowerSeries.constantCoeff (v a l γ) := by
      funext l γ
      exact hu1 a l γ
    rw [hfun]
    exact hvspan a
  intro p F _ _ _ ρF hker hsF
  have hkerX : ∀ x, ρ x = 0 → ρF x = 0 := fun x hx => by
    have := hker (RingHom.mem_ker.mpr hx)
    exact RingHom.mem_ker.mp this
  let ψF := limitLemmaSpread_psi ρF
  let ιF : PowerSeries F →+* LaurentSeries F := HahnSeries.ofPowerSeries ℤ F
  let YF : Fin n → MvPowerSeries (Fin n) (LaurentSeries F) := fun i =>
    MvPowerSeries.map (ιF.comp ψF) (Ygen i)
  have hYFm : ∀ i, YF i ∈ seriesMaximalIdeal (Fin n) (LaurentSeries F) := by
    intro i
    rw [mem_seriesMaximalIdeal, ← coeff_zero_eq_constantCoeff_apply, coeff_map]
    have h1 : coeff (0 : Fin n →₀ ℕ) (Ygen i) = ygen i ⟨0, hzero⟩ := by
      simp only [Ygen, limitLemmaCount_coeff_lift, dif_pos hzero]
    have h2 : ψF (ygen i ⟨0, hzero⟩) = 0 := by
      ext j
      rw [limitLemmaSpread_coeff_psi, limitLemmaSpread_coeff_sum_monomial, map_zero]
      split_ifs with hj
      · exact hkerX _ (hyzero i _)
      · exact map_zero _
    rw [h1, RingHom.comp_apply, h2, map_zero]
  have hLF : ∀ i j, linearPart (YF i) j = ιF (ψF (Lgen i j)) := by
    intro i j
    simp only [linearPart, YF, coeff_map, Ygen, limitLemmaCount_coeff_lift, dif_pos (hsing j), Lgen,
      Matrix.of_apply, RingHom.comp_apply]
  have hdetF : (Matrix.of fun i j => linearPart (YF i) j).det ≠ 0 := by
    have h1 : (Matrix.of fun i j => linearPart (YF i) j) = (ιF.comp ψF).mapMatrix Lgen := by
      ext i j
      rw [Matrix.of_apply, hLF]
      rfl
    rw [h1, ← RingHom.map_det, RingHom.comp_apply]
    intro h0
    have h2 : ψF Lgen.det = 0 := HahnSeries.ofPowerSeries_injective (by rw [h0, map_zero])
    apply hsF
    have h3 := congrArg (PowerSeries.coeff t) h2
    rwa [limitLemmaSpread_coeff_psi, map_zero] at h3
  have hparF : IsParameters YF :=
    ⟨hYFm, by have h := Matrix.linearIndependent_rows_of_det_ne_zero hdetF; exact h⟩
  refine ⟨⟨YF, C.w, hparF, C.nonneg⟩, rfl, fun a => ?_⟩
  set CF : Centre (Fin n) (LaurentSeries F) := ⟨YF, C.w, hparF, C.nonneg⟩ with hCF
  have hMF : ∀ i, (a : ℝ) ≤ M * CF.w i := hM a a.2
  have hmem : ∀ l, (fun γ => ρF (u a l γ)) ∈
      (((limitLemmaSetting_mk (p := p) F CF).Fbar a).restrictScalars F).map
        (limitLemmaCount_trunc F M) := by
    intro l
    rw [limitLemmaSetting_trunc_Fbar CF hM0 hMF]
    have hdvd : ∀ γ, (PowerSeries.X : PowerSeries F) ^ R ∣ ψF (Ggen a l γ) := by
      intro γ
      rw [PowerSeries.X_pow_dvd_iff]
      intro j hj
      rw [limitLemmaSpread_coeff_psi]
      exact hkerX _ (hu0 a l γ j hj)
    choose g' hg' using hdvd
    apply Submodule.subset_span
    refine ⟨g', ?_, ?_⟩
    · have hgen : ∀ π : {π : limitLemmaCount_exps (Fin n) M × limitLemmaCount_exps (Fin n) M //
          (a : ℝ) ≤ exponentWeight C.w π.2.1},
          (fun γ => ιF (ψF (Zgen π.1 γ))) ∈ ((CF.ideal a).restrictScalars (LaurentSeries F)).map
            (limitLemmaCount_trunc (LaurentSeries F) M) := by
        intro π
        refine ⟨monomial π.1.1.1 1 * familyMonomial YF π.1.2.1, ?_, ?_⟩
        · exact Ideal.mul_mem_left _ _ (CF.familyMonomial_mem_ideal π.2)
        · rw [show monomial π.1.1.1 (1 : LaurentSeries F) * familyMonomial YF π.1.2.1 =
              MvPowerSeries.map (ιF.comp ψF) (monomial π.1.1.1 1 * ∏ i, Ygen i ^ π.1.2.1 i) by
            simp only [familyMonomial, map_mul, map_prod, map_pow, MvPowerSeries.map_monomial,
              map_one, YF],
            limitLemmaCount_trunc_map]
          rfl
      have hsum : (fun γ => ιF (ψF (Ggen a l γ))) =
          ∑ π, ιF (ψF (cgen a l π)) • (fun γ => ιF (ψF (Zgen π.1 γ))) := by
        funext γ
        simp only [Ggen, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
      have hWF : (fun γ => ιF (ψF (Ggen a l γ))) ∈ ((CF.ideal a).restrictScalars
          (LaurentSeries F)).map (limitLemmaCount_trunc (LaurentSeries F) M) := by
        rw [hsum]
        exact Submodule.sum_mem _ fun π _ => Submodule.smul_mem _ _ (hgen π)
      have hscale : (fun γ => ιF (g' γ)) =
          HahnSeries.single (-(R : ℤ)) (1 : F) • (fun γ => ιF (ψF (Ggen a l γ))) := by
        funext γ
        rw [Pi.smul_apply, smul_eq_mul, hg' γ, map_mul, HahnSeries.ofPowerSeries_X_pow, ← mul_assoc,
          HahnSeries.single_mul_single, neg_add_cancel, mul_one, ← HahnSeries.C_apply,
          HahnSeries.C_one, one_mul]
      rw [hscale]
      exact Submodule.smul_mem _ _ hWF
    · funext γ
      have h1 := congrArg (PowerSeries.coeff R) (hg' γ)
      rw [limitLemmaSpread_coeff_psi, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
      exact h1
  have hli : LinearIndependent F (fun l γ => ρF (u a l γ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g0 hg0 l'
    have hd : ∀ l, ∑ γ, ρF (MvPolynomial.X (Sum.inr (Sum.inr ⟨a, l', γ⟩))) * ρF (u a l γ) =
        if l = l' then 1 else 0 := by
      intro l
      have h3 : ρ (∑ γ, MvPolynomial.X (Sum.inr (Sum.inr ⟨a, l', γ⟩)) * u a l γ -
          (if l = l' then 1 else 0)) = 0 := by
        rw [map_sub, hdualρ]
        split_ifs <;> simp
      have h4 := hkerX _ h3
      rw [map_sub, sub_eq_zero] at h4
      have h5 : ρF (∑ γ, MvPolynomial.X (Sum.inr (Sum.inr ⟨a, l', γ⟩)) * u a l γ) =
          ∑ γ, ρF (MvPolynomial.X (Sum.inr (Sum.inr ⟨a, l', γ⟩))) * ρF (u a l γ) := by
        rw [map_sum]
        simp only [map_mul]
      rw [← h5, h4]
      split_ifs <;> simp
    have key := congrArg
      (fun x => ∑ γ, ρF (MvPolynomial.X (Sum.inr (Sum.inr ⟨a, l', γ⟩))) * x γ) hg0
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
      Finset.sum_const_zero, Finset.mul_sum] at key
    rw [Finset.sum_comm] at key
    have hswap : ∀ l, ∑ γ, ρF (MvPolynomial.X (Sum.inr (Sum.inr ⟨a, l', γ⟩))) * (g0 l * ρF (u a l γ)) =
        g0 l * (if l = l' then 1 else 0) := by
      intro l
      rw [← hd l, Finset.mul_sum]
      refine Finset.sum_congr rfl fun γ _ => ?_
      ring
    simp only [hswap, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true] at key
    exact key
  have hfr1 : finrank F (Submodule.span F (Set.range fun l γ => ρF (u a l γ))) = r a := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hfr2 : finrank F ((((limitLemmaSetting_mk (p := p) F CF).Fbar a).restrictScalars F).map
      (limitLemmaCount_trunc F M)) = r a := by
    rw [limitLemmaSetting_finrank_trunc_Fbar CF hM0 hMF, ← limitLemmaSetting_finrank_trunc_Fbar C hM0 (hM a a.2),
      ← hvspan a, finrank_span_eq_card (hvli a), Fintype.card_fin]
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    exact hmem l
  · rw [hfr1, hfr2]

end LargeCharacteristic.CharZero

end
