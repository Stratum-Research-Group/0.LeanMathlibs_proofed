import Mathlib
open TensorProduct MvPolynomial

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

namespace FrobeniusTwist

theorem exists_section_of_nilpotent {R C₁ C₂ D : Type*} [CommRing R] [CommRing C₁] [CommRing C₂] [CommRing D]
    [Algebra R C₁] [Algebra R C₂] [Algebra R D] [Algebra.FormallySmooth R C₂] [Algebra.FormallyUnramified R C₂]
    (φ : C₁ →ₐ[R] C₂) (π : C₂ →ₐ[R] D) (hπ : IsNilpotent (RingHom.ker (π : C₂ →+* D)))
    (hs : Function.Surjective (π.comp φ)) (hk : IsNilpotent (RingHom.ker ((π.comp φ : C₁ →ₐ[R] D) : C₁ →+* D))) :
    ∃ ψ : C₂ →ₐ[R] C₁, φ.comp ψ = AlgHom.id R C₂ ∧ (π.comp φ).comp ψ = π := by
  let ψ : C₂ →ₐ[R] C₁ := Algebra.FormallySmooth.liftOfSurjective π (π.comp φ) hs hk
  have h2 : (π.comp φ).comp ψ = π := Algebra.FormallySmooth.comp_liftOfSurjective _ _ hs hk
  refine ⟨ψ, ?_, h2⟩
  apply Algebra.FormallyUnramified.lift_unique' π hπ
  rw [← AlgHom.comp_assoc, h2, AlgHom.comp_id]

theorem etale_quotientMap {A B : Type u} [CommRing A] [CommRing B] {l : ℕ} (a : A →+* B) (β : Fin l → B)
    (h : (eval₂Hom a β).Etale) (J : Ideal A) :
    (eval₂Hom (Ideal.quotientMap (J.map a) a Ideal.le_comap_map)
      (fun j => Ideal.Quotient.mk (J.map a) (β j))).Etale := by
  set ev := eval₂Hom (Ideal.quotientMap (J.map a) a Ideal.le_comap_map)
      (fun j => Ideal.Quotient.mk (J.map a) (β j)) with hev
  letI : Algebra (MvPolynomial (Fin l) A) B := (eval₂Hom a β).toAlgebra
  letI : Algebra (MvPolynomial (Fin l) A) (MvPolynomial (Fin l) (A ⧸ J)) :=
    (MvPolynomial.map (Ideal.Quotient.mk J)).toAlgebra
  letI : Algebra (MvPolynomial (Fin l) (A ⧸ J)) (B ⧸ J.map a) := ev.toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin l) A) B := h
  have hsq : (Ideal.Quotient.mk (J.map a)).comp (eval₂Hom a β) =
      ev.comp (MvPolynomial.map (Ideal.Quotient.mk J)) := by
    apply MvPolynomial.ringHom_ext
    · intro x; simp [hev, Ideal.quotientMap_mk]
    · intro j; simp [hev]
  haveI : IsScalarTower (MvPolynomial (Fin l) A) (MvPolynomial (Fin l) (A ⧸ J)) (B ⧸ J.map a) :=
    IsScalarTower.of_algebraMap_eq (fun x => RingHom.congr_fun hsq x)
  let g : B →ₐ[MvPolynomial (Fin l) A] B ⧸ J.map a := Ideal.Quotient.mkₐ _ (J.map a)
  let f : MvPolynomial (Fin l) (A ⧸ J) ⊗[MvPolynomial (Fin l) A] B →ₐ[MvPolynomial (Fin l) (A ⧸ J)]
      B ⧸ J.map a :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) g (fun _ _ => Commute.all _ _)
  have hker : J.map a ≤ RingHom.ker
      (Algebra.TensorProduct.includeRight : B →ₐ[MvPolynomial (Fin l) A]
        MvPolynomial (Fin l) (A ⧸ J) ⊗[MvPolynomial (Fin l) A] B).toRingHom := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    simp only [Ideal.mem_comap, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      Algebra.TensorProduct.includeRight_apply]
    have hax : a x = algebraMap (MvPolynomial (Fin l) A) B (MvPolynomial.C x) := by
      simp [RingHom.algebraMap_toAlgebra]
    rw [hax, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def]
    have : algebraMap (MvPolynomial (Fin l) A) (MvPolynomial (Fin l) (A ⧸ J)) (MvPolynomial.C x) = 0 := by
      simp [RingHom.algebraMap_toAlgebra, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    rw [this, zero_mul, TensorProduct.zero_tmul]
  let g'r : B ⧸ J.map a →+* MvPolynomial (Fin l) (A ⧸ J) ⊗[MvPolynomial (Fin l) A] B :=
    Ideal.Quotient.lift _ _ hker
  have hg'r : ∀ b, g'r (Ideal.Quotient.mk _ b) = 1 ⊗ₜ b := fun b => rfl
  have hsurj : Function.Surjective (MvPolynomial.map (σ := Fin l) (Ideal.Quotient.mk J)) :=
    MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective
  let g' : B ⧸ J.map a →ₐ[MvPolynomial (Fin l) (A ⧸ J)]
      MvPolynomial (Fin l) (A ⧸ J) ⊗[MvPolynomial (Fin l) A] B :=
    { g'r with
      commutes' := by
        intro r'
        obtain ⟨r, rfl⟩ := hsurj r'
        have e1 : algebraMap (MvPolynomial (Fin l) (A ⧸ J)) (B ⧸ J.map a)
            (MvPolynomial.map (Ideal.Quotient.mk J) r) = Ideal.Quotient.mk _ (eval₂Hom a β r) :=
          (RingHom.congr_fun hsq r).symm
        simp only [RingHom.toMonoidHom_eq_coe, OneHom.toFun_eq_coe, MonoidHom.toOneHom_coe,
          MonoidHom.coe_coe]
        rw [e1, hg'r, Algebra.TensorProduct.algebraMap_apply]
        have e2 : eval₂Hom a β r = algebraMap (MvPolynomial (Fin l) A) B r := rfl
        rw [e2, Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one]
        rfl }
  have h1 : f.comp g' = AlgHom.id _ _ := by
    ext x
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
    show f (g'r (Ideal.Quotient.mk _ b)) = _
    rw [hg'r]
    simp [f, g]
  have h2 : g'.comp f = AlgHom.id _ _ := by
    apply Algebra.TensorProduct.ext
    · exact Subsingleton.elim _ _
    · ext b
      show g'r (f (1 ⊗ₜ b)) = 1 ⊗ₜ b
      simp [f, g, hg'r]
  exact Algebra.Etale.of_equiv (AlgEquiv.ofAlgHom f g' h1 h2)

theorem etale_mvPolynomial_map {R S : Type u} [CommRing R] [CommRing S] (l : ℕ) (f : R →+* S) (hf : f.Etale) :
    (MvPolynomial.map f : MvPolynomial (Fin l) R →+* MvPolynomial (Fin l) S).Etale := by
  letI : Algebra R S := f.toAlgebra
  letI : Algebra (MvPolynomial (Fin l) R) (MvPolynomial (Fin l) S) := MvPolynomial.algebraMvPolynomial
  have h := RingHom.Etale.isStableUnderBaseChange (R := R) (S := S) (R' := MvPolynomial (Fin l) R)
    (S' := MvPolynomial (Fin l) S) hf
  exact h

section

variable {A0 S : Type u} [CommRing A0] [CommRing S] {l q : ℕ}

noncomputable def boundedMonomial (R : Type u) [CommRing R] {l q : ℕ} (γ : Fin l → Fin q) : MvPolynomial (Fin l) R :=
  ∏ j, X j ^ (γ j : ℕ)

noncomputable def twist (q : ℕ) (Fr : A0 →+* S) : MvPolynomial (Fin l) A0 →+* MvPolynomial (Fin l) S :=
  eval₂Hom (C.comp Fr) (fun j => X j ^ q)

private lemma twist_monomial_mul (hq : 0 < q) (Fr : A0 →+* S) (u : Fin l →₀ ℕ) (x : A0) :
    twist q Fr (monomial (Finsupp.equivFunOnFinite.symm (fun j => u j / q)) x) *
      boundedMonomial S (fun j => (⟨u j % q, Nat.mod_lt _ hq⟩ : Fin q)) = monomial u (Fr x) := by
  simp only [twist, boundedMonomial, coe_eval₂Hom, eval₂_monomial, RingHom.coe_comp, Function.comp_apply]
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun i => by simp), Finsupp.prod_fintype _ _ (fun i => by simp),
    mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl (fun j _ => ?_)
  rw [← pow_mul, ← pow_add]
  first
  | exact congrArg (fun n => (X j : MvPolynomial (Fin l) S) ^ n) (Nat.div_add_mod (u j) q)
  | exact congrArg (fun n => (X j : MvPolynomial (Fin l) S) ^ n) (Nat.div_add_mod (u j) q).symm

theorem twist_span (hq : 0 < q) (Fr : A0 →+* S) (hFr : Function.Surjective Fr) (P : MvPolynomial (Fin l) S) :
    ∃ c : (Fin l → Fin q) → MvPolynomial (Fin l) A0, P = ∑ γ, twist q Fr (c γ) * boundedMonomial S γ := by
  induction P using MvPolynomial.induction_on' with
  | monomial u a =>
    obtain ⟨x, rfl⟩ := hFr a
    let γ0 : Fin l → Fin q := fun j => ⟨u j % q, Nat.mod_lt _ hq⟩
    refine ⟨Pi.single γ0 (monomial (Finsupp.equivFunOnFinite.symm (fun j => u j / q)) x), ?_⟩
    rw [Fintype.sum_eq_single γ0, Pi.single_eq_same, twist_monomial_mul hq]
    intro γ hγ
    rw [Pi.single_eq_of_ne hγ, map_zero, zero_mul]
  | add p r hp hr =>
    obtain ⟨c1, rfl⟩ := hp
    obtain ⟨c2, rfl⟩ := hr
    refine ⟨c1 + c2, ?_⟩
    simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]

end

section

theorem etale_of_frobenius_twist {A0 S T B0 : Type u} [CommRing A0] [CommRing S] [CommRing T] [CommRing B0] {l q : ℕ}
    (hq : 0 < q) (Fr : A0 →+* S) (hFr : Function.Surjective Fr) (a0 : A0 →+* B0) (β : Fin l → B0)
    (aT : S →+* T) (βT : Fin l → T) (ι : T →+* B0) (hι : Function.Injective ι) (hβ : ∀ j, ι (βT j) = β j)
    (fT : B0 →+* T) (hfT : ∀ b, ι (fT b) = b ^ q) (haT : ∀ x, aT (Fr x) = fT (a0 x))
    (hgen : ∀ y : T, y ∈ Subring.closure (Set.range fT ∪ Set.range βT))
    (huniq : ∀ b : (Fin l → Fin q) → B0, ∑ γ, b γ ^ q * ∏ j, β j ^ (γ j : ℕ) = 0 → b = 0)
    (h : (eval₂Hom a0 β).Etale) :
    (eval₂Hom aT βT).Etale ∧ ∀ y : T, ∃ b : (Fin l → Fin q) → B0, y = ∑ γ, fT (b γ) * ∏ j, βT j ^ (γ j : ℕ) := by
  letI : Algebra (MvPolynomial (Fin l) A0) B0 := (eval₂Hom a0 β).toAlgebra
  letI : Algebra (MvPolynomial (Fin l) A0) (MvPolynomial (Fin l) S) := (twist q Fr).toAlgebra
  letI : Algebra (MvPolynomial (Fin l) S) T := (eval₂Hom aT βT).toAlgebra
  letI : Algebra (MvPolynomial (Fin l) A0) T := ((eval₂Hom aT βT).comp (twist q Fr)).toAlgebra
  haveI : IsScalarTower (MvPolynomial (Fin l) A0) (MvPolynomial (Fin l) S) T :=
    IsScalarTower.of_algebraMap_eq' rfl
  haveI : Algebra.Etale (MvPolynomial (Fin l) A0) B0 := h
  have hpow : ∀ j, βT j ^ q = fT (β j) := fun j => hι (by rw [map_pow, hβ, hfT])
  have hcomm : fT.comp (eval₂Hom a0 β) = (eval₂Hom aT βT).comp (twist q Fr) := by
    apply MvPolynomial.ringHom_ext
    · intro x; simp [twist, haT]
    · intro j; simp [twist, hpow]
  let g : B0 →ₐ[MvPolynomial (Fin l) A0] T :=
    { fT with commutes' := fun p => RingHom.congr_fun hcomm p }
  let Θ : MvPolynomial (Fin l) S ⊗[MvPolynomial (Fin l) A0] B0 →ₐ[MvPolynomial (Fin l) S] T :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) g (fun _ _ => Commute.all _ _)
  have hΘ : ∀ (P : MvPolynomial (Fin l) S) (b : B0), Θ (P ⊗ₜ b) = eval₂Hom aT βT P * fT b := by
    intro P b
    rfl
  have hbm : ∀ γ : Fin l → Fin q, eval₂Hom aT βT (boundedMonomial S γ) = ∏ j, βT j ^ (γ j : ℕ) := by
    intro γ
    simp [boundedMonomial]
  have hdec : ∀ z : MvPolynomial (Fin l) S ⊗[MvPolynomial (Fin l) A0] B0,
      ∃ b : (Fin l → Fin q) → B0, z = ∑ γ, boundedMonomial S γ ⊗ₜ b γ := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul P b =>
      obtain ⟨c, hc⟩ := twist_span hq Fr hFr P
      refine ⟨fun γ => c γ • b, ?_⟩
      rw [hc, TensorProduct.sum_tmul]
      refine Finset.sum_congr rfl (fun γ _ => ?_)
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, RingHom.algebraMap_toAlgebra]
    | add x y hx hy =>
      obtain ⟨b1, rfl⟩ := hx
      obtain ⟨b2, rfl⟩ := hy
      exact ⟨b1 + b2, by simp [TensorProduct.tmul_add, Finset.sum_add_distrib]⟩
  have hΘsum : ∀ b : (Fin l → Fin q) → B0,
      Θ (∑ γ, boundedMonomial S γ ⊗ₜ b γ) = ∑ γ, fT (b γ) * ∏ j, βT j ^ (γ j : ℕ) := by
    intro b
    rw [map_sum]
    refine Finset.sum_congr rfl (fun γ _ => ?_)
    rw [hΘ, hbm, mul_comm]
  have hsurj : Function.Surjective Θ := by
    intro y
    have hle : Subring.closure (Set.range fT ∪ Set.range βT) ≤ Θ.toRingHom.range := by
      rw [Subring.closure_le]
      rintro _ (⟨b, rfl⟩ | ⟨j, rfl⟩)
      · exact ⟨1 ⊗ₜ b, by simp [hΘ]⟩
      · exact ⟨MvPolynomial.X j ⊗ₜ 1, by simp [hΘ]⟩
    obtain ⟨z, hz⟩ := hle (hgen y)
    exact ⟨z, hz⟩
  have hinj : Function.Injective Θ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨b, rfl⟩ := hdec z
    rw [hΘsum] at hz
    have h0 : b = 0 := by
      apply huniq
      have := congrArg ι hz
      simp only [map_sum, map_mul, map_prod, map_pow, hβ, hfT, map_zero] at this
      exact this
    simp [h0]
  refine ⟨?_, ?_⟩
  · exact Algebra.Etale.of_equiv (AlgEquiv.ofBijective Θ ⟨hinj, hsurj⟩)
  · intro y
    obtain ⟨z, rfl⟩ := hsurj y
    obtain ⟨b, rfl⟩ := hdec z
    exact ⟨b, hΘsum b⟩

end

section

theorem exists_canonical_lift {S T M D : Type u} [CommRing S] [CommRing T] [CommRing M] [CommRing D] {l : ℕ}
    (aT : S →+* T) (βT : Fin l → T) (hT : (eval₂Hom aT βT).Etale)
    (κM : S →+* M) (βM : Fin l → M) (ι : T →+* D) (π : M →+* D) (hπ : Function.Surjective π)
    (hπn : IsNilpotent (RingHom.ker π)) (h1 : ∀ s, π (κM s) = ι (aT s)) (h2 : ∀ j, π (βM j) = ι (βT j)) :
    ∃ can : T →+* M, (∀ y, π (can y) = ι y) ∧ (∀ s, can (aT s) = κM s) ∧ ∀ j, can (βT j) = βM j := by
  letI : Algebra (MvPolynomial (Fin l) S) T := (eval₂Hom aT βT).toAlgebra
  letI : Algebra (MvPolynomial (Fin l) S) M := (eval₂Hom κM βM).toAlgebra
  letI : Algebra (MvPolynomial (Fin l) S) D := (π.comp (eval₂Hom κM βM)).toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin l) S) T := hT
  have hcomm : ι.comp (eval₂Hom aT βT) = π.comp (eval₂Hom κM βM) := by
    apply MvPolynomial.ringHom_ext
    · intro s; simp [h1]
    · intro j; simp [h2]
  let πₐ : M →ₐ[MvPolynomial (Fin l) S] D := { π with commutes' := fun p => rfl }
  let ιₐ : T →ₐ[MvPolynomial (Fin l) S] D :=
    { ι with commutes' := fun p => RingHom.congr_fun hcomm p }
  let canₐ := Algebra.FormallySmooth.liftOfSurjective ιₐ πₐ hπ hπn
  refine ⟨canₐ.toRingHom, fun y => Algebra.FormallySmooth.liftOfSurjective_apply ιₐ πₐ hπ hπn y, ?_, ?_⟩
  · intro s
    have := canₐ.commutes (MvPolynomial.C s)
    simpa [RingHom.algebraMap_toAlgebra] using this
  · intro j
    have := canₐ.commutes (MvPolynomial.X j)
    simpa [RingHom.algebraMap_toAlgebra] using this

end

section

theorem unique_expansion_of_nilpotent_kernel {S T A1 M D : Type u} [CommRing S] [CommRing T] [CommRing A1] [CommRing M] [CommRing D]
    {l : ℕ} {ι : Type*} [Fintype ι]
    (κ : S →+* A1) (aT : S →+* T) (aM : A1 →+* M) (can : T →+* M) (βT : Fin l → T)
    (hcan : ∀ s, can (aT s) = aM (κ s)) (hT : (eval₂Hom aT βT).Etale)
    (hM : (eval₂Hom aM (fun j => can (βT j))).Etale)
    (π : M →+* D) (hπs : Function.Surjective π) (hπn : IsNilpotent (RingHom.ker π))
    (I1 : Ideal A1) (hI1 : IsNilpotent I1) (hI1π : ∀ i ∈ I1, π (aM i) = 0) (u : ι → A1)
    (H1 : ∀ x : A1, ∃ s : ι → S, x - ∑ α, κ (s α) * u α ∈ I1)
    (H2 : ∀ z : M, ∃ y : ι → T, π z = π (∑ α, can (y α) * aM (u α)))
    (H3 : ∀ y : ι → T, π (∑ α, can (y α) * aM (u α)) = 0 → y = 0)
    {N : ℕ} (c : Fin N → A1) (hc : ∀ z : A1, ∃! y : Fin N → S, z = ∑ j, κ (y j) * c j) :
    ∀ z : M, ∃! y : Fin N → T, z = ∑ j, can (y j) * aM (c j) := by
  classical
  letI iST : Algebra S T := aT.toAlgebra
  letI iSA : Algebra S A1 := κ.toAlgebra
  letI iSM : Algebra S M := (aM.comp κ).toAlgebra
  let canS : T →ₐ[S] M := { can with commutes' := fun s => hcan s }
  let aMS : A1 →ₐ[S] M := { aM with commutes' := fun s => rfl }
  let Ψ : T ⊗[S] A1 →ₐ[S] M := Algebra.TensorProduct.productMap canS aMS
  have hΨ : ∀ t a, Ψ (t ⊗ₜ a) = can t * aM a := fun t a => by
    simp [Ψ, canS, aMS]
  have key : ∀ (s0 : S) (t : T) (x : A1), t ⊗ₜ[S] (κ s0 * x) = (aT s0 * t) ⊗ₜ[S] x := by
    intro s0 t x
    have e1 : κ s0 * x = s0 • x := by rw [Algebra.smul_def]; rfl
    have e2 : aT s0 * t = s0 • t := by rw [Algebra.smul_def]; rfl
    rw [e1, e2]
    exact (TensorProduct.smul_tmul s0 t x).symm
  let inR : A1 →+* T ⊗[S] A1 := (Algebra.TensorProduct.includeRight : A1 →ₐ[S] T ⊗[S] A1).toRingHom
  have hinR : ∀ a, inR a = 1 ⊗ₜ a := fun a => rfl
  letI iRM : Algebra (MvPolynomial (Fin l) A1) M := (eval₂Hom aM (fun j => can (βT j))).toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin l) A1) M := hM
  letI iRP : Algebra (MvPolynomial (Fin l) A1) (T ⊗[S] A1) :=
    (eval₂Hom inR (fun j => βT j ⊗ₜ (1 : A1))).toAlgebra
  have hΨcomm : (Ψ : T ⊗[S] A1 →+* M).comp (eval₂Hom inR (fun j => βT j ⊗ₜ (1 : A1))) =
      eval₂Hom aM (fun j => can (βT j)) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, eval₂Hom_C, hinR, RingHom.coe_coe, hΨ, map_one, one_mul]
    · intro j
      simp only [RingHom.comp_apply, eval₂Hom_X', RingHom.coe_coe, hΨ, map_one, mul_one]
  let ΨR : T ⊗[S] A1 →ₐ[MvPolynomial (Fin l) A1] M :=
    { (Ψ : T ⊗[S] A1 →+* M) with commutes' := fun p => RingHom.congr_fun hΨcomm p }
  letI iRD : Algebra (MvPolynomial (Fin l) A1) D := (π.comp (eval₂Hom aM (fun j => can (βT j)))).toAlgebra
  let πR : M →ₐ[MvPolynomial (Fin l) A1] D := { π with commutes' := fun p => rfl }
  let g : T ⊗[S] A1 →ₐ[MvPolynomial (Fin l) A1] D := πR.comp ΨR
  have hg : ∀ p, g p = π (Ψ p) := fun p => rfl
  let J : Ideal (T ⊗[S] A1) := I1.map inR
  have hJg : ∀ x ∈ J, g x = 0 := by
    have hle : J ≤ RingHom.ker (g : T ⊗[S] A1 →+* D) := by
      rw [Ideal.map_le_iff_le_comap]
      intro i hi
      rw [Ideal.mem_comap, RingHom.mem_ker]
      show π (Ψ (inR i)) = 0
      rw [hinR, hΨ, map_one, one_mul]
      exact hI1π i hi
    intro x hx
    exact hle hx
  have L : ∀ p : T ⊗[S] A1, ∃ y : ι → T, p - ∑ α, y α ⊗ₜ[S] u α ∈ J := by
    intro p
    induction p using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul t a =>
      obtain ⟨s, hs⟩ := H1 a
      refine ⟨fun α => aT (s α) * t, ?_⟩
      have e : t ⊗ₜ[S] a - ∑ α, (aT (s α) * t) ⊗ₜ[S] u α =
          (t ⊗ₜ[S] (1 : A1)) * inR (a - ∑ α, κ (s α) * u α) := by
        rw [hinR, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.tmul_sub,
          TensorProduct.tmul_sum]
        simp only [key]
      rw [e]
      exact J.mul_mem_left _ (Ideal.mem_map_of_mem _ hs)
    | add p1 p2 h1 h2 =>
      obtain ⟨y1, hy1⟩ := h1
      obtain ⟨y2, hy2⟩ := h2
      refine ⟨y1 + y2, ?_⟩
      have e : p1 + p2 - ∑ α, (y1 + y2) α ⊗ₜ[S] u α =
          (p1 - ∑ α, y1 α ⊗ₜ[S] u α) + (p2 - ∑ α, y2 α ⊗ₜ[S] u α) := by
        simp only [Pi.add_apply, TensorProduct.add_tmul, Finset.sum_add_distrib]
        abel
      rw [e]
      exact J.add_mem hy1 hy2
  have gsurj : Function.Surjective g := by
    intro d
    obtain ⟨z, rfl⟩ := hπs d
    obtain ⟨y, hy⟩ := H2 z
    refine ⟨∑ α, y α ⊗ₜ[S] u α, ?_⟩
    rw [hg, map_sum]
    simp only [hΨ]
    exact hy.symm
  have gker : RingHom.ker (g : T ⊗[S] A1 →+* D) ≤ J := by
    intro p hp
    have hp' : g p = 0 := hp
    obtain ⟨y, hy⟩ := L p
    have h0 : g (∑ α, y α ⊗ₜ[S] u α) = 0 := by
      have := hJg _ hy
      rw [map_sub, hp', zero_sub, neg_eq_zero] at this
      exact this
    rw [hg, map_sum] at h0
    simp only [hΨ] at h0
    have hy0 := H3 y h0
    subst hy0
    simpa using hy
  have Jnil : IsNilpotent J := by
    obtain ⟨n, hn⟩ := hI1
    refine ⟨n, ?_⟩
    show I1.map inR ^ n = 0
    rw [← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot, Ideal.zero_eq_bot]
  have gnil : IsNilpotent (RingHom.ker (g : T ⊗[S] A1 →+* D)) := by
    obtain ⟨n, hn⟩ := Jnil
    refine ⟨n, ?_⟩
    have h := Ideal.pow_right_mono gker n
    rw [hn, Ideal.zero_eq_bot] at h
    rw [Ideal.zero_eq_bot]
    exact le_bot_iff.mp h
  let χ : M →ₐ[MvPolynomial (Fin l) A1] T ⊗[S] A1 :=
    Algebra.FormallySmooth.liftOfSurjective πR g gsurj gnil
  have hχ : ∀ z, g (χ z) = π z := fun z =>
    Algebra.FormallySmooth.liftOfSurjective_apply πR g gsurj gnil z
  have hΨχ : ∀ z, Ψ (χ z) = z := by
    have e : ΨR.comp χ = AlgHom.id _ M :=
      Algebra.FormallyUnramified.ext' π hπn _ _ (fun z => by
        show π (Ψ (χ z)) = π z
        exact hχ z)
    intro z
    exact AlgHom.congr_fun e z
  have hχaM : ∀ a, χ (aM a) = 1 ⊗ₜ a := by
    intro a
    have e := χ.commutes (MvPolynomial.C a)
    simp only [RingHom.algebraMap_toAlgebra, eval₂Hom_C] at e
    exact e
  letI iSXP : Algebra (MvPolynomial (Fin l) S) (T ⊗[S] A1) :=
    (Algebra.TensorProduct.includeLeftRingHom.comp (eval₂Hom aT βT)).toAlgebra
  letI iSXT : Algebra (MvPolynomial (Fin l) S) T := (eval₂Hom aT βT).toAlgebra
  haveI : Algebra.Etale (MvPolynomial (Fin l) S) T := hT
  have hcomm2 : ((χ : M →+* T ⊗[S] A1).comp can).comp (eval₂Hom aT βT) =
      Algebra.TensorProduct.includeLeftRingHom.comp (eval₂Hom aT βT) := by
    apply MvPolynomial.ringHom_ext
    · intro s
      simp only [RingHom.comp_apply, eval₂Hom_C, RingHom.coe_coe]
      rw [hcan s, hχaM, Algebra.TensorProduct.includeLeftRingHom_apply]
      have := key s 1 1
      simpa using this
    · intro j
      simp only [RingHom.comp_apply, eval₂Hom_X', RingHom.coe_coe]
      have e := χ.commutes (MvPolynomial.X j)
      simp only [RingHom.algebraMap_toAlgebra, eval₂Hom_X'] at e
      rw [e, Algebra.TensorProduct.includeLeftRingHom_apply]
  let g1 : T →ₐ[MvPolynomial (Fin l) S] T ⊗[S] A1 :=
    { Algebra.TensorProduct.includeLeftRingHom with commutes' := fun p => rfl }
  let g2 : T →ₐ[MvPolynomial (Fin l) S] T ⊗[S] A1 :=
    { (χ : M →+* T ⊗[S] A1).comp can with commutes' := fun p => RingHom.congr_fun hcomm2 p }
  have g21 : g2 = g1 :=
    Algebra.FormallyUnramified.ext' (g : T ⊗[S] A1 →+* D) gnil g2 g1 (fun t => by
      show g (χ (can t)) = g (t ⊗ₜ 1)
      rw [hχ, hg, hΨ, map_one, mul_one])
  have hχcan : ∀ t, χ (can t) = t ⊗ₜ 1 := fun t => AlgHom.congr_fun g21 t
  have hχΨ : ∀ p, χ (Ψ p) = p := by
    intro p
    induction p using TensorProduct.induction_on with
    | zero => simp
    | tmul t a =>
      rw [hΨ, map_mul, hχcan, hχaM, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add p1 p2 h1 h2 => rw [map_add, map_add, h1, h2]
  have hli : LinearIndependent S c := by
    rw [Fintype.linearIndependent_iff]
    intro g0 hg0 i
    obtain ⟨y, -, huniq⟩ := hc 0
    have h1 := huniq g0 (by
      rw [← hg0]
      exact Finset.sum_congr rfl (fun j _ => Algebra.smul_def _ _))
    have h2 := huniq 0 (by simp)
    exact congrFun (h1.trans h2.symm) i
  have hsp : ⊤ ≤ Submodule.span S (Set.range c) := by
    intro x _
    obtain ⟨y, hy, -⟩ := hc x
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨y, ?_⟩
    rw [hy]
    exact Finset.sum_congr rfl (fun j _ => Algebra.smul_def _ _)
  let b : Module.Basis (Fin N) S A1 := Module.Basis.mk hli hsp
  let TB : Module.Basis (Fin N) T (T ⊗[S] A1) := Algebra.TensorProduct.basis T b
  have hTB : ∀ j, TB j = 1 ⊗ₜ c j := fun j => by
    simp [TB, b, Algebra.TensorProduct.basis_apply]
  have hsumTB : ∀ y : Fin N → T, ∑ j, y j ⊗ₜ[S] c j = ∑ j, y j • TB j := by
    intro y
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hTB, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  intro z
  refine ⟨fun j => TB.repr (χ z) j, ?_, ?_⟩
  · have e : Ψ (∑ j, (TB.repr (χ z) j) ⊗ₜ[S] c j) = z := by
      rw [hsumTB, TB.sum_repr, hΨχ]
    refine e.symm.trans ?_
    rw [map_sum]
    simp only [hΨ]
  · intro y hy
    have e : Ψ (∑ j, y j ⊗ₜ[S] c j) = z := by
      rw [map_sum]
      simp only [hΨ]
      exact hy.symm
    have e2 : ∑ j, y j ⊗ₜ[S] c j = χ z := by rw [← e, hχΨ]
    rw [hsumTB] at e2
    funext j
    rw [← e2]
    exact (congrFun (TB.repr_sum_self y) j).symm

end

end FrobeniusTwist

end Desingularization.FunctorialResolution.GroupoidSmoothness
