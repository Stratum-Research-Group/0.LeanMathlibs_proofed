import Desingularization.FunctorialResolution.GroupoidSmoothness.PowerAdjoin.PowerAdjoin
open TensorProduct MvPolynomial

universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

noncomputable section

namespace PowerAdjoin

private theorem exists_section_aux {R P M D : Type u} [CommRing R] [CommRing P] [CommRing M]
    [CommRing D] (gP : R →+* P) (gM : R →+* M) (hgM : gM.Etale) (φ : P →+* M)
    (hφ : φ.comp gP = gM) (π : M →+* D) (hπn : IsNilpotent (RingHom.ker π))
    (hs : Function.Surjective (π.comp φ)) (hk : IsNilpotent (RingHom.ker (π.comp φ))) :
    ∃ ψ : M →+* P, φ.comp ψ = RingHom.id M ∧ ψ.comp gM = gP := by
  letI : Algebra R P := gP.toAlgebra
  letI : Algebra R M := gM.toAlgebra
  letI : Algebra R D := (π.comp gM).toAlgebra
  haveI : Algebra.Etale R M := hgM
  let φ' : P →ₐ[R] M :=
    { φ with commutes' := fun r => (DFunLike.congr_fun hφ r :) }
  let π' : M →ₐ[R] D := { π with commutes' := fun r => rfl }
  obtain ⟨ψ, h1, h2⟩ := FrobeniusTwist.exists_section_of_nilpotent φ' π' hπn hs hk
  refine ⟨ψ.toRingHom, ?_, ?_⟩
  · ext z
    exact DFunLike.congr_fun h1 z
  · ext r
    exact ψ.commutes r

private theorem ringHom_eq_of_etale_of_nilpotent {R T P C : Type u} [CommRing R] [CommRing T]
    [CommRing P] [CommRing C] (g : R →+* T) (hg : g.Etale) (j1 j2 : T →+* P)
    (hj : j1.comp g = j2.comp g) (f : P →+* C) (hf : IsNilpotent (RingHom.ker f))
    (h : ∀ y, f (j1 y) = f (j2 y)) : j1 = j2 := by
  letI : Algebra R T := g.toAlgebra
  letI : Algebra R P := (j1.comp g).toAlgebra
  haveI : Algebra.Etale R T := hg
  let j1' : T →ₐ[R] P := { j1 with commutes' := fun r => rfl }
  let j2' : T →ₐ[R] P :=
    { j2 with commutes' := fun r => ((DFunLike.congr_fun hj r).symm :) }
  have := Algebra.FormallyUnramified.ext' f hf j1' j2' h
  ext y
  exact DFunLike.congr_fun this y

theorem bijective_expansion_of_nilpotent_kernel {S T A1 M D : Type u} [CommRing S] [CommRing T] [CommRing A1] [CommRing M] [CommRing D]
    {l : ℕ} {ι : Type*} [Fintype ι]
    (κ : S →+* A1) (aT : S →+* T) (aM : A1 →+* M) (can : T →+* M) (βT : Fin l → T)
    (hcan : ∀ s, can (aT s) = aM (κ s)) (hT : (eval₂Hom aT βT).Etale)
    (hM : (eval₂Hom aM (fun j => can (βT j))).Etale)
    (π : M →+* D) (hπs : Function.Surjective π) (hπn : IsNilpotent (RingHom.ker π))
    (I1 : Ideal A1) (hI1 : IsNilpotent I1) (hI1π : ∀ i ∈ I1, π (aM i) = 0) (u : ι → A1)
    (H1 : ∀ x : A1, ∃ s : ι → S, x - ∑ α, κ (s α) * u α ∈ I1)
    (H2 : ∀ z : M, ∃ y : ι → T, π z = π (∑ α, can (y α) * aM (u α)))
    (H3 : ∀ y : ι → T, π (∑ α, can (y α) * aM (u α)) = 0 → y = 0) :
    letI : Algebra S A1 := κ.toAlgebra
    letI : Algebra S T := aT.toAlgebra
    letI : Algebra S M := (aM.comp κ).toAlgebra
    ∀ (aMS' : A1 →ₐ[S] M) (canS' : T →ₐ[S] M), (∀ x, aMS' x = aM x) → (∀ y, canS' y = can y) →
      Function.Bijective (Algebra.TensorProduct.productMap aMS' canS') := by
  letI : Algebra S A1 := κ.toAlgebra
  letI : Algebra S T := aT.toAlgebra
  letI : Algebra S M := (aM.comp κ).toAlgebra
  intro aMS' canS' haMS hcanS
  let φ := Algebra.TensorProduct.productMap aMS' canS'
  have hφ : ∀ x y, φ (x ⊗ₜ y) = aM x * can y := by
    intro x y
    simp only [φ, Algebra.TensorProduct.productMap_apply_tmul, haMS, hcanS]
  let J : Ideal (A1 ⊗[S] T) := I1.map (Algebra.TensorProduct.includeLeft : A1 →ₐ[S] A1 ⊗[S] T)
  have hspan : ∀ w : A1 ⊗[S] T, ∃ y : ι → T, w - ∑ α, u α ⊗ₜ[S] y α ∈ J := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul x y0 =>
      obtain ⟨s, hs⟩ := H1 x
      refine ⟨fun α => aT (s α) * y0, ?_⟩
      have e1 : x ⊗ₜ[S] y0 - ∑ α, u α ⊗ₜ[S] (aT (s α) * y0) =
          (x - ∑ α, κ (s α) * u α) ⊗ₜ[S] y0 := by
        rw [TensorProduct.sub_tmul, TensorProduct.sum_tmul]
        congr 1
        refine Finset.sum_congr rfl fun α _ => ?_
        rw [show κ (s α) * u α = s α • u α from (Algebra.smul_def _ _).symm,
          TensorProduct.smul_tmul, Algebra.smul_def]
        rfl
      have e2 : (x - ∑ α, κ (s α) * u α) ⊗ₜ[S] y0 =
          Algebra.TensorProduct.includeLeft (S := S) (x - ∑ α, κ (s α) * u α) * ((1 : A1) ⊗ₜ[S] y0) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [e1, e2]
      exact J.mul_mem_right _ (Ideal.mem_map_of_mem _ hs)
    | add w w' hw hw' =>
      obtain ⟨y, hy⟩ := hw
      obtain ⟨y', hy'⟩ := hw'
      refine ⟨y + y', ?_⟩
      convert J.add_mem hy hy' using 1
      simp only [Pi.add_apply, TensorProduct.tmul_add, Finset.sum_add_distrib]
      abel
  have hJ : J ≤ RingHom.ker (π.comp φ.toRingHom) := by
    refine Ideal.map_le_iff_le_comap.2 fun i hi => ?_
    simp only [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, Algebra.TensorProduct.includeLeft_apply]
    rw [hφ, map_one, mul_one]
    exact hI1π i hi
  have hker : RingHom.ker (π.comp φ.toRingHom) ≤ J := by
    intro w hw
    obtain ⟨y, hy⟩ := hspan w
    have h0 := hJ hy
    rw [RingHom.mem_ker] at hw h0
    have hy0 : y = 0 := by
      apply H3
      rw [map_sub, hw, zero_sub, neg_eq_zero] at h0
      simpa [map_sum, hφ, mul_comm] using h0
    simpa [hy0] using hy
  have hJn : IsNilpotent J := by
    obtain ⟨n, hn⟩ := hI1
    exact ⟨n, by show (I1.map _) ^ n = 0; rw [← Ideal.map_pow, hn, Ideal.zero_eq_bot, Ideal.map_bot]; rfl⟩
  have hkn : IsNilpotent (RingHom.ker (π.comp φ.toRingHom)) := by
    obtain ⟨n, hn⟩ := hJn
    exact ⟨n, le_bot_iff.1 ((Ideal.pow_right_mono hker n).trans hn.le)⟩
  have hsurj : Function.Surjective (π.comp φ.toRingHom) := by
    intro d
    obtain ⟨z, rfl⟩ := hπs d
    obtain ⟨y, hy⟩ := H2 z
    refine ⟨∑ α, u α ⊗ₜ[S] y α, ?_⟩
    simp [map_sum, hφ, hy, mul_comm]
  let gM : MvPolynomial (Fin l) A1 →+* M := eval₂Hom aM (fun j => can (βT j))
  let gP : MvPolynomial (Fin l) A1 →+* A1 ⊗[S] T :=
    eval₂Hom (Algebra.TensorProduct.includeLeftRingHom) (fun j => (1 : A1) ⊗ₜ[S] βT j)
  have hφg : φ.toRingHom.comp gP = gM := by
    apply MvPolynomial.ringHom_ext
    · intro x
      simp [gP, gM, hφ]
    · intro j
      simp [gP, gM, hφ]
  obtain ⟨ψ, hψ1, hψ2⟩ := exists_section_aux gP gM hM φ.toRingHom hφg π hπn hsurj hkn
  have hψC : ∀ x, ψ (aM x) = x ⊗ₜ[S] (1 : T) := by
    intro x
    have := DFunLike.congr_fun hψ2 (MvPolynomial.C x)
    simpa [gP, gM] using this
  have hψX : ∀ j, ψ (can (βT j)) = (1 : A1) ⊗ₜ[S] βT j := by
    intro j
    have := DFunLike.congr_fun hψ2 (MvPolynomial.X j)
    simpa [gP, gM] using this
  have hcanψ : (Algebra.TensorProduct.includeRight : T →ₐ[S] A1 ⊗[S] T).toRingHom = ψ.comp can := by
    refine ringHom_eq_of_etale_of_nilpotent (eval₂Hom aT βT) hT _ _ ?_ (π.comp φ.toRingHom) hkn ?_
    · apply MvPolynomial.ringHom_ext
      · intro s
        simp only [RingHom.comp_apply, eval₂Hom_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Algebra.TensorProduct.includeRight_apply, hcan, hψC]
        rw [show κ s = s • (1 : A1) from by rw [Algebra.smul_def, mul_one]; rfl,
          TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        rfl
      · intro j
        simp only [RingHom.comp_apply, eval₂Hom_X', AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          Algebra.TensorProduct.includeRight_apply, hψX]
    · intro y
      have := DFunLike.congr_fun hψ1 (can y)
      simp only [RingHom.comp_apply, RingHom.id_apply] at this
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply, hφ, map_one, one_mul]
      rw [show φ (ψ (can y)) = can y from this]
  have hψφ : ∀ w, ψ (φ w) = w := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      have hy : ψ (can y) = (1 : A1) ⊗ₜ[S] y := (DFunLike.congr_fun hcanψ y).symm
      rw [hφ, map_mul, hψC, hy, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    | add w w' hw hw' => rw [map_add, map_add, hw, hw']
  constructor
  · intro w w' h
    rw [← hψφ w, ← hψφ w']
    exact congrArg ψ h
  · intro z
    exact ⟨ψ z, DFunLike.congr_fun hψ1 z⟩

end PowerAdjoin

private theorem etale_aeval_append {k A0 B0 : Type u} [Field k] [CommRing A0] [Algebra k A0]
    [CommRing B0] [Algebra k B0] {d l : ℕ} (x : Fin d → A0)
    (hx : (aeval (R := k) x : MvPolynomial (Fin d) k →+* A0).Etale) (a0 : A0 →ₐ[k] B0) (β : Fin l → B0)
    (hβ : (eval₂Hom (a0 : A0 →+* B0) β).Etale) :
    (aeval (R := k) (Fin.append (fun i => a0 (x i)) β) : MvPolynomial (Fin (d + l)) k →+* B0).Etale := by
  let e : Fin (d + l) ≃ Fin l ⊕ Fin d := finSumFinEquiv.symm.trans (Equiv.sumComm _ _)
  let iso : MvPolynomial (Fin (d + l)) k ≃ₐ[k] MvPolynomial (Fin l) (MvPolynomial (Fin d) k) :=
    (MvPolynomial.renameEquiv k e).trans (MvPolynomial.sumAlgEquiv k (Fin l) (Fin d))
  let g1 : MvPolynomial (Fin l) (MvPolynomial (Fin d) k) →+* MvPolynomial (Fin l) A0 :=
    MvPolynomial.map (aeval (R := k) x : MvPolynomial (Fin d) k →+* A0)
  have hg : ((eval₂Hom (a0 : A0 →+* B0) β).comp g1).Etale :=
    RingHom.Etale.stableUnderComposition _ _ (FrobeniusTwist.etale_mvPolynomial_map l _ hx) hβ
  have heq : (aeval (R := k) (Fin.append (fun i => a0 (x i)) β) : MvPolynomial (Fin (d + l)) k →+* B0) =
      ((eval₂Hom (a0 : A0 →+* B0) β).comp g1).comp
        (iso : MvPolynomial (Fin (d + l)) k →+* MvPolynomial (Fin l) (MvPolynomial (Fin d) k)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [iso, g1]
    · intro i
      refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
        simp [iso, g1, e]
  rw [heq]
  exact RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective iso.bijective) hg

private theorem powerAdjoin_expansion (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime]
    [CharP k p] {B : Type u} [CommRing B] [Algebra k B] (J : Ideal B) (e l : ℕ) (β : Fin l → B)
    (y : B ⧸ J) (hy : y ∈ powerAdjoinSubalgebra k J (p ^ e) l β) :
    ∃ b : (Fin l → Fin (p ^ e)) → B ⧸ J,
      y = ∑ g, b g ^ (p ^ e) * ∏ j, (Ideal.Quotient.mk J (β j)) ^ (g j : ℕ) := by
  letI : Algebra (MvPolynomial (Fin l) k) (B ⧸ J) :=
    (aeval (R := k) fun j => Ideal.Quotient.mk J (β j) : MvPolynomial (Fin l) k →+* B ⧸ J).toAlgebra
  have hX : ∀ j, algebraMap (MvPolynomial (Fin l) k) (B ⧸ J) (X j) = Ideal.Quotient.mk J (β j) :=
    fun j => by simp [RingHom.algebraMap_toAlgebra]
  suffices h : RelativeFrobenius.HasFrobeniusExpansion k p l e y by
    obtain ⟨c, hc⟩ := h
    exact ⟨c, by simpa only [hX] using hc⟩
  rw [powerAdjoinSubalgebra.eq_1] at hy
  induction hy using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with ⟨w, rfl⟩ | ⟨j, rfl⟩
    · have := RelativeFrobenius.hasFrobeniusExpansion_term k p l e (B := B ⧸ J) w 0
      simpa using this
    · have := RelativeFrobenius.hasFrobeniusExpansion_algebraMap k p l e (B := B ⧸ J) (X j)
      rwa [hX] at this
  | algebraMap r =>
    have := RelativeFrobenius.hasFrobeniusExpansion_algebraMap k p l e (B := B ⧸ J) (C r)
    simpa [RingHom.algebraMap_toAlgebra] using this
  | add x z _ _ hx hz => exact RelativeFrobenius.hasFrobeniusExpansion_add k p l e hx hz
  | mul x z _ _ hx hz => exact RelativeFrobenius.hasFrobeniusExpansion_mul k p l e hx hz

private theorem side_bijective (k : Type u) [Field k] [PerfectField k] (p : ℕ) [Fact p.Prime]
    [CharP k p] (e m : ℕ) (hm : 0 < m) {A : Type u} [CommRing A] [Algebra k A] (IS : Ideal A)
    (d : ℕ) (t : Fin d → A)
    (ht : (aeval (R := k) fun i => Ideal.Quotient.mk IS (t i) : MvPolynomial (Fin d) k →+* A ⧸ IS).Etale)
    (κ : powerSubalgebra k IS (p ^ e) →ₐ[k] A ⧸ IS ^ m)
    (hκ : ∀ (x : A) (h : Ideal.Quotient.mk IS x ^ p ^ e ∈ powerSubalgebra k IS (p ^ e)),
      κ ⟨_, h⟩ = Ideal.Quotient.mk (IS ^ m) (x ^ p ^ e))
    {B : Type u} [CommRing B] [Algebra k B] (J : Ideal B) (a0 : A →ₐ[k] B)
    (ha0 : Ideal.map a0 IS = J) (l : ℕ) (β : Fin l → B) (hβ : (eval₂Hom (a0 : A →+* B) β).Etale)
    (aM0 : A ⧸ IS ^ m →ₐ[k] B ⧸ J ^ m)
    (haM0 : ∀ x, aM0 (Ideal.Quotient.mk (IS ^ m) x) = Ideal.Quotient.mk (J ^ m) (a0 x))
    (aT0 : powerSubalgebra k IS (p ^ e) →ₐ[k] powerAdjoinSubalgebra k J (p ^ e) l β)
    (hT0 : (eval₂Hom (aT0 : powerSubalgebra k IS (p ^ e) →+* powerAdjoinSubalgebra k J (p ^ e) l β)
      (powerAdjoinSubalgebra.coordinate k J (p ^ e) l β)).Etale)
    (can : powerAdjoinSubalgebra k J (p ^ e) l β →ₐ[k] B ⧸ J ^ m)
    (hcan : can.comp aT0 = aM0.comp κ)
    (h7 : ∀ i, can (powerAdjoinSubalgebra.coordinate k J (p ^ e) l β i) =
      Ideal.Quotient.mk (J ^ m) (β i))
    (h8 : ∀ (y : B) (h : Ideal.Quotient.mk J y ^ p ^ e ∈ powerAdjoinSubalgebra k J (p ^ e) l β),
      can ⟨_, h⟩ = Ideal.Quotient.mk (J ^ m) (y ^ p ^ e)) :
    letI : Algebra (powerSubalgebra k IS (p ^ e)) (A ⧸ IS ^ m) :=
      (κ : powerSubalgebra k IS (p ^ e) →+* A ⧸ IS ^ m).toAlgebra
    letI : Algebra (powerSubalgebra k IS (p ^ e)) (powerAdjoinSubalgebra k J (p ^ e) l β) :=
      (aT0 : powerSubalgebra k IS (p ^ e) →+* powerAdjoinSubalgebra k J (p ^ e) l β).toAlgebra
    letI : Algebra (powerSubalgebra k IS (p ^ e)) (B ⧸ J ^ m) :=
      ((aM0 : A ⧸ IS ^ m →+* B ⧸ J ^ m).comp (κ : powerSubalgebra k IS (p ^ e) →+* A ⧸ IS ^ m)).toAlgebra
    ∀ (aMS : A ⧸ IS ^ m →ₐ[powerSubalgebra k IS (p ^ e)] B ⧸ J ^ m)
      (canS : powerAdjoinSubalgebra k J (p ^ e) l β →ₐ[powerSubalgebra k IS (p ^ e)] B ⧸ J ^ m),
      (∀ x, aMS x = aM0 x) → (∀ y, canS y = can y) →
        Function.Bijective (Algebra.TensorProduct.productMap aMS canS) := by
  have hm0 : m ≠ 0 := hm.ne'
  have hq0 : p ^ e ≠ 0 := pow_ne_zero _ (Fact.out : p.Prime).ne_zero
  have hJa : Ideal.map (a0 : A →+* B) IS = J := ha0
  let π : B ⧸ J ^ m →+* B ⧸ J := Ideal.Quotient.factor (Ideal.pow_le_self hm0)
  have hπmk : ∀ y, π (Ideal.Quotient.mk (J ^ m) y) = Ideal.Quotient.mk J y :=
    fun y => Ideal.Quotient.factor_mk _ _
  let u : (Fin d → Fin (p ^ e)) → A ⧸ IS ^ m :=
    fun α => Ideal.Quotient.mk (IS ^ m) (∏ i, t i ^ (α i : ℕ))
  let app : Fin (d + l) → B ⧸ J :=
    Fin.append (fun i => Ideal.Quotient.mk J (a0 (t i))) (fun j => Ideal.Quotient.mk J (β j))
  let a0bar : A ⧸ IS →ₐ[k] B ⧸ J :=
    Ideal.Quotient.liftₐ IS ((Ideal.Quotient.mkₐ k J).comp a0) (fun x hx => by
      rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem, ← ha0]
      exact Ideal.mem_map_of_mem a0 hx)
  have hβbar : (eval₂Hom (a0bar : A ⧸ IS →+* B ⧸ J) (fun j => Ideal.Quotient.mk J (β j))).Etale := by
    have := PowerAdjoin.etale_quotientMap_of_map_eq (a0 : A →+* B) β hβ IS J hJa
    convert this using 2
    exact Ideal.Quotient.ringHom_ext (RingHom.ext fun x => rfl)
  have happ : (aeval (R := k) app : MvPolynomial (Fin (d + l)) k →+* B ⧸ J).Etale :=
    etale_aeval_append (fun i => Ideal.Quotient.mk IS (t i)) ht a0bar
      (fun j => Ideal.Quotient.mk J (β j)) hβbar
  have hA : ∀ z : A ⧸ IS, ∃! c : (Fin d → Fin (p ^ e)) → A ⧸ IS,
      z = ∑ α, c α ^ (p ^ e) * ∏ i, (Ideal.Quotient.mk IS (t i)) ^ (α i : ℕ) := by
    letI : Algebra (MvPolynomial (Fin d) k) (A ⧸ IS) :=
      (aeval (R := k) fun i => Ideal.Quotient.mk IS (t i) : MvPolynomial (Fin d) k →+* A ⧸ IS).toAlgebra
    haveI : Algebra.Etale (MvPolynomial (Fin d) k) (A ⧸ IS) := ht
    have := frobenius_basis_of_etale k (A ⧸ IS) p d e
    simpa [RingHom.algebraMap_toAlgebra] using this
  have hB : ∀ z : B ⧸ J, ∃! c : (Fin (d + l) → Fin (p ^ e)) → B ⧸ J,
      z = ∑ γ, c γ ^ (p ^ e) * ∏ i, app i ^ (γ i : ℕ) := by
    letI : Algebra (MvPolynomial (Fin (d + l)) k) (B ⧸ J) :=
      (aeval (R := k) app : MvPolynomial (Fin (d + l)) k →+* B ⧸ J).toAlgebra
    haveI : Algebra.Etale (MvPolynomial (Fin (d + l)) k) (B ⧸ J) := happ
    have := frobenius_basis_of_etale k (B ⧸ J) p (d + l) e
    simpa [RingHom.algebraMap_toAlgebra] using this
  have hπcan : ∀ y : powerAdjoinSubalgebra k J (p ^ e) l β, π (can y) = y := by
    suffices H : ∀ (y : B ⧸ J) (_ : y ∈ Algebra.adjoin k
        ((Set.range fun x : B ⧸ J => x ^ (p ^ e)) ∪ Set.range fun i => Ideal.Quotient.mk J (β i)))
        (hy : y ∈ powerAdjoinSubalgebra k J (p ^ e) l β), π (can ⟨y, hy⟩) = y by
      rintro ⟨y, hy⟩
      exact H y (by rwa [powerAdjoinSubalgebra.eq_1] at hy) hy
    intro y hy'
    induction hy' using Algebra.adjoin_induction with
    | mem x hx =>
      intro hy
      rcases hx with ⟨w, rfl⟩ | ⟨j, rfl⟩
      · obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective w
        rw [h8 w hy, hπmk, map_pow]
      · have : (⟨Ideal.Quotient.mk J (β j), hy⟩ : powerAdjoinSubalgebra k J (p ^ e) l β) =
            powerAdjoinSubalgebra.coordinate k J (p ^ e) l β j := by
          rw [powerAdjoinSubalgebra.coordinate.eq_1]
        rw [this, h7, hπmk]
    | algebraMap r =>
      intro hy
      have : (⟨algebraMap k (B ⧸ J) r, hy⟩ : powerAdjoinSubalgebra k J (p ^ e) l β) =
          algebraMap k _ r := rfl
      rw [this, AlgHom.commutes]
      exact hπmk (algebraMap k B r)
    | add x z hx hz ihx ihz =>
      intro hy
      have hx' : x ∈ powerAdjoinSubalgebra k J (p ^ e) l β := by
        rw [powerAdjoinSubalgebra.eq_1]; exact hx
      have hz' : z ∈ powerAdjoinSubalgebra k J (p ^ e) l β := by
        rw [powerAdjoinSubalgebra.eq_1]; exact hz
      have : (⟨x + z, hy⟩ : powerAdjoinSubalgebra k J (p ^ e) l β) = ⟨x, hx'⟩ + ⟨z, hz'⟩ := rfl
      rw [this, map_add, map_add, ihx hx', ihz hz']
    | mul x z hx hz ihx ihz =>
      intro hy
      have hx' : x ∈ powerAdjoinSubalgebra k J (p ^ e) l β := by
        rw [powerAdjoinSubalgebra.eq_1]; exact hx
      have hz' : z ∈ powerAdjoinSubalgebra k J (p ^ e) l β := by
        rw [powerAdjoinSubalgebra.eq_1]; exact hz
      have : (⟨x * z, hy⟩ : powerAdjoinSubalgebra k J (p ^ e) l β) = ⟨x, hx'⟩ * ⟨z, hz'⟩ := rfl
      rw [this, map_mul, map_mul, ihx hx', ihz hz']
  have H1 : ∀ x : A ⧸ IS ^ m, ∃ s : (Fin d → Fin (p ^ e)) → powerSubalgebra k IS (p ^ e),
      x - ∑ α, κ (s α) * u α ∈ IS.map (Ideal.Quotient.mk (IS ^ m)) := by
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨c, hc, -⟩ := hA (Ideal.Quotient.mk IS x)
    choose c' hc' using fun α => Ideal.Quotient.mk_surjective (c α)
    have hmem : ∀ α, Ideal.Quotient.mk IS (c' α) ^ p ^ e ∈ powerSubalgebra k IS (p ^ e) := by
      intro α
      rw [powerSubalgebra.eq_1]
      exact Algebra.subset_adjoin ⟨_, rfl⟩
    refine ⟨fun α => ⟨_, hmem α⟩, ?_⟩
    have e1 : Ideal.Quotient.mk (IS ^ m) x - ∑ α, κ ⟨_, hmem α⟩ * u α =
        Ideal.Quotient.mk (IS ^ m) (x - ∑ α, c' α ^ p ^ e * ∏ i, t i ^ (α i : ℕ)) := by
      simp only [hκ, u, map_sub, map_sum, map_mul]
    rw [e1]
    apply Ideal.mem_map_of_mem
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sum, sub_eq_zero, hc]
    simp [hc', map_prod, map_pow]
  have hI1π : ∀ i ∈ IS.map (Ideal.Quotient.mk (IS ^ m)), π (aM0 i) = 0 := by
    intro i hi
    have : IS.map (Ideal.Quotient.mk (IS ^ m)) ≤
        RingHom.ker (π.comp (aM0 : A ⧸ IS ^ m →+* B ⧸ J ^ m)) := by
      refine Ideal.map_le_iff_le_comap.2 fun x hx => ?_
      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, RingHom.coe_coe, haM0, hπmk,
        Ideal.Quotient.eq_zero_iff_mem, ← ha0]
      exact Ideal.mem_map_of_mem a0 hx
    exact this hi
  have hπu : ∀ α, π (aM0 (u α)) = ∏ i, (Ideal.Quotient.mk J (a0 (t i))) ^ (α i : ℕ) := by
    intro α
    simp only [u, haM0, hπmk, map_prod, map_pow]
  have hsplit : ∀ c : (Fin (d + l) → Fin (p ^ e)) → B ⧸ J,
      ∑ γ, c γ ^ (p ^ e) * ∏ i, app i ^ (γ i : ℕ) =
        ∑ α : Fin d → Fin (p ^ e), (∑ g : Fin l → Fin (p ^ e), c (Fin.append α g) ^ (p ^ e) *
          ∏ j, (Ideal.Quotient.mk J (β j)) ^ (g j : ℕ)) *
            ∏ i, (Ideal.Quotient.mk J (a0 (t i))) ^ (α i : ℕ) := by
    intro c
    rw [PowerAdjoin.sum_append]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [app]
    rw [PowerAdjoin.prod_append_pow]
    ring
  have H2 : ∀ z : B ⧸ J ^ m, ∃ y : (Fin d → Fin (p ^ e)) → powerAdjoinSubalgebra k J (p ^ e) l β,
      π z = π (∑ α, can (y α) * aM0 (u α)) := by
    intro z
    obtain ⟨c, hc, -⟩ := hB (π z)
    have hmem : ∀ α, (∑ g : Fin l → Fin (p ^ e), c (Fin.append α g) ^ (p ^ e) *
        ∏ j, (Ideal.Quotient.mk J (β j)) ^ (g j : ℕ)) ∈ powerAdjoinSubalgebra k J (p ^ e) l β := by
      intro α
      rw [powerAdjoinSubalgebra.eq_1]
      refine Subalgebra.sum_mem _ fun g _ => Subalgebra.mul_mem _ ?_
        (Subalgebra.prod_mem _ fun j _ => Subalgebra.pow_mem _ ?_ _)
      · exact Algebra.subset_adjoin (Set.mem_union_left _ ⟨_, rfl⟩)
      · exact Algebra.subset_adjoin (Set.mem_union_right _ ⟨j, rfl⟩)
    refine ⟨fun α => ⟨_, hmem α⟩, ?_⟩
    rw [hc, hsplit, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_mul, hπcan, hπu]
  have H3 : ∀ y : (Fin d → Fin (p ^ e)) → powerAdjoinSubalgebra k J (p ^ e) l β,
      π (∑ α, can (y α) * aM0 (u α)) = 0 → y = 0 := by
    intro y hy
    choose b hb using fun α => powerAdjoin_expansion k p J e l β (y α) (y α).2
    let c : (Fin (d + l) → Fin (p ^ e)) → B ⧸ J :=
      fun γ => b (fun i => γ (Fin.castAdd l i)) (fun j => γ (Fin.natAdd d j))
    have hcb : ∀ α g, c (Fin.append α g) = b α g := by
      intro α g
      simp [c, Fin.append_left, Fin.append_right]
    have h0 : (0 : B ⧸ J) = ∑ γ, c γ ^ (p ^ e) * ∏ i, app i ^ (γ i : ℕ) := by
      rw [hsplit, ← hy, map_sum]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_mul, hπcan, hπu, hb α]
      simp only [hcb]
    have h00 : (0 : B ⧸ J) = ∑ γ, (0 : (Fin (d + l) → Fin (p ^ e)) → B ⧸ J) γ ^ (p ^ e) *
        ∏ i, app i ^ (γ i : ℕ) := by
      simp [zero_pow hq0]
    obtain ⟨c0, _, huniq⟩ := hB 0
    have hc : c = 0 := (huniq c h0).trans (huniq 0 h00).symm
    funext α
    apply Subtype.ext
    have hb0 : ∀ g, b α g = 0 := fun g => by rw [← hcb, hc]; rfl
    rw [hb α]
    simp [hb0, zero_pow hq0]
  have hM : (eval₂Hom (aM0 : A ⧸ IS ^ m →+* B ⧸ J ^ m)
      (fun j => (can : powerAdjoinSubalgebra k J (p ^ e) l β →+* B ⧸ J ^ m)
        (powerAdjoinSubalgebra.coordinate k J (p ^ e) l β j))).Etale := by
    have := PowerAdjoin.etale_quotientMap_of_map_eq (a0 : A →+* B) β hβ (IS ^ m) (J ^ m)
      (by rw [Ideal.map_pow, hJa])
    convert this using 2
    · exact Ideal.Quotient.ringHom_ext (RingHom.ext fun x => by simp [haM0])
    · funext j
      exact h7 j
  have key := PowerAdjoin.bijective_expansion_of_nilpotent_kernel
    (S := powerSubalgebra k IS (p ^ e)) (T := powerAdjoinSubalgebra k J (p ^ e) l β)
    (A1 := A ⧸ IS ^ m) (M := B ⧸ J ^ m) (D := B ⧸ J) (ι := Fin d → Fin (p ^ e))
    (κ : powerSubalgebra k IS (p ^ e) →+* A ⧸ IS ^ m)
    (aT0 : powerSubalgebra k IS (p ^ e) →+* powerAdjoinSubalgebra k J (p ^ e) l β)
    (aM0 : A ⧸ IS ^ m →+* B ⧸ J ^ m) (can : powerAdjoinSubalgebra k J (p ^ e) l β →+* B ⧸ J ^ m)
    (powerAdjoinSubalgebra.coordinate k J (p ^ e) l β)
    (fun s => DFunLike.congr_fun hcan s) hT0 hM π (Ideal.Quotient.factor_surjective _)
    (PowerAdjoin.ker_factor_pow_isNilpotent J hm0) (IS.map (Ideal.Quotient.mk (IS ^ m)))
    (PowerAdjoin.map_quotient_pow_isNilpotent IS m) hI1π u H1 H2 H3
  exact key

theorem frobenius_twisted_etale_charts : FrobeniusTwistedEtaleCharts.{u} := by
  unfold FrobeniusTwistedEtaleCharts
  intro k _ _ p _ _ e m hm hme A _ _ _ IS hIS d t ht κ hκ B _ _ _ a b hab l β haβ hbβ aM bM haM hbM
  have hbasis := frobenius_twisted_etale_charts_basis.{u}
  unfold FrobeniusTwistedEtaleChartsBasis at hbasis
  obtain ⟨aT, bT, can, h1, h2, h3, h4, h5, h6, h7, h8, -⟩ :=
    hbasis k p e m hm hme A IS hIS d t ht κ hκ B a b hab l β haβ hbβ aM bM haM hbM
  refine ⟨aT, bT, can, h1, h2, h3, h4, h5, h6, h7, h8, ?_, ?_⟩
  · exact side_bijective k p e m hm IS d t ht κ (fun x _ => hκ x) (Ideal.map a IS) a rfl l β haβ
      aM haM aT h3 can h5 h7 (fun y _ => h8 y)
  · exact side_bijective k p e m hm IS d t ht κ (fun x _ => hκ x) (Ideal.map a IS) b hab.symm l β hbβ
      bM hbM bT h4 can h6 h7 (fun y _ => h8 y)

end

end Desingularization.FunctorialResolution.GroupoidSmoothness
