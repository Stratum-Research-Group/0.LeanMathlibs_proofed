import LargeCharacteristic.Mixed.LogGerm.DropDefs

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.Mixed

section DropStratum

private theorem logDropExt_ringHom_extend {R S Ω : Type*} [CommRing R] [CommRing S] [Field Ω]
    [IsAlgClosed Ω] (f : R →+* S) (hf : f.IsIntegral) (φ : R →+* Ω)
    (hker : RingHom.ker f ≤ RingHom.ker φ) : ∃ ψ : S →+* Ω, ψ.comp f = φ := by
  let := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf⟩
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker φ)
    (⊥ : Ideal S) (show RingHom.ker f ≤ RingHom.ker φ from hker)
  let p := Q.under R
  change p = RingHom.ker φ at hQp
  have : p.IsPrime := Ideal.IsPrime.under R Q
  let φ' : R ⧸ p →+* Ω := Ideal.Quotient.lift p φ (fun a ha => by
    rw [hQp] at ha; exact ha)
  have hφ' : Function.Injective φ' := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Ideal.Quotient.eq_zero_iff_mem, hQp]
    exact hx
  let : Algebra (R ⧸ p) Ω := φ'.toAlgebra
  have : Module.IsTorsionFree (R ⧸ p) Ω :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 hφ'
  have : Module.IsTorsionFree (R ⧸ p) (S ⧸ Q) :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 Ideal.algebraMap_quotient_injective
  have : Algebra.IsAlgebraic (R ⧸ p) (S ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let l : (S ⧸ Q) →ₐ[R ⧸ p] Ω := IsAlgClosed.lift
  refine ⟨(l : (S ⧸ Q) →+* Ω).comp (Ideal.Quotient.mk Q), ?_⟩
  ext a
  have h1 : (Ideal.Quotient.mk Q) (f a) =
      algebraMap (R ⧸ p) (S ⧸ Q) (Ideal.Quotient.mk p a) := rfl
  simp only [RingHom.coe_comp, Function.comp_apply, h1, AlgHom.coe_toRingHom, AlgHom.commutes]
  rfl

theorem dropStratum_exists_extension {A B Ω : Type*} [CommRing A] [CommRing B] [Field Ω]
    [IsAlgClosed Ω] [Algebra A B] [Algebra.IsIntegral A B] (ρ : A →+* Ω) (b : B) (θ : Ω)
    (hθ : ∀ Q : Polynomial A, IsNilpotent (Polynomial.aeval b Q) → Polynomial.eval₂ ρ θ Q = 0) :
    ∃ σ : B →+* Ω, σ.comp (algebraMap A B) = ρ ∧ σ b = θ := by
  have hint : ((Polynomial.aeval b : Polynomial A →ₐ[A] B) : Polynomial A →+* B).IsIntegral := by
    have hc : ((Polynomial.aeval b : Polynomial A →ₐ[A] B) : Polynomial A →+* B).comp
        (Polynomial.C : A →+* Polynomial A) = algebraMap A B := by
      ext a; simp
    apply RingHom.IsIntegral.tower_top (f := (Polynomial.C : A →+* Polynomial A))
    rw [hc]
    exact fun x => Algebra.IsIntegral.isIntegral x
  obtain ⟨σ, hσ⟩ := logDropExt_ringHom_extend _ hint (Polynomial.eval₂RingHom ρ θ) (by
    intro Q hQ
    rw [RingHom.mem_ker] at hQ ⊢
    exact hθ Q (by rw [show Polynomial.aeval b Q = 0 from hQ]; exact IsNilpotent.zero))
  refine ⟨σ, ?_, ?_⟩
  · ext a
    have := congrArg (fun F => F (Polynomial.C a)) hσ
    simpa using this
  · have := congrArg (fun F => F Polynomial.X) hσ
    simpa using this

private theorem logDropExt_factorPow_evalₐ {L : Type*} [CommRing L] (I : Ideal L) {m n : ℕ}
    (hle : m ≤ n) (x : AdicCompletion I L) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I n x) =
      AdicCompletion.evalₐ I m x := by
  obtain ⟨a, rfl⟩ := AdicCompletion.mk_surjective I L x
  simp only [AdicCompletion.evalₐ_mk]
  have h := a.property hle
  rw [SModEq.sub_mem] at h
  simp only [Ideal.Quotient.factorPow, Ideal.Quotient.factor_mk]
  rw [Ideal.Quotient.eq]
  have h' : a.val n - a.val m ∈ I ^ m := by
    have := (I ^ m).neg_mem (by simpa [smul_eq_mul, Ideal.mul_top] using h)
    simpa using this
  simpa using h'

private theorem logDropExt_adicLift {L C : Type*} [CommRing L] [CommRing C] (I : Ideal L)
    (J : Ideal C) [IsAdicComplete J C] (g : L →+* C) (hg : I ≤ J.comap g) :
    ∃ G : AdicCompletion I L →+* C, G.comp (algebraMap L (AdicCompletion I L)) = g := by
  have hn : ∀ n : ℕ, I ^ n ≤ (J ^ n).comap g := fun n =>
    (Ideal.pow_right_mono hg n).trans (Ideal.le_comap_pow g n)
  let f : (n : ℕ) → AdicCompletion I L →+* C ⧸ J ^ n := fun n =>
    (Ideal.quotientMap (J ^ n) g (hn n)).comp
      (AdicCompletion.evalₐ I n : AdicCompletion I L →+* L ⧸ I ^ n)
  have hf : ∀ {m n : ℕ} (hle : m ≤ n), (Ideal.Quotient.factorPow J hle).comp (f n) = f m := by
    intro m n hle
    ext x
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I n x)
    have hm : AdicCompletion.evalₐ I m x = Ideal.Quotient.mk (I ^ m) y := by
      rw [← logDropExt_factorPow_evalₐ I hle x, ← hy]
      rfl
    simp only [f, RingHom.coe_comp, Function.comp_apply, AlgHom.coe_toRingHom, hm, ← hy,
      Ideal.quotientMap_mk]
    rfl
  refine ⟨IsAdicComplete.liftRingHom J f hf, ?_⟩
  apply DFunLike.coe_injective
  apply IsHausdorff.funext' J
  intro n x
  simp only [RingHom.coe_comp, Function.comp_apply, IsAdicComplete.mk_liftRingHom]
  simp [f, AdicCompletion.algebraMap_apply]

theorem dropStratum_completion_lift {B : Type u} [CommRing B] {C : Type*} [CommRing C]
    [IsLocalRing C] (hC : IsAdicComplete (maximalIdeal C) C) (P : Ideal B) [P.IsPrime]
    (f : B →+* C) (hf : (maximalIdeal C).comap f = P) :
    ∃ F : logCompletion (Localization.AtPrime P) →+* C, ∀ b : B,
      F (algebraMap (Localization.AtPrime P) (logCompletion (Localization.AtPrime P))
        (algebraMap B (Localization.AtPrime P) b)) = f b := by
  have := hC
  have hu : ∀ s : P.primeCompl, IsUnit (f s) := by
    intro s
    by_contra h
    have : (s : B) ∈ (maximalIdeal C).comap f := by
      simpa [Ideal.mem_comap] using (mem_maximalIdeal _).2 h
    rw [hf] at this
    exact s.2 this
  let g : Localization.AtPrime P →+* C := IsLocalization.lift (M := P.primeCompl) hu
  have hgf : g.comp (algebraMap B (Localization.AtPrime P)) = f := IsLocalization.lift_comp hu
  have hg : maximalIdeal (Localization.AtPrime P) ≤ (maximalIdeal C).comap g := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_le_iff_le_comap, Ideal.comap_comap,
      hgf, hf]
  obtain ⟨G, hG⟩ := logDropExt_adicLift _ (maximalIdeal C) g hg
  refine ⟨G, fun b => ?_⟩
  have h1 := congrArg (fun F => F (algebraMap B (Localization.AtPrime P) b)) hG
  have h2 := congrArg (fun F => F b) hgf
  simp only [RingHom.coe_comp, Function.comp_apply] at h1 h2
  rw [h1, h2]

end DropStratum

end LargeCharacteristic.Mixed

end
