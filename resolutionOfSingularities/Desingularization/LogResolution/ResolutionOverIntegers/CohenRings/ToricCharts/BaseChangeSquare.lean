import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.CompletedBaseChangeConstruction
open scoped TensorProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricCompletedBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension

theorem tensorProduct_equiv_of_baseChange_square {K K' S A A' B' : Type*} [CommRing K] [CommRing K'] [CommRing S] [CommRing A] [CommRing A']
    [CommRing B'] [Algebra K K'] [Algebra K S] (N : ℕ) (base : A →+* A') (φ : A →+* S ⧸ Ideal.span {((N : ℕ) : S)})
    (phi2 : A' →+* B') (psi : S ⧸ Ideal.span {((N : ℕ) : S)} →+* B') (κ' : K' →+* A') (rho : K' ⊗[K] S →+* B')
    (hNA : ((N : ℕ) : A) = 0) (hrho : Function.Surjective rho)
    (hker : ∀ x, rho x = 0 → x ∈ Ideal.span {((N : ℕ) : K' ⊗[K] S)})
    (hpsi : ∀ s, psi (Ideal.Quotient.mk _ s) = rho (1 ⊗ₜ s)) (hsq : psi.comp φ = phi2.comp base)
    (hκ : ∀ a, rho (a ⊗ₜ 1) = phi2 (κ' a)) :
    letI := base.toAlgebra
    letI := φ.toAlgebra
    (∀ k : K, κ' (algebraMap K K' k) ⊗ₜ[A] (1 : S ⧸ Ideal.span {((N : ℕ) : S)}) =
      (1 : A') ⊗ₜ (Ideal.Quotient.mk _ (algebraMap K S k))) →
    (∀ u v : A' →+* A' ⊗[A] (S ⧸ Ideal.span {((N : ℕ) : S)}), u.comp κ' = v.comp κ' → u.comp base = v.comp base → u = v) →
    ∃ E : A' ⊗[A] (S ⧸ Ideal.span {((N : ℕ) : S)}) →+* B',
      Function.Bijective E ∧ ∀ a b, E (a ⊗ₜ b) = phi2 a * psi b := by
  letI := base.toAlgebra
  letI := φ.toAlgebra
  intro hcomm hext
  letI iB : Algebra A B' := (phi2.comp base).toAlgebra
  obtain ⟨Fwd, hFwd⟩ : ∃ Fwd : A' ⊗[A] (S ⧸ Ideal.span {((N : ℕ) : S)}) →+* B',
      ∀ a b, Fwd (a ⊗ₜ b) = phi2 a * psi b := by
    let F1 : A' →ₐ[A] B' := { phi2 with commutes' := fun _ => rfl }
    let G1 : (S ⧸ Ideal.span {((N : ℕ) : S)}) →ₐ[A] B' := { psi with commutes' := fun a => RingHom.congr_fun hsq a }
    exact ⟨(Algebra.TensorProduct.lift F1 G1 (fun _ _ => Commute.all _ _)).toRingHom,
      fun a b => Algebra.TensorProduct.lift_tmul F1 G1 _ a b⟩
  letI iKT : Algebra K (A' ⊗[A] (S ⧸ Ideal.span {((N : ℕ) : S)})) :=
    ((Algebra.TensorProduct.includeRight (R := A) (A := A')).toRingHom.comp
      ((Ideal.Quotient.mk _).comp (algebraMap K S))).toAlgebra
  obtain ⟨g0, hg0⟩ : ∃ g0 : K' ⊗[K] S →+* A' ⊗[A] (S ⧸ Ideal.span {((N : ℕ) : S)}),
      ∀ a s, g0 (a ⊗ₜ s) = κ' a ⊗ₜ (Ideal.Quotient.mk _ s) := by
    let F0 : K' →ₐ[K] A' ⊗[A] (S ⧸ Ideal.span {((N : ℕ) : S)}) :=
      { (Algebra.TensorProduct.includeLeftRingHom (R := A) (B := S ⧸ Ideal.span {((N : ℕ) : S)})).comp κ' with
        commutes' := hcomm }
    let G0 : S →ₐ[K] A' ⊗[A] (S ⧸ Ideal.span {((N : ℕ) : S)}) :=
      { (Algebra.TensorProduct.includeRight (R := A) (A := A')).toRingHom.comp (Ideal.Quotient.mk _) with
        commutes' := fun _ => rfl }
    refine ⟨(Algebra.TensorProduct.lift F0 G0 (fun _ _ => Commute.all _ _)).toRingHom, fun a s => ?_⟩
    show F0 a * G0 s = _
    show (κ' a ⊗ₜ 1) * ((1 : A') ⊗ₜ Ideal.Quotient.mk _ s) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hNatCastTensorZero : ((N : ℕ) : A' ⊗[A] (S ⧸ Ideal.span {((N : ℕ) : S)})) = 0 := by
    rw [← map_natCast (algebraMap A (A' ⊗[A] (S ⧸ Ideal.span {((N : ℕ) : S)}))), hNA, map_zero]
  have hk : RingHom.ker rho ≤ RingHom.ker g0 := by
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.mp (hker x hx)
    rw [RingHom.mem_ker, map_mul, map_natCast, hNatCastTensorZero, mul_zero]
  let Inv := rho.liftOfSurjective hrho ⟨g0, hk⟩
  have hInv : ∀ x, Inv (rho x) = g0 x := fun x => RingHom.liftOfSurjective_comp_apply rho hrho ⟨g0, hk⟩ x
  have hsplit : ∀ (a : K') (s : S), a ⊗ₜ[K] s = (a ⊗ₜ 1) * (1 ⊗ₜ s) := fun a s => by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hsplit' : ∀ (a : A') (b : S ⧸ Ideal.span {((N : ℕ) : S)}), a ⊗ₜ[A] b = (a ⊗ₜ 1) * (1 ⊗ₜ b) := fun a b => by
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hFI : ∀ z, Fwd (Inv z) = z := by
    intro z
    obtain ⟨x, rfl⟩ := hrho z
    rw [hInv]
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a s =>
      rw [hg0, hFwd, hsplit, map_mul, hκ, hpsi]
    | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  have hIpsi : ∀ b, Inv (psi b) = 1 ⊗ₜ b := by
    intro b
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [hpsi, hInv, hg0, map_one]
  have hIphi : (Inv.comp phi2) = Algebra.TensorProduct.includeLeftRingHom := by
    refine hext _ _ (RingHom.ext fun a => ?_) (RingHom.ext fun a => ?_)
    · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, ← hκ, hInv, hg0,
        Algebra.TensorProduct.includeLeftRingHom_apply, map_one]
    · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, ← RingHom.comp_apply phi2, ← hsq,
        RingHom.comp_apply, hIpsi, Algebra.TensorProduct.includeLeftRingHom_apply]
      show _ = algebraMap A A' a ⊗ₜ[A] (1 : S ⧸ Ideal.span {((N : ℕ) : S)})
      rw [algebraMap_tmul_eq_one_tmul_mul, mul_one]
      rfl
  have hIF : ∀ t, Inv (Fwd t) = t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [hFwd, map_mul, hIpsi, ← RingHom.comp_apply Inv phi2, hIphi,
        Algebra.TensorProduct.includeLeftRingHom_apply, ← hsplit']
    | add x y hx hy => rw [map_add, map_add, hx, hy]
  exact ⟨Fwd, ⟨Function.LeftInverse.injective hIF, fun z => ⟨Inv z, hFI z⟩⟩, hFwd⟩

theorem flat_formallyEtale_and_mem_closure_of_baseChange_square {K K' S A A' B' : Type*} [CommRing K] [CommRing K'] [CommRing S] [CommRing A] [CommRing A']
    [CommRing B'] [Algebra K K'] [Algebra K S] (N : ℕ) (base : A →+* A') (φ : A →+* S ⧸ Ideal.span {((N : ℕ) : S)})
    (phi2 : A' →+* B') (psi : S ⧸ Ideal.span {((N : ℕ) : S)} →+* B') (κ' : K' →+* A') (rho : K' ⊗[K] S →+* B')
    (hNA : ((N : ℕ) : A) = 0) (hrho : Function.Surjective rho)
    (hker : ∀ x, rho x = 0 → x ∈ Ideal.span {((N : ℕ) : K' ⊗[K] S)})
    (hpsi : ∀ s, psi (Ideal.Quotient.mk _ s) = rho (1 ⊗ₜ s)) (hsq : psi.comp φ = phi2.comp base)
    (hκ : ∀ a, rho (a ⊗ₜ 1) = phi2 (κ' a)) :
    letI := base.toAlgebra
    letI := φ.toAlgebra
    (∀ k : K, κ' (algebraMap K K' k) ⊗ₜ[A] (1 : S ⧸ Ideal.span {((N : ℕ) : S)}) =
      (1 : A') ⊗ₜ (Ideal.Quotient.mk _ (algebraMap K S k))) →
    (∀ u v : A' →+* A' ⊗[A] (S ⧸ Ideal.span {((N : ℕ) : S)}), u.comp κ' = v.comp κ' → u.comp base = v.comp base → u = v) →
    (φ.Flat → phi2.Flat) ∧ (φ.FormallyEtale → phi2.FormallyEtale) ∧
      ∀ z : B', z ∈ AddSubmonoid.closure (Set.range fun ab : A' × (S ⧸ Ideal.span {((N : ℕ) : S)}) => phi2 ab.1 * psi ab.2) := by
  letI := base.toAlgebra
  letI := φ.toAlgebra
  intro hcomm hext
  obtain ⟨E, hE, hEt⟩ := tensorProduct_equiv_of_baseChange_square N base φ phi2 psi κ' rho hNA hrho hker hpsi hsq hκ hcomm hext
  have hphi : phi2 = E.comp (algebraMap A' (A' ⊗[A] (S ⧸ Ideal.span {((N : ℕ) : S)}))) := by
    ext a
    show phi2 a = E (a ⊗ₜ 1)
    rw [hEt, map_one, mul_one]
  refine ⟨fun h => ?_, fun h => ?_, fun z => ?_⟩
  · haveI : Module.Flat A (S ⧸ Ideal.span {((N : ℕ) : S)}) := h
    rw [hphi]
    exact RingHom.Flat.comp (RingHom.flat_algebraMap_iff.mpr inferInstance) (RingHom.Flat.of_bijective hE)
  · haveI : Algebra.FormallyEtale A (S ⧸ Ideal.span {((N : ℕ) : S)}) := RingHom.formallyEtale_algebraMap.mp h
    rw [hphi]
    exact RingHom.FormallyEtale.comp (RingHom.formallyEtale_algebraMap.mpr inferInstance)
      (FaceRetraction.formallyEtale_of_bijective _ hE)
  · obtain ⟨t, rfl⟩ := hE.2 z
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact zero_mem _
    | tmul a b => rw [hEt]; exact AddSubmonoid.subset_closure ⟨(a, b), rfl⟩
    | add x y hx hy => rw [map_add]; exact add_mem hx hy

end ToricCompletedBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
