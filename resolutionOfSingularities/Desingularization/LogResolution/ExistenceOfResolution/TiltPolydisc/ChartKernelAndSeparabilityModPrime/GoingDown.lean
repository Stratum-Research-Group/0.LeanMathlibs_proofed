import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.DifferentialsAndFlatness
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.UnramifiedRange
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.GoingDown
open Polynomial

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.ker_minimal_over_of_localization {Λ S' B : Type*} [CommRing Λ] [CommRing S'] [CommRing B] [IsDomain B] [Algebra Λ S']
    [Algebra Λ B] (β : S' →ₐ[Λ] B) (e : S') (M : Submonoid S') (hM : ∀ m ∈ M, IsUnit (β m))
    (hker : ∀ y, β y = 0 ↔ ∃ m ∈ M, m * y ∈ Ideal.span {e}) :
    ∀ Q : Ideal S', Q.IsPrime → e ∈ Q → Q ≤ RingHom.ker β → RingHom.ker β ≤ Q := by
  intro Q hQ he hQk y hy
  obtain ⟨m, hm, hmy⟩ := (hker y).1 hy
  have hmQ : m * y ∈ Q := (Ideal.span_le.2 (by simpa using he)) hmy
  rcases hQ.mem_or_mem hmQ with h | h
  · exact absurd (hQk h) (by rw [RingHom.mem_ker]; exact (hM m hm).ne_zero)
  · exact h

section
variable {Λ S S' B : Type*} [CommRing Λ] [IsDomain Λ] [IsNoetherianRing Λ] [CommRing S] [CommRing S']
  [CommRing B] [IsDomain B] [Algebra Λ S] [Algebra Λ S'] [Algebra Λ B] {n : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.finiteType_of_aeval_finiteType (t' : Fin n → S') (hF : (MvPolynomial.aeval (R := Λ) t').toRingHom.FiniteType) :
    Algebra.FiniteType Λ S' := by
  letI := (MvPolynomial.aeval (R := Λ) t').toRingHom.toAlgebra
  have : Algebra.FiniteType (MvPolynomial (Fin n) Λ) S' := hF
  have : IsScalarTower Λ (MvPolynomial (Fin n) Λ) S' := IsScalarTower.of_algebraMap_eq (fun c => by
    change _ = MvPolynomial.aeval _ (MvPolynomial.C c)
    rw [MvPolynomial.aeval_C])
  exact Algebra.FiniteType.trans (S := MvPolynomial (Fin n) Λ) inferInstance inferInstance

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.hasGoingDown_of_aeval_formallyEtale (t' : Fin n → S')
    (hE : (MvPolynomial.aeval (R := Λ) t').toRingHom.FormallyEtale)
    (hF : (MvPolynomial.aeval (R := Λ) t').toRingHom.FiniteType) :
    letI := (MvPolynomial.aeval (R := Λ) t').toRingHom.toAlgebra
    Algebra.HasGoingDown (MvPolynomial (Fin n) Λ) S' ∧ Algebra.HasGoingDown Λ S' := by
  letI := (MvPolynomial.aeval (R := Λ) t').toRingHom.toAlgebra
  have : Algebra.FormallyEtale (MvPolynomial (Fin n) Λ) S' := hE
  have : Algebra.FiniteType (MvPolynomial (Fin n) Λ) S' := hF
  have : Module.Flat (MvPolynomial (Fin n) Λ) S' := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.flat_of_formallyEtale
  have : IsScalarTower Λ (MvPolynomial (Fin n) Λ) S' := IsScalarTower.of_algebraMap_eq (fun c => by
    change _ = MvPolynomial.aeval _ (MvPolynomial.C c)
    rw [MvPolynomial.aeval_C])
  have : Module.Flat Λ S' := Module.Flat.trans Λ (MvPolynomial (Fin n) Λ) S'
  exact ⟨inferInstance, inferInstance⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.algebraMap_mem_span_prime_of_eq_zero (t' : Fin n → S') (hE : (MvPolynomial.aeval (R := Λ) t').toRingHom.FormallyEtale)
    (hF : (MvPolynomial.aeval (R := Λ) t').toRingHom.FiniteType) (Φ : S →ₐ[Λ] S') (β : S' →ₐ[Λ] B)
    (p : ℕ) (hdom : IsDomain (S ⧸ Ideal.span {(p : S)})) (hβ : β (Φ (p : S)) = 0)
    (hmin : ∀ Q : Ideal S', Q.IsPrime → (p : S') ∈ Q → Q ≤ RingHom.ker β → RingHom.ker β ≤ Q) :
    ∀ c : Λ, algebraMap Λ B c = 0 → algebraMap Λ S c ∈ Ideal.span {(p : S)} := by
  have hgd := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.hasGoingDown_of_aeval_formallyEtale t' hE hF).2
  set T := S ⧸ Ideal.span {(p : S)}
  set I := RingHom.ker (algebraMap Λ T)
  have : I.IsPrime := RingHom.ker_isPrime _
  have : (RingHom.ker β).IsPrime := RingHom.ker_isPrime _
  have hIm : ∀ c : Λ, c ∈ I ↔ algebraMap Λ S c ∈ Ideal.span {(p : S)} := by
    intro c
    rw [RingHom.mem_ker, IsScalarTower.algebraMap_apply Λ S T, Ideal.Quotient.algebraMap_eq,
      Ideal.Quotient.eq_zero_iff_mem]
  have hc : ((p : ℕ) : Λ) ∈ I := by
    rw [hIm, map_natCast]; exact Ideal.subset_span rfl
  have hI : I ≤ (RingHom.ker β).comap (algebraMap Λ S') := by
    intro c hcI
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 ((hIm c).1 hcI)
    rw [Ideal.mem_comap, RingHom.mem_ker, ← Φ.commutes, ← hr, map_mul, map_mul, hβ, mul_zero]
  have heq := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.comap_eq_of_isMinimal_over (RingHom.ker β) ((p : ℕ) : Λ)
    (fun Q hQ h1 h2 => hmin Q hQ (by simpa using h1) h2) I hc hI
  intro c hc0
  rw [← hIm, ← heq, Ideal.mem_comap, RingHom.mem_ker]
  change β (algebraMap Λ S' c) = 0
  rw [β.commutes]; exact hc0

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.map_eq_zero_of_aeval_fractionRing_eq_zero (t' : Fin n → S') (hE : (MvPolynomial.aeval (R := Λ) t').toRingHom.FormallyEtale)
    (hF : (MvPolynomial.aeval (R := Λ) t').toRingHom.FiniteType) (β : S' →ₐ[Λ] B)
    (p : ℕ) (hp : (p : B) = 0)
    (hmin : ∀ Q : Ideal S', Q.IsPrime → (p : S') ∈ Q → Q ≤ RingHom.ker β → RingHom.ker β ≤ Q) :
    ∀ a : MvPolynomial (Fin n) Λ,
      MvPolynomial.aeval (fun i => algebraMap B (FractionRing B) (β (t' i))) a = 0 →
      MvPolynomial.map (algebraMap Λ (FractionRing B)) a = 0 := by
  set K := FractionRing B
  have hKB : ∀ a : MvPolynomial (Fin n) Λ, algebraMap B K (β (MvPolynomial.aeval t' a)) =
      MvPolynomial.aeval (fun i => algebraMap B K (β (t' i))) a := by
    intro a
    exact DFunLike.congr_fun (MvPolynomial.comp_aeval (f := t') ((IsScalarTower.toAlgHom Λ B K).comp β)) a
  letI := (MvPolynomial.aeval (R := Λ) t').toRingHom.toAlgebra
  have hgd := (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.hasGoingDown_of_aeval_formallyEtale t' hE hF).1
  set I := RingHom.ker (MvPolynomial.map (σ := Fin n) (algebraMap Λ K))
  have : I.IsPrime := RingHom.ker_isPrime _
  have : (RingHom.ker β).IsPrime := RingHom.ker_isPrime _
  have hpK : ((p : ℕ) : K) = 0 := by rw [← map_natCast (algebraMap B K), hp, map_zero]
  have hc : ((p : ℕ) : MvPolynomial (Fin n) Λ) ∈ I := by
    rw [RingHom.mem_ker, map_natCast, ← map_natCast (MvPolynomial.C (σ := Fin n) (R := K)) p, hpK, map_zero]
  have hI : I ≤ (RingHom.ker β).comap (algebraMap (MvPolynomial (Fin n) Λ) S') := by
    intro a haI
    rw [Ideal.mem_comap, RingHom.mem_ker]
    apply IsFractionRing.injective B K
    change algebraMap B K (β (MvPolynomial.aeval t' a)) = algebraMap B K 0
    rw [hKB, map_zero, ← MvPolynomial.aeval_map_algebraMap K, RingHom.mem_ker.1 haI, map_zero]
  have heq := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.comap_eq_of_isMinimal_over (RingHom.ker β) ((p : ℕ) : MvPolynomial (Fin n) Λ)
    (fun Q hQ h1 h2 => hmin Q hQ (by simpa using h1) h2) I hc hI
  intro a ha
  have haI : a ∈ I := by
    rw [← heq, Ideal.mem_comap, RingHom.mem_ker]
    apply IsFractionRing.injective B K
    change algebraMap B K (β (MvPolynomial.aeval t' a)) = algebraMap B K 0
    rw [hKB, ha, map_zero]
  exact RingHom.mem_ker.1 haI

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.GoingDown
