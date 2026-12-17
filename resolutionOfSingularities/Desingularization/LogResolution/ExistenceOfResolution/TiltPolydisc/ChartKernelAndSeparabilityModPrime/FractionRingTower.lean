import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.AlgebraicAdjoin
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.DifferentialsAndFlatness
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.GoingDown
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.UnramifiedRange
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.FractionRingTower
open Polynomial

section

section
variable {Λ S S' B : Type*} [CommRing Λ] [CommRing S] [CommRing S']
  [CommRing B] [IsDomain B] [Algebra Λ S] [Algebra Λ S'] [Algebra Λ B] {n : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.isScalarTower_mvPolynomial_fractionRing (τ : Fin n → FractionRing B) :
    letI := (MvPolynomial.aeval (R := Λ) τ).toRingHom.toAlgebra
    IsScalarTower Λ (MvPolynomial (Fin n) Λ) (FractionRing B) := by
  letI := (MvPolynomial.aeval (R := Λ) τ).toRingHom.toAlgebra
  exact IsScalarTower.of_algebraMap_eq (fun c => by
    change _ = MvPolynomial.aeval _ (MvPolynomial.C c)
    rw [MvPolynomial.aeval_C])

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.map_eq_zero_of_aeval_eq_zero_of_span_differentials (t t' : Fin n → S') (β : S' →ₐ[Λ] B) (xp : S') (hxp : β xp ≠ 0)
    (hspan : Submodule.span (Localization.Away (β xp)) (Set.range fun i =>
      KaehlerDifferential.D Λ (Localization.Away (β xp)) (algebraMap B _ (β (t i)))) = ⊤)
    [Algebra.EssFiniteType Λ (FractionRing B)]
    (h' : ∀ a : MvPolynomial (Fin n) Λ,
      MvPolynomial.aeval (fun i => algebraMap B (FractionRing B) (β (t' i))) a = 0 →
      MvPolynomial.map (algebraMap Λ (FractionRing B)) a = 0) :
    ∀ a : MvPolynomial (Fin n) Λ,
      MvPolynomial.aeval (fun i => algebraMap B (FractionRing B) (β (t i))) a = 0 →
      MvPolynomial.map (algebraMap Λ (FractionRing B)) a = 0 := by
  set K := FractionRing B
  set τ : Fin n → K := fun i => algebraMap B K (β (t i))
  letI := (MvPolynomial.aeval (R := Λ) τ).toRingHom.toAlgebra
  have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.formallyUnramified_fractionRing_of_span_differentials (Λ := Λ) (fun i => β (t i)) (β xp) hxp hspan
  have : IsScalarTower Λ (MvPolynomial (Fin n) Λ) K := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.isScalarTower_mvPolynomial_fractionRing τ
  have : Algebra.EssFiniteType (MvPolynomial (Fin n) Λ) K :=
    Algebra.EssFiniteType.of_comp Λ (MvPolynomial (Fin n) Λ) K
  have halg := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.isAlgebraic_range_of_formallyUnramified (A := MvPolynomial (Fin n) Λ) (K := K)
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.isAlgebraic_adjoin_range_of_isAlgebraic_range (Λ := Λ) τ halg
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.map_eq_zero_of_aeval_eq_zero_of_isAlgebraic τ _ h'

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.aeval_fractionRing_comp (ts : Fin n → S) (t : Fin n → S') (Φ : S →ₐ[Λ] S') (β : S' →ₐ[Λ] B)
    (ht : ∀ i, t i = Φ (ts i)) (a : MvPolynomial (Fin n) Λ) :
    algebraMap B (FractionRing B) (β (Φ (MvPolynomial.aeval ts a))) =
      MvPolynomial.aeval (fun i => algebraMap B (FractionRing B) (β (t i))) a := by
  have := DFunLike.congr_fun
    (MvPolynomial.comp_aeval (f := ts) ((IsScalarTower.toAlgHom Λ B (FractionRing B)).comp (β.comp Φ))) a
  refine this.trans (congrArg (fun v => MvPolynomial.aeval v a) (funext fun i => ?_))
  rw [ht]; rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.mem_span_prime_of_eq_zero (ts : Fin n → S) (hE : (MvPolynomial.aeval (R := Λ) ts).toRingHom.FormallyEtale)
    (hF : (MvPolynomial.aeval (R := Λ) ts).toRingHom.FiniteType) (t : Fin n → S') (Φ : S →ₐ[Λ] S')
    (β : S' →ₐ[Λ] B) (ht : ∀ i, t i = Φ (ts i)) (p : ℕ) (hdom : IsDomain (S ⧸ Ideal.span {(p : S)}))
    (hβ : β (Φ (p : S)) = 0)
    (hΛ : ∀ c : Λ, algebraMap Λ B c = 0 → algebraMap Λ S c ∈ Ideal.span {(p : S)})
    (hτ : ∀ a : MvPolynomial (Fin n) Λ,
      MvPolynomial.aeval (fun i => algebraMap B (FractionRing B) (β (t i))) a = 0 →
      MvPolynomial.map (algebraMap Λ (FractionRing B)) a = 0) :
    ∀ s : S, β (Φ s) = 0 → s ∈ Ideal.span {(p : S)} := by
  set K := FractionRing B
  set I := Ideal.span {(p : S)}
  set T := S ⧸ I
  set A := MvPolynomial (Fin n) Λ
  have hcomp := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.aeval_fractionRing_comp ts t Φ β ht
  letI := (MvPolynomial.aeval (R := Λ) ts).toRingHom.toAlgebra
  have : Algebra.FormallyEtale A S := hE
  have : Algebra.FiniteType A S := hF
  have halg := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.isAlgebraic_range_of_formallyUnramified_of_isDomain (A := A) (X := T)
  have hI : ∀ x ∈ I, (algebraMap B K).comp (β.toRingHom.comp Φ.toRingHom) x = 0 := by
    intro x hx
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    have hβ' : ((p : ℕ) : B) = 0 := by simpa using hβ
    simp [hβ']
  let ψ : T →+* K := Ideal.Quotient.lift I ((algebraMap B K).comp (β.toRingHom.comp Φ.toRingHom)) hI
  have hψ : ∀ x : S, ψ (Ideal.Quotient.mk I x) = algebraMap B K (β (Φ x)) := fun x =>
    Ideal.Quotient.lift_mk _ _ _
  have hAT : ∀ a : A, algebraMap A T a = Ideal.Quotient.mk I (MvPolynomial.aeval ts a) := fun a => rfl
  have hzero : ∀ a : A, MvPolynomial.aeval (fun i => algebraMap B K (β (t i))) a = 0 →
      algebraMap A T a = 0 := by
    intro a ha
    have hm := hτ a ha
    have hmT : MvPolynomial.map (algebraMap Λ T) a = 0 := by
      ext m
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_zero_apply]
      have h1 : algebraMap Λ K (a.coeff m) = 0 := by
        rw [← MvPolynomial.coeff_map, hm, MvPolynomial.coeff_zero_apply]
      have h2 : algebraMap Λ B (a.coeff m) = 0 := by
        apply IsFractionRing.injective B K
        rw [map_zero, ← IsScalarTower.algebraMap_apply]; exact h1
      rw [IsScalarTower.algebraMap_apply Λ S T, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem]
      exact hΛ _ h2
    rw [hAT]
    have := DFunLike.congr_fun (MvPolynomial.comp_aeval (f := ts) (Ideal.Quotient.mkₐ Λ I)) a
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at this
    rw [this, ← MvPolynomial.aeval_map_algebraMap T, hmT, map_zero]
  intro s hs
  by_contra hns
  have hx0 : Ideal.Quotient.mk I s ≠ 0 := by
    rwa [Ne, Ideal.Quotient.eq_zero_iff_mem]
  have hxk : Ideal.Quotient.mk I s ∈ RingHom.ker ψ := by
    rw [RingHom.mem_ker, hψ, hs, map_zero]
  have hne := Ideal.comap_ne_bot_of_algebraic_mem hx0 hxk (halg.isAlgebraic _)
  obtain ⟨d, hd, hd0⟩ := (Submodule.ne_bot_iff _).1 hne
  obtain ⟨dv, a, hda⟩ := d
  apply hd0
  rw [Ideal.mem_comap, RingHom.mem_ker] at hd
  change ψ dv = 0 at hd
  apply Subtype.ext
  change dv = 0
  rw [← hda] at hd ⊢
  change ψ (algebraMap A T a) = 0 at hd
  change algebraMap A T a = 0
  apply hzero
  rw [← hcomp, ← hψ, ← hAT]; exact hd

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.FractionRingTower
