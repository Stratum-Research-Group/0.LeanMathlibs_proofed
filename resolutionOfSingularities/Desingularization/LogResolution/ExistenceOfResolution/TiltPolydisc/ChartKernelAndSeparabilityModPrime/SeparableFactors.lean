import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.DifferentialsAndFlatness
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.FractionRingTower
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.UnramifiedRange
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.SeparableFactors
open Polynomial

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.separable_C_mul {K : Type*} [Field K] (c : K) (hc : c ≠ 0) (m : K[X]) (h : m.Separable) :
    (C c * m).Separable := by
  unfold Polynomial.Separable at *
  rw [derivative_C_mul]
  exact (isCoprime_mul_unit_left (isUnit_C.2 (isUnit_iff_ne_zero.2 hc)) _ _).2 h

section
variable {A K : Type*} [CommRing A] [Field K] [Algebra A K]
attribute [local instance] FractionRing.liftAlgebra

set_option synthInstance.maxHeartbeats 200000 in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.exists_separable_minpoly_factor [Algebra.EssFiniteType A K] [Algebra.FormallyUnramified A K] (y : K) :
    ∃ g : Polynomial (Algebra.ofId A K).range, ∃ cK : K, cK ≠ 0 ∧ ∃ mK : Polynomial K, mK.Monic ∧
      mK.Separable ∧ mK.eval y = 0 ∧ g.map (algebraMap _ K) = C cK * mK := by
  set D := (Algebra.ofId A K).range
  have hsep : Algebra.IsSeparable (FractionRing D) K := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.isSeparable_fractionRing_range_of_formallyUnramified (A := A) (K := K)
  set m := minpoly (FractionRing D) y
  have hms : m.Separable := Algebra.IsSeparable.isSeparable (FractionRing D) y
  have hmon : m.Monic :=
    minpoly.monic (Algebra.IsSeparable.isSeparable (FractionRing D) y).isIntegral
  obtain ⟨c, hc, hg⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors D) m
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors D) m, algebraMap D K c, ?_,
    m.map (algebraMap (FractionRing D) K), hmon.map _, hms.map, ?_, ?_⟩
  · intro h0
    apply nonZeroDivisors.ne_zero hc
    exact Subtype.ext h0
  · rw [Polynomial.eval_map_algebraMap, minpoly.aeval]
  · rw [IsScalarTower.algebraMap_eq D (FractionRing D) K, ← Polynomial.map_map, hg,
      Algebra.smul_def, Polynomial.algebraMap_apply, Polynomial.map_mul, Polynomial.map_C,
      RingHom.comp_apply]

end

section
variable {Λ S S' B : Type*} [CommRing Λ] [CommRing S] [CommRing S']
  [CommRing B] [IsDomain B] [Algebra Λ S] [Algebra Λ S'] [Algebra Λ B] {n : ℕ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.exists_separable_polynomial (ts : Fin n → S) (t : Fin n → S') (Φ : S →ₐ[Λ] S') (β : S' →ₐ[Λ] B)
    (ht : ∀ i, t i = Φ (ts i)) (p : ℕ) (hβ : β (Φ (p : S)) = 0) (xp : S') (hxp : β xp ≠ 0)
    (hspan : Submodule.span (Localization.Away (β xp)) (Set.range fun i =>
      KaehlerDifferential.D Λ (Localization.Away (β xp)) (algebraMap B _ (β (t i)))) = ⊤)
    [Algebra.EssFiniteType Λ (FractionRing B)] :
    ∀ b : B, ∃ f : Polynomial S, f.leadingCoeff ∉ Ideal.span {(p : S)} ∧
      (f.map (β.toRingHom.comp Φ.toRingHom)).eval b = 0 ∧
      (f.map ((algebraMap B (FractionRing B)).comp (β.toRingHom.comp Φ.toRingHom))).Separable := by
  set K := FractionRing B
  set A := MvPolynomial (Fin n) Λ
  set τ : Fin n → K := fun i => algebraMap B K (β (t i))
  have hcomp := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.aeval_fractionRing_comp ts t Φ β ht
  letI := (MvPolynomial.aeval (R := Λ) τ).toRingHom.toAlgebra
  have hu := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.formallyUnramified_fractionRing_of_span_differentials (Λ := Λ) (fun i => β (t i)) (β xp) hxp hspan
  have : IsScalarTower Λ A K := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.isScalarTower_mvPolynomial_fractionRing τ
  have : Algebra.EssFiniteType A K := Algebra.EssFiniteType.of_comp Λ A K
  set D := (Algebra.ofId A K).range
  have hβ' : ((p : ℕ) : B) = 0 := by simpa using hβ
  set π : A →+* D := (Algebra.ofId A K).rangeRestrict.toRingHom
  have hπ : Function.Surjective π := AlgHom.rangeRestrict_surjective _
  set βΦ : S →+* B := β.toRingHom.comp Φ.toRingHom
  set ev : A →+* S := (MvPolynomial.aeval (R := Λ) ts).toRingHom
  have hkey : ((algebraMap B K).comp βΦ).comp ev = (algebraMap D K).comp π := by
    ext a
    · exact hcomp _
    · exact hcomp _
  intro b
  set y := algebraMap B K b
  obtain ⟨g, cK, hcK, mK, hmon, hms, hev, hgK⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.exists_separable_minpoly_factor (A := A) y
  obtain ⟨q, hq⟩ := Polynomial.map_surjective π hπ g
  obtain ⟨h, hh, hdeg⟩ :=
    Polynomial.exists_degree_eq_of_mem_lifts ((Polynomial.mem_lifts g).2 ⟨q, hq⟩)
  set f := h.map ev
  have hfK : f.map ((algebraMap B K).comp βΦ) = C cK * mK := by
    rw [Polynomial.map_map, hkey, ← Polynomial.map_map, hh, hgK]
  have hg0 : g ≠ 0 := by
    intro h0
    have := hgK
    rw [h0, Polynomial.map_zero] at this
    exact (mul_ne_zero (by simpa using hcK) hmon.ne_zero) this.symm
  have hlc : π h.leadingCoeff = g.leadingCoeff := by
    have hnd : h.natDegree = g.natDegree := Polynomial.natDegree_eq_of_degree_eq hdeg
    rw [Polynomial.leadingCoeff, Polynomial.leadingCoeff, hnd, ← hh, Polynomial.coeff_map]
  have hnot : ev h.leadingCoeff ∉ Ideal.span {(p : S)} := by
    intro hmem
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1 hmem
    have h1 : ((algebraMap B K).comp βΦ).comp ev h.leadingCoeff = 0 := by
      rw [RingHom.comp_apply, ← hr]
      simp [βΦ, hβ']
    rw [hkey, RingHom.comp_apply, hlc] at h1
    exact Polynomial.leadingCoeff_ne_zero.2 hg0 (Subtype.ext h1)
  have hne : ev h.leadingCoeff ≠ 0 := fun h0 => hnot (h0 ▸ Ideal.zero_mem _)
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [Polynomial.leadingCoeff_map_of_leadingCoeff_ne_zero _ hne]; exact hnot
  · apply IsFractionRing.injective B K
    rw [map_zero, ← Polynomial.eval_map_apply, Polynomial.map_map, hfK, Polynomial.eval_mul,
      Polynomial.eval_C, hev, mul_zero]
  · rw [hfK]
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.separable_C_mul cK hcK _ hms

end

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartKernelAndSeparabilityModPrime.SeparableFactors
