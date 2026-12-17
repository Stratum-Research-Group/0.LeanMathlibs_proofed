import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.JacobianMinorLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.FirstOrderTaylorExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.DifferentialExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.WedgeNormBound
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DerivationLinearForm
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift MvPolynomial Matrix

universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ : Type u} [CommRing Λ] {e m N : ℕ} {s : Fin e → Λ} {t : Fin m → Λ}

theorem eq_zero_of_leibniz_of_coordinate_eq_zero (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hξ : IsDistinguished V ξ) (hF : NilpotentLifting.IsPAdicPBasisPair p (Fin.append s t))
    (ψ : MvPolynomial (Fin N) Λ →+* UntiltRing V ξ) (δ : MvPolynomial (Fin N) Λ →+ UntiltRing V ξ)
    (hmul : ∀ a b, δ (a * b) = ψ a * δ b + ψ b * δ a) (hc : ∀ i, δ (polynomialCoordinates s t N i) = 0) (F : MvPolynomial (Fin N) Λ) :
    δ F = 0 := by
  have hsep : (⨅ k : ℕ, (Ideal.span {(p : UntiltRing V ξ)}) ^ k • (⊤ : Submodule (UntiltRing V ξ) (UntiltRing V ξ))) = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    rw [Submodule.mem_bot]
    refine WedgeNormLowerBound.eq_zero_of_forall_mem_span_p_pow V hξ y fun k => ?_
    have := (Submodule.mem_iInf _).1 hy k
    simpa [smul_eq_mul, Ideal.mul_top] using this
  have hC : ∀ a : Λ, δ (C a) = 0 := fun a =>
    UniformCokernelBound.map_eq_zero_of_map_pBasis_eq_zero p (Fact.out : p.Prime).pos (ψ.comp C) (δ.comp (C : Λ →+* MvPolynomial (Fin N) Λ).toAddMonoidHom)
      (fun a b => by simpa [smul_eq_mul] using hmul (C a) (C b)) (Fin.append s t) (UniformCokernelBound.exists_sum_pow_mul_monomial_add_mul_of_isPAdicPBasisPair p _ hF)
      (fun i => by simpa [polynomialCoordinates] using hc (Fin.castAdd N i)) hsep a
  induction F using MvPolynomial.induction_on with
  | C a => exact hC a
  | add f g hf hg => rw [map_add, hf, hg, add_zero]
  | mul_X f j hf =>
    have := hc (Fin.natAdd (e + m) j)
    rw [polynomialCoordinates, Fin.append_right] at this
    rw [hmul, hf, this, mul_zero, mul_zero, add_zero]

theorem derivationRow_add (D : Fin (e + m) → Derivation ℤ Λ Λ) (a b : MvPolynomial (Fin N) Λ) (i : Fin (e + m + N)) :
    derivativeRow D (a + b) i = derivativeRow D a i + derivativeRow D b i := by simp only [← derivativeRowDerivation_apply, map_add]

theorem derivationRow_mul (D : Fin (e + m) → Derivation ℤ Λ Λ) (a b : MvPolynomial (Fin N) Λ) (i : Fin (e + m + N)) :
    derivativeRow D (a * b) i = a * derivativeRow D b i + b * derivativeRow D a i := by
  simp only [← derivativeRowDerivation_apply, Derivation.leibniz, smul_eq_mul]

theorem derivationRow_coordinate_eq_ite {D : Fin (e + m) → Derivation ℤ Λ Λ} (hD : IsDualToCoordinates s t D) (i j : Fin (e + m + N)) :
    derivativeRow D (polynomialCoordinates s t N j) i = if i = j then 1 else 0 := by
  rw [← derivativeRowDerivation_apply]; exact derivativeRowDerivation_differentialCoordinates s t D hD i j

variable {A B : Type u} [CommRing A] [CommRing B]

noncomputable def derivativeLinearForm (D : Fin (e + m) → Derivation ℤ Λ Λ) (jT : MvPolynomial (Fin N) Λ →+* A)
    (c : Fin (e + m + N) → A) (F : MvPolynomial (Fin N) Λ) : A := ∑ i, jT (derivativeRow D F i) * c i

section
variable (D : Fin (e + m) → Derivation ℤ Λ Λ) (jT : MvPolynomial (Fin N) Λ →+* A)
  (c : Fin (e + m + N) → A)
theorem linearForm_add (a b : MvPolynomial (Fin N) Λ) : derivativeLinearForm D jT c (a + b) = derivativeLinearForm D jT c a + derivativeLinearForm D jT c b := by
  simp only [derivativeLinearForm, derivationRow_add, map_add, add_mul, Finset.sum_add_distrib]
theorem linearForm_mul (a b : MvPolynomial (Fin N) Λ) : derivativeLinearForm D jT c (a * b) = jT a * derivativeLinearForm D jT c b + jT b * derivativeLinearForm D jT c a := by
  simp only [derivativeLinearForm, derivationRow_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
theorem linearForm_coordinate {D : Fin (e + m) → Derivation ℤ Λ Λ} (hD : IsDualToCoordinates s t D) (j : Fin (e + m + N)) :
    derivativeLinearForm D jT c (polynomialCoordinates s t N j) = c j := by
  simp [derivativeLinearForm, derivationRow_coordinate_eq_ite hD, apply_ite jT]
end

theorem mk_eq_linearForm_of_isDerivation {D : Fin (e + m) → Derivation ℤ Λ Λ} (hD : IsDualToCoordinates s t D) (jT : MvPolynomial (Fin N) Λ →+* A) (mk : A →+* B)
    (hvan : ∀ δ : MvPolynomial (Fin N) Λ →+ B, (∀ a b, δ (a * b) = (mk.comp jT) a * δ b + (mk.comp jT) b * δ a) →
      (∀ i, δ (polynomialCoordinates s t N i) = 0) → ∀ F, δ F = 0)
    (g : MvPolynomial (Fin N) Λ → A) (gadd : ∀ a b, g (a + b) = g a + g b)
    (gmul : ∀ a b, mk (g (a * b)) = mk (jT a) * mk (g b) + mk (jT b) * mk (g a)) (F : MvPolynomial (Fin N) Λ) :
    mk (g F) = mk (derivativeLinearForm D jT (fun i => g (polynomialCoordinates s t N i)) F) := by
  rw [← sub_eq_zero, ← map_sub]
  exact hvan (AddMonoidHom.mk' (fun G => mk (g G - derivativeLinearForm D jT (fun i => g (polynomialCoordinates s t N i)) G)) fun a b => by
      rw [gadd, linearForm_add, ← map_add]; congr 1; ring)
    (fun a b => by
      simp only [AddMonoidHom.mk'_apply, RingHom.comp_apply, gmul, linearForm_mul, map_sub, map_add, map_mul]; ring)
    (fun i => by simp only [AddMonoidHom.mk'_apply, linearForm_coordinate jT _ hD, sub_self, map_zero]) F

theorem mk_sub_add_mul_eq_of_mk_eq (mk : A →+* B) (LF lL lq cΦ qF gF : A) (hb : mk gF = mk lq) (hc : mk LF = mk lL) :
    mk (LF - (qF + gF) * cΦ) = mk (-cΦ * qF + (lL - cΦ * lq)) := by
  simp only [map_sub, map_add, map_mul, map_neg, hb, hc]; ring

theorem mk_add_add_mul_eq_of_mk_eq_zero (mk : A →+* B) {ξ : A} (h : mk ξ = 0) (x y u v w : A) : mk (x * y + u * v + ξ * w) = mk x * mk y + mk u * mk v := by
  rw [map_add, map_add, map_mul, map_mul, map_mul, h, zero_mul, add_zero]

theorem exists_constantCoeff_eq_mul_class_eq_mulVec (V : PerfectCompleteValuation p O) (hF : NilpotentLifting.IsPAdicPBasisPair p (Fin.append s t)) {D : Fin (e + m) → Derivation ℤ Λ Λ}
    (hD : IsDualToCoordinates s t D) {n m' : ℕ} (Φ : MvPowerSeries (Fin n) (WittVector p O)) (hξ : IsDistinguished V (MvPowerSeries.constantCoeff Φ))
    (jT : MvPolynomial (Fin N) Λ →+* WittVector p O) (J : MvPolynomial (Fin N) Λ →+* MvPowerSeries (Fin n) (WittVector p O))
    (qE : Fin (e + m + N) → WittVector p O) (Tt : Fin m' → MvPowerSeries (Fin n) (WittVector p O)) (qT : Fin m' → WittVector p O)
    (hE : ∀ i, MvPowerSeries.constantCoeff (J (polynomialCoordinates s t N i)) = jT (polynomialCoordinates s t N i) + qE i * MvPowerSeries.constantCoeff Φ)
    (h0 : ∀ G, MvPowerSeries.constantCoeff Φ ∣ MvPowerSeries.constantCoeff (J G) - jT G)
    (F : MvPolynomial (Fin N) Λ) (qF : WittVector p O) (hq : jT F = qF * MvPowerSeries.constantCoeff Φ) :
    ∃ r, MvPowerSeries.constantCoeff (J F) = r * MvPowerSeries.constantCoeff Φ ∧
      Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.cotangentClass V Φ (J F) r = Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.cotangentMatrix V Φ (fun i => J (polynomialCoordinates s t N i)) qE Tt qT *ᵥ
        Fin.append (gradientVector V (MvPowerSeries.constantCoeff Φ) jT D F qF) 0 := by
  haveI := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.isDomain V
  have hne : MvPowerSeries.constantCoeff Φ ≠ 0 := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.ne_zero_of_isDistinguished V hξ
  set ξ := MvPowerSeries.constantCoeff Φ with hξdef
  choose g hg using h0
  let mk : WittVector p O →+* UntiltRing V ξ := Ideal.Quotient.mk _
  have mkξ : mk ξ = 0 := Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
  have hcc : ∀ G, MvPowerSeries.constantCoeff (J G) = jT G + ξ * g G := fun G => by rw [← hg G]; ring
  have gadd : ∀ a b, g (a + b) = g a + g b := fun a b => mul_left_cancel₀ hne (by
    rw [mul_add, ← hg, ← hg, ← hg, map_add, map_add, map_add]; ring)
  have gmul : ∀ a b, g (a * b) = jT a * g b + jT b * g a + ξ * (g a * g b) := fun a b => mul_left_cancel₀ hne (by
    rw [← hg, map_mul, map_mul, map_mul, hcc a, hcc b]; ring)
  have hgx : (fun i => g (polynomialCoordinates s t N i)) = qE := funext fun i => mul_left_cancel₀ hne (by rw [← hg, hE]; ring)
  have hb := mk_eq_linearForm_of_isDerivation hD jT mk (eq_zero_of_leibniz_of_coordinate_eq_zero V hξ hF (mk.comp jT)) g gadd (fun a b => by rw [gmul, mk_add_add_mul_eq_of_mk_eq_zero mk mkξ]) F
  rw [hgx] at hb
  refine ⟨qF + g F, by rw [hcc, hq]; ring, ?_⟩
  funext k
  let L : MvPolynomial (Fin N) Λ → WittVector p O := fun G => MvPowerSeries.coeff (Finsupp.single k 1) (J G)
  have hc := mk_eq_linearForm_of_isDerivation hD jT mk (eq_zero_of_leibniz_of_coordinate_eq_zero V hξ hF (mk.comp jT)) L (fun a b => by simp only [L, map_add])
    (fun a b => by
      have : L (a * b) = jT a * L b + jT b * L a + ξ * (g a * L b + g b * L a) := by
        simp only [L]; rw [map_mul J, Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonomialSubstitution.coeff_single_one_mul, hcc, hcc]; ring
      rw [this, mk_add_add_mul_eq_of_mk_eq_zero mk mkξ]) F
  unfold gradientVector quotientDerivativeVector
  rw [Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.CotangentGradient.cotangentMatrix_mulVec_append_zero]
  unfold Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.cotangentClass
  rw [map_sub, Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.CotangentGradient.coeff_single_one_algebraMap_mul]
  show mk _ = mk _
  have e1 : ∑ i, (MvPowerSeries.coeff (Finsupp.single k 1) (J (polynomialCoordinates s t N i)) - qE i * MvPowerSeries.coeff (Finsupp.single k 1) Φ) *
      jT (derivativeRow D F i) = derivativeLinearForm D jT (fun i => L (polynomialCoordinates s t N i)) F - MvPowerSeries.coeff (Finsupp.single k 1) Φ * derivativeLinearForm D jT qE F := by
    simp only [derivativeLinearForm, L, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [e1]
  exact mk_sub_add_mul_eq_of_mk_eq mk _ _ _ _ _ _ hb hc

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.DerivationLinearForm
