import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.DoubleChartCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.GradedDoubleCharts.DistinguishedUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
namespace TiltIntegrality
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem algebraMap_ne_zero_of_isUnit {R F : Type*} [CommRing R] [Nontrivial R] [CommRing F] [Algebra R F] [IsFractionRing R F] {x : R}
    (hx : IsUnit x) : algebraMap R F x ≠ 0 := fun h =>
  hx.ne_zero (IsFractionRing.injective R F (h.trans (map_zero _).symm))

theorem nontrivial_of_perfectCompleteValuation (V : PerfectCompleteValuation p O) : Nontrivial O :=
  ⟨⟨0, 1, fun h => by have := congrArg V.v h; rw [map_zero, map_one] at this; exact zero_ne_one this⟩⟩

theorem nontrivial_untiltRing (V : PerfectCompleteValuation p O) (ξ : WittVector p O) (hξ : IsDistinguished V ξ) : Nontrivial (UntiltRing V ξ) := by
  obtain ⟨a, w, ha, -, rfl⟩ := hξ
  refine Ideal.Quotient.nontrivial_iff.mpr ?_
  rw [Ne, Ideal.span_singleton_eq_top, CorrespondenceUnits.isUnit_wittVector_iff_isUnit_coeff_zero, CorrespondenceUnits.isUnit_iff_v_eq_one V]
  have hc : (WittVector.teichmuller p a + (p : WittVector p O) * w).coeff 0 = a := by
    rw [← WittVector.constantCoeff_apply, map_add, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul, add_zero,
      WittVector.constantCoeff_apply, WittVector.teichmuller_coeff_zero]
  rw [hc]; exact ne_of_lt ha

section
variable {n : ℕ} {S : Type u} [CommRing S]

theorem valuation_apply_lt_one_of_mem (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ : S →+* O) (hτ : IsTiltPoint V C τ) {c : S}
    (hc : c ∈ C.completionIdeal) : V.v (τ c) < 1 := by
  have hxa : τ C.monomial = boundaryMonomialAt C τ := by
    rw [boundaryMonomialAt, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial, map_prod]; simp only [map_pow]
  rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.completionIdeal, Ideal.mem_span_pair] at hc
  obtain ⟨a, b, rfl⟩ := hc
  rw [map_add, map_mul, map_mul, map_natCast, CharP.cast_eq_zero, mul_zero, zero_add, hxa, map_mul]
  calc V.v (τ b) * V.v (boundaryMonomialAt C τ) ≤ 1 * V.v (boundaryMonomialAt C τ) := mul_le_mul_of_nonneg_right (V.le_one _) zero_le
    _ < 1 := by rw [one_mul]; exact hτ.2

theorem isUnit_apply_iff_of_sub_mem (V : PerfectCompleteValuation p O) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (τ : S →+* O) (hτ : IsTiltPoint V C τ) {s sb : S}
    (h : s - sb ∈ C.completionIdeal) : IsUnit (τ s) ↔ IsUnit (τ sb) := by
  have key : ∀ {a b : S}, a - b ∈ C.completionIdeal → IsUnit (τ a) → IsUnit (τ b) := by
    intro a b hab ha
    rw [CorrespondenceUnits.isUnit_iff_v_eq_one V] at ha ⊢
    have hlt : V.v (τ (a - b)) < V.v (τ a) := ha ▸ valuation_apply_lt_one_of_mem V C τ hτ hab
    have e : τ b = τ a - τ (a - b) := by rw [map_sub]; ring
    rw [e, Valuation.map_sub_eq_of_lt_left _ hlt, ha]
  exact ⟨key h, key (by rw [← neg_sub]; exact C.completionIdeal.neg_mem h)⟩
end

section
variable {Λ K κ Kb : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [CommRing κ] [Field Kb] [Algebra κ Kb]
  {m : ℕ} {t : Fin m → Λ} {V : PerfectCompleteValuation p O}

def IsUntiltIntegral (P : UntiltPoint V Λ K t) (y : K) : Prop :=
  ∃ h : y ∈ P.R, ∃ b : UntiltRing V P.ξ, P.η ⟨y, h⟩ = algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) b

def IsTiltIntegral (τP : TiltPoint V κ Kb) (y : Kb) : Prop :=
  ∃ h : y ∈ τP.R, ∃ b : O, τP.η ⟨y, h⟩ = algebraMap O (FractionRing O) b

variable (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K κ Kb)

theorem isUnit_of_isUntiltIntegral_inv {P : UntiltPoint V Λ K t} {j : D.S →+* WittVector p O} (hj : D.IsChartLift V P j) (x : D.R)
    (hx0 : (x : K) ≠ 0) (s : D.S) (hs : Ideal.Quotient.mk _ s = D.ι x) (hU : IsUntiltIntegral P (x : K)⁻¹) : IsUnit (j s) := by
  obtain ⟨hR, -, -, -, hη⟩ := hj
  obtain ⟨hinv, b, hb⟩ := hU
  have hprod : (⟨(x : K), hR x⟩ : P.R) * ⟨(x : K)⁻¹, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
  have h2 := congrArg P.η hprod
  rw [map_mul, map_one, hη x s hs, hb, ← map_mul, ← map_one (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ))] at h2
  exact DoubleChartLocalization.isUnit_of_isUnit_mk_of_isDistinguished V P.ξ _ P.dist (IsUnit.of_mul_eq_one _ (IsFractionRing.injective _ _ h2))

theorem isUntiltIntegral_inv_of_isUnit {P : UntiltPoint V Λ K t} {j : D.S →+* WittVector p O} (hj : D.IsChartLift V P j) (x : D.R)
    (hx0 : (x : K) ≠ 0) (s : D.S) (hs : Ideal.Quotient.mk _ s = D.ι x) (hju : IsUnit (j s)) : IsUntiltIntegral P (x : K)⁻¹ := by
  have := nontrivial_untiltRing V P.ξ P.dist
  obtain ⟨hR, -, -, -, hη⟩ := hj
  have hu : IsUnit (Ideal.Quotient.mk (Ideal.span {P.ξ}) (j s)) := hju.map _
  have hne : P.η ⟨(x : K), hR x⟩ ≠ 0 := by rw [hη x s hs]; exact algebraMap_ne_zero_of_isUnit hu
  obtain ⟨-, -, hmem⟩ := not_not.mp (mt (P.ker _).2 hne)
  refine ⟨hmem, Ideal.Quotient.mk _ ((hju.unit⁻¹ : (WittVector p O)ˣ) : WittVector p O), ?_⟩
  have hprod2 : (⟨(x : K), hR x⟩ : P.R) * ⟨(x : K)⁻¹, hmem⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hx0)
  have h3 := congrArg P.η hprod2
  rw [map_mul, map_one, hη x s hs] at h3
  have h4 : algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (j s)) *
      algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ ((hju.unit⁻¹ : (WittVector p O)ˣ) : WittVector p O)) = 1 := by
    rw [← map_mul, ← map_mul, IsUnit.mul_val_inv, map_one, map_one]
  exact (hu.map (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ))).mul_left_cancel (h4.trans h3.symm).symm

theorem isUnit_of_isTiltIntegral_inv {τP : TiltPoint V κ Kb} {τ : D.S →+* O} (hτ : D.IsChartForm V τP τ) (xb : D.Rb)
    (hxb0 : (xb : Kb) ≠ 0) (sb : D.S) (hsb : Ideal.Quotient.mk _ sb = D.ιb xb) (hT : IsTiltIntegral τP (xb : Kb)⁻¹) :
    IsUnit (τ sb) := by
  obtain ⟨hRb, -, hηb⟩ := hτ
  obtain ⟨hinv, b, hb⟩ := hT
  have hprod : (⟨(xb : Kb), hRb xb⟩ : τP.R) * ⟨(xb : Kb)⁻¹, hinv⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hxb0)
  have h2 := congrArg τP.η hprod
  rw [map_mul, map_one, hηb xb sb hsb, hb, ← map_mul, ← map_one (algebraMap O (FractionRing O))] at h2
  exact IsUnit.of_mul_eq_one _ (IsFractionRing.injective _ _ h2)

theorem isTiltIntegral_inv_of_isUnit {τP : TiltPoint V κ Kb} {τ : D.S →+* O} (hτ : D.IsChartForm V τP τ) (xb : D.Rb)
    (hxb0 : (xb : Kb) ≠ 0) (sb : D.S) (hsb : Ideal.Quotient.mk _ sb = D.ιb xb) (hτu : IsUnit (τ sb)) :
    IsTiltIntegral τP (xb : Kb)⁻¹ := by
  have := nontrivial_of_perfectCompleteValuation V
  obtain ⟨hRb, -, hηb⟩ := hτ
  have hne : τP.η ⟨(xb : Kb), hRb xb⟩ ≠ 0 := by rw [hηb xb sb hsb]; exact algebraMap_ne_zero_of_isUnit hτu
  obtain ⟨-, -, hmem⟩ := not_not.mp (mt (τP.ker _).2 hne)
  refine ⟨hmem, ((hτu.unit⁻¹ : Oˣ) : O), ?_⟩
  have hprod2 : (⟨(xb : Kb), hRb xb⟩ : τP.R) * ⟨(xb : Kb)⁻¹, hmem⟩ = 1 := Subtype.ext (mul_inv_cancel₀ hxb0)
  have h3 := congrArg τP.η hprod2
  rw [map_mul, map_one, hηb xb sb hsb] at h3
  have h4 : algebraMap O (FractionRing O) (τ sb) * algebraMap O (FractionRing O) ((hτu.unit⁻¹ : Oˣ) : O) = 1 := by
    rw [← map_mul, IsUnit.mul_val_inv, map_one]
  exact (hτu.map (algebraMap O (FractionRing O))).mul_left_cancel (h4.trans h3.symm).symm

theorem isUntiltIntegral_inv_iff_isTiltIntegral_inv {P : UntiltPoint V Λ K t} {τP : TiltPoint V κ Kb} (hc : D.Corresponds V P τP) (x : D.R) (xb : D.Rb)
    (he : D.e1 x = Ideal.Quotient.mk _ xb) (hx0 : (x : K) ≠ 0) (hxb0 : (xb : Kb) ≠ 0) :
    IsUntiltIntegral P (x : K)⁻¹ ↔ IsTiltIntegral τP (xb : Kb)⁻¹ := by
  obtain ⟨j, τ, hj, hτ, hcr⟩ := hc
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι x)
  obtain ⟨sb, hsb⟩ := Ideal.Quotient.mk_surjective (D.ιb xb)
  have hss := D.same1 x xb s sb hs hsb he
  have hD : IsDistinguished V (j (D.C.definingEquation p)) := hj.2.2.1
  have hjt := CorrespondenceUnits.correspondencePreservesUnits V D.n D.S D.C j τ hD hcr s
  have htt := isUnit_apply_iff_of_sub_mem V D.C τ hcr.1 hss
  constructor
  · intro hU
    exact isTiltIntegral_inv_of_isUnit D hτ xb hxb0 sb hsb (htt.1 (hjt.1 (isUnit_of_isUntiltIntegral_inv D hj x hx0 s hs hU)))
  · intro hT
    exact isUntiltIntegral_inv_of_isUnit D hj x hx0 s hs (hjt.2 (htt.2 (isUnit_of_isTiltIntegral_inv D hτ xb hxb0 sb hsb hT)))

end

end TiltIntegrality
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
