import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.MonomialUnitFactorization
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.GaussNormMultiplicative
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.CoefficientVectorSpans
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.PowerSeriesCoefficients.FiniteLevelMoves
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.HomogenizationCoeffs
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.BallFamilies
universe u
variable {k K : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K] {σ : Type}

def CoeffsInSubfield (L : Subfield K) (F : MvPowerSeries σ K) : Prop := ∀ d, coeff d F ∈ L

theorem coeffsInSubfield_mul {L : Subfield K} {F G : MvPowerSeries σ K} (hF : CoeffsInSubfield L F) (hG : CoeffsInSubfield L G) : CoeffsInSubfield L (F * G) := fun d => by
  classical
  rw [coeff_mul]; exact sum_mem fun p _ => mul_mem (hF _) (hG _)

theorem coeffsInSubfield_one {L : Subfield K} : CoeffsInSubfield L (1 : MvPowerSeries σ K) := fun d => by
  classical
  rw [coeff_one]; split_ifs
  · exact one_mem L
  · exact zero_mem L

theorem coeffsInSubfield_C {L : Subfield K} {c : K} (hc : c ∈ L) : CoeffsInSubfield L (C c : MvPowerSeries σ K) := fun d => by
  classical
  rw [coeff_C]; split_ifs
  · exact hc
  · exact zero_mem L

theorem coeffsInSubfield_pow {L : Subfield K} {F : MvPowerSeries σ K} (hF : CoeffsInSubfield L F) (n : ℕ) : CoeffsInSubfield L (F ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact coeffsInSubfield_one
  | succ n ih => rw [pow_succ]; exact coeffsInSubfield_mul ih hF

theorem coeffsInSubfield_prod {L : Subfield K} {ι : Type*} (s : Finset ι) (F : ι → MvPowerSeries σ K) (h : ∀ i ∈ s, CoeffsInSubfield L (F i)) :
    CoeffsInSubfield L (∏ i ∈ s, F i) :=
  Finset.prod_induction F (CoeffsInSubfield L) (fun _ _ ha hb => coeffsInSubfield_mul ha hb) coeffsInSubfield_one h

theorem coeffIdealFG_of_coeffsInSubfield (hCC : CoeffVectorsFiniteSpanOfCommonLevel vk) {z : Subalgebra vk.integer K} (hz : IsPoint z ∨ GlobalPrincipalization.IsAffineChart z) {L : Subfield K}
    (hL : IsFieldOfDefinition vk L) {X : MvPowerSeries σ K} (hXL : CoeffsInSubfield L X) (hX : HasCoeffsIn (z : Set K) X) : GaussNormMultiplicativity.CoeffIdealFG z X := by
  obtain ⟨T, hT, he⟩ := exists_finite_span_eq_span_coeff_sum hCC (ι := Unit) (fun _ => X) (fun _ => 1) hz ⟨L, hL, fun _ d => hXL d⟩
    (fun _ => hX) (fun _ => z.one_mem)
  refine ⟨T, hT, ?_⟩
  simpa using he

theorem coeffIdealFG_homogenization (hCC : CoeffVectorsFiniteSpanOfCommonLevel vk) {z : Subalgebra vk.integer K} (hz : IsPoint z ∨ GlobalPrincipalization.IsAffineChart z) {L : Subfield K}
    (hL : IsFieldOfDefinition vk L) {ρ : ℕ} (q : MvPolynomial (Fin ρ) K) (D : ℕ) (F G : Fin ρ → MvPowerSeries σ K)
    (hFL : ∀ i, CoeffsInSubfield L (F i)) (hGL : ∀ i, CoeffsInSubfield L (G i)) (hFz : ∀ i, HasCoeffsIn (z : Set K) (F i))
    (hGz : ∀ i, HasCoeffsIn (z : Set K) (G i)) (hqz : ∀ α, q.coeff α ∈ z) : GaussNormMultiplicativity.CoeffIdealFG z (homogenization q D F G) := by
  classical
  let P : q.support → MvPowerSeries σ K := fun α => ∏ i, F i ^ α.1 i * G i ^ (D - α.1 i)
  obtain ⟨T, hT, he⟩ := exists_finite_span_eq_span_coeff_sum hCC P (fun α => q.coeff α.1) hz
    ⟨L, hL, fun α => coeffsInSubfield_prod _ _ fun i _ => coeffsInSubfield_mul (coeffsInSubfield_pow (hFL i) _) (coeffsInSubfield_pow (hGL i) _)⟩
    (fun α => hasCoeffsIn_prod _ _ fun i _ => hasCoeffsIn_mul (hasCoeffsIn_pow (hFz i) _) (hasCoeffsIn_pow (hGz i) _))
    (fun α => hqz α.1)
  have e : homogenization q D F G = ∑ α, C (q.coeff α.1) * P α := (Finset.sum_coe_sort q.support _).symm
  exact ⟨T, hT, by rw [e]; exact he⟩

theorem hasUnitCoeff_of_gaussNorm_eq_one_of_coeffIdealFG (hG : BallFamilies.GaussNormProperties vk) (hB : SpecLocalizationProperties vk) {z : Subalgebra vk.integer K} {w : SeminormPoint vk K}
    (hwz : w.HasCenter z) {X : MvPowerSeries σ K} (hXc : GaussNormMultiplicativity.CoeffIdealFG z X) (hX : HasCoeffsIn (z : Set K) X) (h1 : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w X = 1) :
    HasUnitCoeff z X := by
  obtain ⟨d, hd⟩ := GaussNormMultiplicativity.exists_gaussNorm_eq_of_coeffIdealFG hB hXc (hG.isBoundedMulSeminorm_toFun_of_hasCenter hwz) hX
  refine ⟨d, ?_⟩
  have hv : w.v (coeff d X) = 1 := by rw [← hd]; exact h1
  by_contra hn
  have := (hwz.2 _ (hX d)).2.2 hn
  linarith

theorem gaussNorm_mul_of_coeffIdealFG (hG : BallFamilies.GaussNormProperties vk) (hB : SpecLocalizationProperties vk) [Finite σ] {z : Subalgebra vk.integer K}
    {w : SeminormPoint vk K} (hwz : w.HasCenter z) {M : K} (hM : IsUnitIn w.R M) {X Y : MvPowerSeries σ K}
    (hYc : GaussNormMultiplicativity.CoeffIdealFG z Y) (hMXc : GaussNormMultiplicativity.CoeffIdealFG z (C M * X))
    (hMX : HasCoeffsIn (z : Set K) (C M * X)) (hY : HasCoeffsIn (z : Set K) Y) (hX : HasCoeffsIn (w.R : Set K) X) :
    Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (Y * X) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w Y * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w X := by
  have hm := (GaussNormMultiplicativity.gaussNorm_mul_and_add_le_of_coeffIdealFG hB hYc hMXc (hG.isBoundedMulSeminorm_toFun_of_hasCenter hwz) hY hMX).1
  have hzw : z ≤ w.R := hwz.1
  have hYw : HasCoeffsIn (w.R : Set K) Y := hasCoeffsIn_mono hzw hY
  have e1 : Y * (C M * X) = C M * (Y * X) := by ring
  rw [e1] at hm
  change Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (C M * (Y * X)) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w Y * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (C M * X) at hm
  rw [gaussNorm_C_mul hM.1 (hasCoeffsIn_mul hYw hX), gaussNorm_C_mul hM.1 hX] at hm
  have hv := toFun_ne_zero_of_isUnitIn hM
  have : w.v M * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (Y * X) = w.v M * (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w Y * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w X) := by rw [hm]; ring
  exact mul_left_cancel₀ hv this

theorem exists_monomials_units_rankIn_of_leadingCoeffsAlgIndependent (hG : BallFamilies.GaussNormProperties vk) (hBs : SpecLocalizationProperties vk) (hCC : CoeffVectorsFiniteSpanOfCommonLevel vk) {π : IdealSheaf vk K} {z ξ : Subalgebra vk.integer K}
    (hN : IsPoint z ∨ GlobalPrincipalization.IsAffineChart z)
    {w η : SeminormPoint vk K} (hwz : w.HasCenter z) (hηξ : η.HasCenter ξ) (hzξ : IsLocalizationOf z ξ)
    [Finite σ] (τ : PowerSeriesHom vk K σ) (hτl : MapsFieldOfDefinitionToPowerSeries vk ⇑τ) (hkeep : MapsCoeffsInto τ z) (hηv : ∀ f ∈ z, η.v f = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (τ f))
    (hmono : ∀ n ∈ monomials π ξ, ∃ m ∈ monomials π z, IsUnitIn ξ (n / m)) (hsc : ∀ m ∈ monomials π z, ScalesByUnit z τ m)
    {ρ : ℕ} (n d a b : Fin ρ → K)
    (hcond : ∀ i, n i ∈ z ∧ d i ∈ z ∧ n i ∈ monomials π ξ ∧ d i ∈ monomials π ξ ∧ IsUnitIn w.R (a i) ∧ IsUnitIn w.R (b i) ∧
      w.v (a i) = η.v (n i) ∧ w.v (b i) = η.v (d i))
    (hind : LeadingCoeffsAlgIndependent w (fun i => C (a i)⁻¹ * τ (n i)) (fun i => C (b i)⁻¹ * τ (d i))) :
    ∃ (N U N' U' : Fin ρ → K), (∀ i, N i ∈ monomials π z ∧ N' i ∈ monomials π z ∧ U i ∈ z ∧ U' i ∈ z ∧
      HasUnitCoeff z (τ (U i)) ∧ HasUnitCoeff z (τ (U' i))) ∧
      ReductionsAlgebraicallyIndependent z (fun i => C (N i)⁻¹ * τ (N i * U i)) (fun i => C (N' i)⁻¹ * τ (N' i * U' i)) := by
  choose m u1 u2 hm hu1 hu2 hu1ξ hu2ξ hne using fun i => exists_mul_unit_eq_monomial_mul_unit hzξ hmono (hcond i).2.2.1
  choose m' u3 u4 hm' hu3 hu4 hu3ξ hu4ξ hde using fun i => exists_mul_unit_eq_monomial_mul_unit hzξ hmono (hcond i).2.2.2.1
  have hzw : z ≤ w.R := hwz.1
  have hξη : ξ ≤ η.R := hηξ.1
  have hzη : z ≤ η.R := hzξ.1.trans hξη
  have hSN := hG.isBoundedMulSeminorm_toFun_of_hasCenter hwz
  obtain ⟨h, hh⟩ : ∃ h : Fin ρ → K, ∀ i, h i = u2 i * u4 i := ⟨_, fun _ => rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : Fin ρ → K, ∀ i, U i = u1 i * u4 i := ⟨_, fun _ => rfl⟩
  obtain ⟨U', hU'⟩ : ∃ U' : Fin ρ → K, ∀ i, U' i = u3 i * u2 i := ⟨_, fun _ => rfl⟩
  have hhz : ∀ i, h i ∈ z := fun i => by rw [hh]; exact z.mul_mem (hu2 i) (hu4 i)
  have hUz : ∀ i, U i ∈ z := fun i => by rw [hU]; exact z.mul_mem (hu1 i) (hu4 i)
  have hU'z : ∀ i, U' i ∈ z := fun i => by rw [hU']; exact z.mul_mem (hu3 i) (hu2 i)
  have hhξ : ∀ i, IsUnitIn ξ (h i) := fun i => by rw [hh]; exact isUnitIn_mul (hu2ξ i) (hu4ξ i)
  have hUξ : ∀ i, IsUnitIn ξ (U i) := fun i => by rw [hU]; exact isUnitIn_mul (hu1ξ i) (hu4ξ i)
  have hU'ξ : ∀ i, IsUnitIn ξ (U' i) := fun i => by rw [hU']; exact isUnitIn_mul (hu3ξ i) (hu2ξ i)
  have key1 : ∀ i, n i * h i = m i * U i := fun i => by
    rw [hh, hU]; linear_combination u4 i * hne i
  have key2 : ∀ i, d i * h i = m' i * U' i := fun i => by
    rw [hh, hU']; linear_combination u2 i * hde i
  have hmz : ∀ i, m i ∈ z := fun i => (hm i).1
  have hm'z : ∀ i, m' i ∈ z := fun i => (hm' i).1
  have hm0 : ∀ i, m i ≠ 0 := fun i => (hm i).2.1
  have hm'0 : ∀ i, m' i ≠ 0 := fun i => (hm' i).2.1
  have ha0 : ∀ i, a i ≠ 0 := fun i => (hcond i).2.2.2.2.1.2.1
  have hb0 : ∀ i, b i ≠ 0 := fun i => (hcond i).2.2.2.2.2.1.2.1
  choose s hs hs0 hτm using fun i => hsc (m i) (hm i)
  choose s' hs' hs'0 hτm' using fun i => hsc (m' i) (hm' i)
  classical
  obtain ⟨L, hLlev, hCoeffMem, hτL⟩ := exists_isFieldOfDefinition_coeff_mem_of_finset (vk := vk) τ hτl
    (Finset.univ.image m ∪ Finset.univ.image m' ∪ Finset.univ.image U ∪ Finset.univ.image U' ∪ Finset.univ.image h ∪
      Finset.univ.image n ∪ Finset.univ.image d)
  have hmL : ∀ i, m i ∈ L := fun i => hCoeffMem _ (by simp)
  have hm'L : ∀ i, m' i ∈ L := fun i => hCoeffMem _ (by simp)
  have hUL : ∀ i, U i ∈ L := fun i => hCoeffMem _ (by simp)
  have hU'L : ∀ i, U' i ∈ L := fun i => hCoeffMem _ (by simp)
  have hhL : ∀ i, h i ∈ L := fun i => hCoeffMem _ (by simp)
  have hnL : ∀ i, n i ∈ L := fun i => hCoeffMem _ (by simp)
  have hdL : ∀ i, d i ∈ L := fun i => hCoeffMem _ (by simp)
  have τL : ∀ f ∈ L, CoeffsInSubfield L (τ f) := fun f hf dd => hτL f hf dd
  have hs'L : ∀ i, CoeffsInSubfield L (s' i) := fun i dd => by
    have e : coeff dd (s' i) = (m' i)⁻¹ * coeff dd (τ (m' i)) := by
      rw [hτm' i, coeff_C_mul, ← mul_assoc, inv_mul_cancel₀ (hm' i).2.1, one_mul]
    rw [e]; exact mul_mem (inv_mem (hm'L i)) (τL _ (hm'L i) dd)
  have gτ : ∀ x ∈ z, IsUnitIn ξ x → Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (τ x) = 1 := fun x hx hxu => by
    rw [← hηv x hx]; exact toFun_eq_one_of_isUnitIn_of_hasCenter hηξ hxu
  have hvm : ∀ i, η.v (m i) = w.v (m i) := fun i => by
    rw [hηv _ (hmz i)]; exact hG.scales hSN (hmz i) (hsc _ (hm i))
  have hvm' : ∀ i, η.v (m' i) = w.v (m' i) := fun i => by
    rw [hηv _ (hm'z i)]; exact hG.scales hSN (hm'z i) (hsc _ (hm' i))
  have hva : ∀ i, w.v (a i) = w.v (m i) := fun i => by
    have e1 := η.mul _ (hzη (hcond i).1) _ (hzη (hhz i))
    have e2 := η.mul _ (hzη (hmz i)) _ (hzη (hUz i))
    rw [key1, e2, toFun_eq_one_of_isUnitIn_of_hasCenter hηξ (hhξ i), toFun_eq_one_of_isUnitIn_of_hasCenter hηξ (hUξ i), mul_one, mul_one] at e1
    rw [(hcond i).2.2.2.2.2.2.1, ← e1, hvm]
  have hvb : ∀ i, w.v (b i) = w.v (m' i) := fun i => by
    have e1 := η.mul _ (hzη (hcond i).2.1) _ (hzη (hhz i))
    have e2 := η.mul _ (hzη (hm'z i)) _ (hzη (hU'z i))
    rw [key2, e2, toFun_eq_one_of_isUnitIn_of_hasCenter hηξ (hhξ i), toFun_eq_one_of_isUnitIn_of_hasCenter hηξ (hU'ξ i), mul_one, mul_one] at e1
    rw [(hcond i).2.2.2.2.2.2.2, ← e1, hvm']
  have hmU : ∀ i, IsUnitIn w.R (m i) := fun i =>
    isUnitIn_of_toFun_ne_zero (hzw (hmz i)) (by rw [← hva]; exact toFun_ne_zero_of_isUnitIn (hcond i).2.2.2.2.1)
  have hm'U : ∀ i, IsUnitIn w.R (m' i) := fun i =>
    isUnitIn_of_toFun_ne_zero (hzw (hm'z i)) (by rw [← hvb]; exact toFun_ne_zero_of_isUnitIn (hcond i).2.2.2.2.2.1)
  obtain ⟨E, hE⟩ : ∃ E : Fin ρ → MvPowerSeries σ K, ∀ i, E i = C (m i)⁻¹ * τ (n i) := ⟨_, fun _ => rfl⟩
  obtain ⟨E', hE'⟩ : ∃ E' : Fin ρ → MvPowerSeries σ K, ∀ i, E' i = C (m' i)⁻¹ * τ (d i) :=
    ⟨_, fun _ => rfl⟩
  have hF' : (fun i => C (m i)⁻¹ * τ (m i * U i)) = fun i => τ (h i) * E i := funext fun i => by
    rw [← key1, map_mul, hE]; ring
  have hG' : (fun i => C (m' i)⁻¹ * τ (m' i * U' i)) = fun i => τ (h i) * E' i := funext fun i => by
    rw [← key2, map_mul, hE']; ring
  have hF's : ∀ i, C (m i)⁻¹ * τ (m i * U i) = s i * τ (U i) := fun i => by
    rw [map_mul, hτm i, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hm0 i), map_one, one_mul]
  have hG's : ∀ i, C (m' i)⁻¹ * τ (m' i * U' i) = s' i * τ (U' i) := fun i => by
    rw [map_mul, hτm' i, ← mul_assoc, ← mul_assoc, ← map_mul, inv_mul_cancel₀ (hm'0 i), map_one, one_mul]
  have cF' : ∀ i, HasCoeffsIn (z : Set K) (C (m i)⁻¹ * τ (m i * U i)) := fun i => by
    rw [hF's]; exact hasCoeffsIn_mul (hs i) (hkeep _ (hUz i))
  have cG' : ∀ i, HasCoeffsIn (z : Set K) (C (m' i)⁻¹ * τ (m' i * U' i)) := fun i => by
    rw [hG's]; exact hasCoeffsIn_mul (hs' i) (hkeep _ (hU'z i))
  refine ⟨m, U, m', U', fun i => ⟨hm i, hm' i, hUz i, hU'z i,
    hasUnitCoeff_of_gaussNorm_eq_one_of_coeffIdealFG hG hBs hwz (coeffIdealFG_of_coeffsInSubfield hCC hN hLlev (τL _ (hUL i)) (hkeep _ (hUz i))) (hkeep _ (hUz i))
      (gτ _ (hUz i) (hUξ i)),
    hasUnitCoeff_of_gaussNorm_eq_one_of_coeffIdealFG hG hBs hwz (coeffIdealFG_of_coeffsInSubfield hCC hN hLlev (τL _ (hU'L i)) (hkeep _ (hU'z i))) (hkeep _ (hU'z i))
      (gτ _ (hU'z i) (hU'ξ i))⟩,
    ⟨fun i => ⟨cF' i, cG' i, ?_⟩, ?_⟩⟩
  · apply hasUnitCoeff_of_gaussNorm_eq_one_of_coeffIdealFG hG hBs hwz (coeffIdealFG_of_coeffsInSubfield hCC hN hLlev
      (coeffsInSubfield_mul (coeffsInSubfield_C (inv_mem (hm'L i))) (τL _ (mul_mem (hm'L i) (hU'L i)))) (cG' i)) (cG' i)
    show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (C (m' i)⁻¹ * τ (m' i * U' i)) = 1
    rw [hG's, show Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (s' i * τ (U' i)) = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (s' i) * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (τ (U' i)) from
      (GaussNormMultiplicativity.gaussNorm_mul_and_add_le_of_coeffIdealFG hBs (coeffIdealFG_of_coeffsInSubfield hCC hN hLlev (hs'L i) (hs' i))
        (coeffIdealFG_of_coeffsInSubfield hCC hN hLlev (τL _ (hU'L i)) (hkeep _ (hU'z i))) hSN (hs' i) (hkeep _ (hU'z i))).1, gaussNorm_eq_one_of_constantCoeff_eq_one hG hwz (hs' i) (hs'0 i),
      gτ _ (hU'z i) (hU'ξ i), one_mul]
  · intro D q hqz ⟨α₀, hα₀⟩ hdeg
    have hsupp : ∀ α ∈ q.support, ∀ i, α i ≤ D := fun α hα i =>
      (MvPolynomial.monomial_le_degreeOf i hα).trans (hdeg i)
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = homogenization q D E E' := ⟨_, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : MvPowerSeries σ K, B = ∏ i, τ (h i) ^ D := ⟨_, rfl⟩
    have hP : homogenization q D (fun i => C (m i)⁻¹ * τ (m i * U i)) (fun i => C (m' i)⁻¹ * τ (m' i * U' i))
        = B * Q := by
      rw [hF', hG', homogenization_mul_common_factor q D E E' (fun i => τ (h i)) hsupp, hB, hQ]
    have cP := hasCoeffsIn_homogenization q D _ _ hqz cF' cG'
    apply hasUnitCoeff_of_gaussNorm_eq_one_of_coeffIdealFG hG hBs hwz (coeffIdealFG_homogenization hCC hN hLlev q D _ _
      (fun i => coeffsInSubfield_mul (coeffsInSubfield_C (inv_mem (hmL i))) (τL _ (mul_mem (hmL i) (hUL i))))
      (fun i => coeffsInSubfield_mul (coeffsInSubfield_C (inv_mem (hm'L i))) (τL _ (mul_mem (hm'L i) (hU'L i)))) cF' cG' hqz) cP
    rw [hP]
    have hμ0 : ∀ i, m i / a i ≠ 0 := fun i => div_ne_zero (hm0 i) (ha0 i)
    have hν0 : ∀ i, m' i / b i ≠ 0 := fun i => div_ne_zero (hm'0 i) (hb0 i)
    have hFE : (fun i => C (m i / a i) * E i) = fun i => C (a i)⁻¹ * τ (n i) := funext fun i => by
      rw [hE, ← mul_assoc, ← map_mul]
      have := hm0 i; have := ha0 i
      rw [show m i / a i * (m i)⁻¹ = (a i)⁻¹ by field_simp]
    have hGE : (fun i => C (m' i / b i) * E' i) = fun i => C (b i)⁻¹ * τ (d i) := funext fun i => by
      rw [hE', ← mul_assoc, ← map_mul]
      have := hm'0 i; have := hb0 i
      rw [show m' i / b i * (m' i)⁻¹ = (b i)⁻¹ by field_simp]
    have hμ1 : ∀ i, IsValueOneElement w (m i / a i)⁻¹ := fun i => by
      rw [inv_div, div_eq_mul_inv]
      refine ⟨w.R.mul_mem (hcond i).2.2.2.2.1.1 (hmU i).2.2, ?_⟩
      rw [w.mul _ (hcond i).2.2.2.2.1.1 _ (hmU i).2.2, hva,
        ← w.mul _ (hmU i).1 _ (hmU i).2.2, mul_inv_cancel₀ (hm0 i), w.one]
    have hν1 : ∀ i, IsValueOneElement w (m' i / b i)⁻¹ := fun i => by
      rw [inv_div, div_eq_mul_inv]
      refine ⟨w.R.mul_mem (hcond i).2.2.2.2.2.1.1 (hm'U i).2.2, ?_⟩
      rw [w.mul _ (hcond i).2.2.2.2.2.1.1 _ (hm'U i).2.2, hvb,
        ← w.mul _ (hm'U i).1 _ (hm'U i).2.2, mul_inv_cancel₀ (hm'0 i), w.one]
    have hκ : ∀ α, IsValueOneElement w (pairScale (fun i => m i / a i) (fun i => m' i / b i) D α)⁻¹ := fun α => by
      unfold pairScale
      rw [← Finset.prod_inv_distrib]
      exact isValueOneElement_prod _ _ fun i _ => by
        rw [mul_inv, ← inv_pow, ← inv_pow]; exact isValueOneElement_mul (isValueOneElement_pow (hμ1 i) _) (isValueOneElement_pow (hν1 i) _)
    have gQ : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w Q = 1 := by
      have := hind D (rescaleCoeffs q (fun i => m i / a i) (fun i => m' i / b i) D) (fun α => by
          rw [coeff_rescaleCoeffs]
          refine ⟨w.R.mul_mem (hzw (hqz α)) (hκ α).1, ?_⟩
          rw [w.mul _ (hzw (hqz α)) _ (hκ α).1, (hκ α).2, mul_one]
          exact (hwz.2 _ (hqz α)).1)
        ⟨α₀, by rw [coeff_rescaleCoeffs, w.mul _ (hzw (hqz α₀)) _ (hκ α₀).1, (hκ α₀).2, mul_one]; exact toFun_eq_one_of_isUnitIn_of_hasCenter hwz hα₀⟩
        (fun i => MvPolynomial.degreeOf_le_iff.2 fun β hβ => hsupp β (support_rescaleCoeffs_subset _ _ _ _ hβ) i)
      change Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w (homogenization (rescaleCoeffs q (fun i => m i / a i) (fun i => m' i / b i) D) D
        (fun i => C (a i)⁻¹ * τ (n i)) (fun i => C (b i)⁻¹ * τ (d i))) = 1 at this
      rw [← hFE, ← hGE, homogenization_rescaleCoeffs q D E E' hμ0 hν0] at this
      rw [hQ]; exact this
    have hBτ : B = τ (∏ i, h i ^ D) := by rw [hB, map_prod]; simp_rw [map_pow]
    have hhD : (∏ i, h i ^ D) ∈ z := z.prod_mem fun i _ => z.pow_mem (hhz i) _
    have gB : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.gaussNorm w B = 1 := by
      rw [hBτ]; exact gτ _ hhD (isUnitIn_prod _ _ fun i _ => isUnitIn_pow (hhξ i) _)
    have cB : HasCoeffsIn (z : Set K) B := by rw [hBτ]; exact hkeep _ hhD
    have hProdUnit : IsUnitIn w.R (∏ i, (m i * m' i) ^ D) :=
      isUnitIn_prod _ _ fun i _ => isUnitIn_pow (isUnitIn_mul (hmU i) (hm'U i)) _
    have hProdMulQ : C (∏ i, (m i * m' i) ^ D) * Q
        = homogenization q D (fun i => C (m' i) * τ (n i)) (fun i => C (m i) * τ (d i)) := by
      have e1 : (fun i => C (m' i) * τ (n i)) = fun i => C (m i * m' i) * E i := funext fun i => by
        rw [hE, ← mul_assoc, ← map_mul]
        have := hm0 i
        rw [show m i * m' i * (m i)⁻¹ = m' i by field_simp]
      have e2 : (fun i => C (m i) * τ (d i)) = fun i => C (m i * m' i) * E' i := funext fun i => by
        rw [hE', ← mul_assoc, ← map_mul]
        have := hm'0 i
        rw [show m i * m' i * (m' i)⁻¹ = m i by field_simp]
      rw [e1, e2, homogenization_mul_common_factor q D E E' (fun i => C (m i * m' i)) hsupp, hQ, map_prod]
      simp_rw [map_pow]
    have cMQ : HasCoeffsIn (z : Set K) (C (∏ i, (m i * m' i) ^ D) * Q) := by
      rw [hProdMulQ]
      exact hasCoeffsIn_homogenization q D _ _ hqz (fun i => hasCoeffsIn_mul (hasCoeffsIn_C (hm'z i)) (hkeep _ (hcond i).1))
        (fun i => hasCoeffsIn_mul (hasCoeffsIn_C (hmz i)) (hkeep _ (hcond i).2.1))
    have cQw : HasCoeffsIn (w.R : Set K) Q := by
      rw [hQ]
      exact hasCoeffsIn_homogenization q D _ _ (fun α => hzw (hqz α))
        (fun i => by
          rw [hE]; exact hasCoeffsIn_mul (hasCoeffsIn_C (hmU i).2.2) (hasCoeffsIn_mono hzw (hkeep _ (hcond i).1)))
        (fun i => by
          rw [hE']; exact hasCoeffsIn_mul (hasCoeffsIn_C (hm'U i).2.2) (hasCoeffsIn_mono hzw (hkeep _ (hcond i).2.1)))
    have hBL : CoeffsInSubfield L B := by rw [hBτ]; exact τL _ (prod_mem fun i _ => pow_mem (hhL i) _)
    have cMQc : GaussNormMultiplicativity.CoeffIdealFG z (C (∏ i, (m i * m' i) ^ D) * Q) := by
      rw [hProdMulQ]
      exact coeffIdealFG_homogenization hCC hN hLlev q D _ _ (fun i => coeffsInSubfield_mul (coeffsInSubfield_C (hm'L i)) (τL _ (hnL i)))
        (fun i => coeffsInSubfield_mul (coeffsInSubfield_C (hmL i)) (τL _ (hdL i)))
        (fun i => hasCoeffsIn_mul (hasCoeffsIn_C (hm'z i)) (hkeep _ (hcond i).1))
        (fun i => hasCoeffsIn_mul (hasCoeffsIn_C (hmz i)) (hkeep _ (hcond i).2.1)) hqz
    rw [gaussNorm_mul_of_coeffIdealFG hG hBs hwz hProdUnit (coeffIdealFG_of_coeffsInSubfield hCC hN hLlev hBL cB) cMQc cMQ cB cQw, gB, gQ, one_mul]
