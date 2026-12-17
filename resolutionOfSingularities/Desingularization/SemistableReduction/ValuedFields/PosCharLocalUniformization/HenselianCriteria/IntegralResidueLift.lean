import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.HenselianCriteria.ResidueDerivative
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting
open Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.SemistableNormalForm Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation

lemma isIntegral_aeval_of_isIntegral {F A : Type*} [Field F] [CommRing A] [Algebra F A] {a : A} (ha : IsIntegral F a)
    (h : Polynomial F) : IsIntegral F (aeval a h) := by
  refine Polynomial.induction_on h (fun c => ?_) (fun p q hp hq => ?_) (fun k c hk => ?_)
  · rw [aeval_C]; exact isIntegral_algebraMap
  · rw [aeval_add]; exact hp.add hq
  · rw [pow_succ, ← mul_assoc, aeval_mul, aeval_X]; exact hk.mul ha

set_option maxHeartbeats 800000 in
theorem exists_lift_residue (p : ℕ) {Ω : Type u} [Field Ω] (w : Valuation Ω ℝ≥0) (C : Subfield Ω) : liftResidue p w C := by
  classical
  intro _ _ L r s _ hI K hK n Wb α hind hsep hgen
  set E := adjoin (residueFieldAt w (⊥ : IntermediateField C Ω)) (Set.range Wb)
  have hmemK : ∀ y : K, (y : residueFieldKaehler w) ∈ residueFieldAt w L := fun y => by rw [← hK]; exact y.2
  have hmem : ∀ a ∈ L, w a ≤ 1 → Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w a ∈ K := fun a ha h1 => by
    show Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w a ∈ K.toSubfield
    rw [hK]; exact Subfield.subset_closure ⟨a, ⟨ha, h1⟩, rfl⟩
  choose W hWL hW1 hWr using fun l => exists_lift_residueField w L (hmemK (Wb l))
  obtain ⟨θ0, hθL, hθ1, hθr⟩ := exists_lift_residueField w L (hmemK α)
  have hαi : IsIntegral E α := hsep.isIntegral
  have hint : ∀ h : Polynomial E, IsIntegral E (aeval α h) := fun h => isIntegral_aeval_of_isIntegral hαi h
  have halg : ∀ y : K, IsAlgebraic E y := fun y => by
    obtain ⟨h, rfl⟩ := hgen y; exact (hint h).isAlgebraic
  obtain rfl : n = s := degree_eq_separableDegree L hI K hK Wb hind halg W hWL hW1 hWr
  have hW := linearIndependent_of_residue_linearIndependent K Wb hind W hW1 hWr
  have hWf : (fun l => Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (W l)) = fun l => (Wb l : residueFieldKaehler w) := funext hWr
  have hc : ∀ G : Polynomial (MvPolynomial (Fin n) (liftingBase w C)), ∀ i,
      w (((liftPolynomial G).map (evalWeight C W)).coeff i) ≤ 1 ∧ Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (((liftPolynomial G).map (evalWeight C W)).coeff i) =
        (G.map (MvPolynomial.aeval (fun l => (Wb l : residueFieldKaehler w))).toRingHom).coeff i := fun G i => by
    rw [coeff_map, coeff_polynomialLift, coeff_map]
    have := residue_eval_mvPolynomialLift W hW1 (G.coeff i)
    rw [hWf] at this
    exact ⟨this.1, this.2⟩
  have hev : ∀ G : Polynomial (MvPolynomial (Fin n) (liftingBase w C)),
      Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (((liftPolynomial G).map (evalWeight C W)).eval θ0) =
        (((G.map (MvPolynomial.aeval Wb).toRingHom).eval α : K) : residueFieldKaehler w) := fun G => by
    rw [(residue_eval_lift _ _ (hc G) hθ1).2, hθr, eval_congr_residue K Wb α G]
  have hD : ∀ D : MvPolynomial (Fin n) (liftingBase w C), w (evalWeight C W (liftMvPolynomial D)) ≤ 1 ∧
      Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (evalWeight C W (liftMvPolynomial D)) = (MvPolynomial.aeval Wb D : residueFieldKaehler w) := fun D => by
    have := residue_eval_mvPolynomialLift W hW1 D
    rw [hWf, ← Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.aeval_coe] at this
    exact this
  set g := minpoly E α with hgdef
  have hg0 : aeval α g = 0 := minpoly.aeval E α
  have hgm : g.Monic := minpoly.monic hαi
  obtain ⟨G, D, hD0, hGe⟩ := derivative_residue_ne_zero K Wb g
  have hGα : (G.map (MvPolynomial.aeval Wb).toRingHom).eval α = 0 := by
    rw [hGe, eval_mul, eval_C, eval_map_algebraMap, hg0, mul_zero]
  have hGc : ∀ i, MvPolynomial.aeval Wb (G.coeff i) = MvPolynomial.aeval Wb D * (g.coeff i : K) := fun i => by
    have := congrArg (fun f => Polynomial.coeff f i) hGe
    simp only [coeff_map, coeff_C_mul] at this
    exact this
  set N := g.natDegree
  have hGz : ∀ i, N < i → G.coeff i = 0 := fun i hi => hind (by
    rw [hGc, coeff_eq_zero_of_natDegree_lt hi]; simp)
  have hGN : MvPolynomial.aeval Wb (G.coeff N) = MvPolynomial.aeval Wb D := by
    rw [hGc, hgm.coeff_natDegree, OneMemClass.coe_one, mul_one]
  have hPN : w (evalWeight C W ((liftPolynomial G).coeff N)) = 1 := by
    rw [coeff_polynomialLift]
    refine TameExtensionCompatibility.ResidueReduction.valuation_eq_one_of_residue_ne_zero (hD _).1 ?_
    change Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w _ ≠ 0
    rw [(hD _).2, hGN]
    exact fun h => hD0 (Subtype.ext h)
  have hPnat : (liftPolynomial G).natDegree = N := by
    refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [coeff_polynomialLift, hGz i (by exact_mod_cast hi), mvPolynomialLift_zero]
    · intro h0; rw [h0, map_zero, map_zero] at hPN; exact zero_ne_one hPN
  have hP0 : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (((liftPolynomial G).map (evalWeight C W)).eval θ0) = 0 := by
    rw [hev, hGα, ZeroMemClass.coe_zero]
  have hP1 : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w ((derivative ((liftPolynomial G).map (evalWeight C W))).eval θ0) ≠ 0 := by
    rw [(residue_eval_lift _ _ (residue_derivative_lift _ _ (hc G)) hθ1).2, hθr, derivative_map, ← eval_congr_residue K Wb α,
      ← derivative_map, hGe, derivative_C_mul, eval_mul, eval_C, derivative_map, eval_map_algebraMap]
    intro h
    have h' : MvPolynomial.aeval Wb D * aeval α (derivative g) = 0 := Subtype.ext h
    rcases mul_eq_zero.1 h' with h1 | h1
    · exact hD0 h1
    · exact hsep.aeval_derivative_ne_zero hg0 (Subtype.ext (congrArg Subtype.val h1))
  have hPe := residue_eval_lift _ _ (hc G) hθ1
  have hPd := residue_eval_lift _ _ (residue_derivative_lift _ _ (hc G)) hθ1
  refine ⟨W, θ0, liftPolynomial G, hWL, hθL, hW, hθ1, fun i d => by rw [coeff_polynomialLift]; exact valuation_mvPolynomialLift_le _ d,
    by rw [leadingCoeff, hPnat]; exact hPN,
    (TameExtensionCompatibility.ResidueReduction.residue_eq_zero_iff hPe.1).1 hP0,
    TameExtensionCompatibility.ResidueReduction.valuation_eq_one_of_residue_ne_zero hPd.1 hP1, ?_⟩
  intro u hu hu1
  obtain ⟨h, hh⟩ := hgen ⟨Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w u, hmem u hu hu1.le⟩
  obtain ⟨G', D', hD'0, hG'e⟩ := derivative_residue_ne_zero K Wb h
  have hDl1 : w (evalWeight C W (liftMvPolynomial D')) = 1 := by
    refine TameExtensionCompatibility.ResidueReduction.valuation_eq_one_of_residue_ne_zero (hD D').1 ?_
    change Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w _ ≠ 0
    rw [(hD D').2]; exact fun h0 => hD'0 (Subtype.ext h0)
  have hQ := residue_eval_lift _ _ (hc G') hθ1
  have hQr : Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w (((liftPolynomial G').map (evalWeight C W)).eval θ0) = (MvPolynomial.aeval Wb D' : residueFieldKaehler w) * Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w u := by
    rw [hev, hG'e, eval_mul, eval_C, eval_map_algebraMap, hh]; rfl
  have hq1 : w (((liftPolynomial G').map (evalWeight C W)).eval θ0 / evalWeight C W (liftMvPolynomial D')) ≤ 1 := by
    rw [map_div₀, hDl1, div_one]; exact hQ.1
  refine ⟨liftPolynomial G', liftMvPolynomial D', fun i d => by rw [coeff_polynomialLift]; exact valuation_mvPolynomialLift_le _ d, valuation_mvPolynomialLift_le D', hDl1, ?_⟩
  refine valuation_sub_lt_of_residue_eq hu1.le hq1 ?_
  have hi : w (evalWeight C W (liftMvPolynomial D'))⁻¹ ≤ 1 := by rw [map_inv₀, hDl1, inv_one]
  change TameExtensionCompatibility.ResidueReduction.residueMap w u = TameExtensionCompatibility.ResidueReduction.residueMap w (_ / _)
  rw [div_eq_mul_inv, TameExtensionCompatibility.ResidueReduction.residue_mul hQ.1 hi, TameExtensionCompatibility.ResidueReduction.residue_inv hDl1]
  change Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w u = Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w _ * (Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarValuation.rationalRank w _)⁻¹
  rw [hQr, (hD D').2]
  have hne : (MvPolynomial.aeval Wb D' : residueFieldKaehler w) ≠ 0 := fun h0 => hD'0 (Subtype.ext h0)
  field_simp

end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.ResidueLifting
