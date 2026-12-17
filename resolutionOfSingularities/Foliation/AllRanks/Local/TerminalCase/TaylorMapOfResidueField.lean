import Mathlib
import Foliation.Curves.Local.Derivations.MvPowerSeriesHenselian

namespace Foliation.AllRanks.Local.TerminalCase

set_option linter.style.haveILetI false

open MvPowerSeries

section T0

variable {κ K : Type*} [Field κ] [Field K] [Algebra κ K] {d : ℕ} (k : Type*) [Field k] [Algebra k κ] (tt : Fin d → κ)

noncomputable def taylorOnPolynomials : MvPolynomial (Fin d) k →+* MvPowerSeries (Fin d) K :=
  MvPolynomial.eval₂Hom ((MvPowerSeries.C).comp ((algebraMap κ K).comp (algebraMap k κ)))
    (fun q => MvPowerSeries.C (algebraMap κ K (tt q)) + MvPowerSeries.X q)

theorem constantCoeff_taylorOnPolynomials (p : MvPolynomial (Fin d) k) :
    constantCoeff (taylorOnPolynomials (K := K) k tt p) = algebraMap κ K (MvPolynomial.aeval tt p) := by
  have h : (constantCoeff).comp (taylorOnPolynomials (K := K) k tt) = (algebraMap κ K).comp (MvPolynomial.aeval tt).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp [taylorOnPolynomials]
    · intro q
      simp [taylorOnPolynomials]
  exact RingHom.congr_fun h p

theorem isUnit_taylorOnPolynomials (htt : AlgebraicIndependent k tt) {p : MvPolynomial (Fin d) k} (hp : p ≠ 0) :
    IsUnit (taylorOnPolynomials (K := K) k tt p) := by
  rw [isUnit_iff_constantCoeff, constantCoeff_taylorOnPolynomials]
  refine IsUnit.mk0 _ ?_
  rw [ne_eq, map_eq_zero_iff _ (algebraMap κ K).injective]
  intro h
  exact hp (htt (by rw [h, map_zero]))

noncomputable def taylorOnFractions (htt : AlgebraicIndependent k tt) :
    FractionRing (MvPolynomial (Fin d) k) →+* MvPowerSeries (Fin d) K :=
  IsLocalization.lift (M := nonZeroDivisors (MvPolynomial (Fin d) k)) (g := taylorOnPolynomials k tt)
    (fun p => isUnit_taylorOnPolynomials k tt htt (nonZeroDivisors.ne_zero p.2))

abbrev transcendenceSubfield : IntermediateField k κ := IntermediateField.adjoin k (Set.range tt)

noncomputable def taylorOnTranscendenceSubfield (htt : AlgebraicIndependent k tt) : transcendenceSubfield k tt →+* MvPowerSeries (Fin d) K :=
  (taylorOnFractions (K := K) k tt htt).comp htt.aevalEquivField.symm.toRingEquiv.toRingHom

theorem transcendence_mem_transcendenceSubfield (q : Fin d) : tt q ∈ transcendenceSubfield k tt := IntermediateField.subset_adjoin _ _ ⟨q, rfl⟩

theorem taylorOnTranscendenceSubfield_tt (htt : AlgebraicIndependent k tt) (q : Fin d) :
    taylorOnTranscendenceSubfield (K := K) k tt htt ⟨tt q, transcendence_mem_transcendenceSubfield k tt q⟩ = MvPowerSeries.C (algebraMap κ K (tt q)) + MvPowerSeries.X q := by
  have e : htt.aevalEquivField.symm ⟨tt q, transcendence_mem_transcendenceSubfield k tt q⟩ =
      algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) (MvPolynomial.X q) := by
    apply htt.aevalEquivField.injective
    rw [AlgEquiv.apply_symm_apply]
    apply Subtype.ext
    rw [AlgebraicIndependent.aevalEquivField_algebraMap_apply_coe, MvPolynomial.aeval_X]
  show taylorOnFractions (K := K) k tt htt (htt.aevalEquivField.symm ⟨tt q, transcendence_mem_transcendenceSubfield k tt q⟩) = _
  rw [e, taylorOnFractions, IsLocalization.lift_eq]
  simp [taylorOnPolynomials]

theorem constantCoeff_taylorOnTranscendenceSubfield (htt : AlgebraicIndependent k tt) (a : transcendenceSubfield k tt) :
    constantCoeff (taylorOnTranscendenceSubfield (K := K) k tt htt a) = algebraMap κ K (a : κ) := by
  have h : (constantCoeff).comp (taylorOnFractions (K := K) k tt htt) =
      (algebraMap κ K).comp ((transcendenceSubfield k tt).val.toRingHom.comp htt.aevalEquivField.toRingEquiv.toRingHom) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial (Fin d) k))
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, taylorOnFractions, IsLocalization.lift_eq, constantCoeff_taylorOnPolynomials]
    congr 1
    exact (htt.aevalEquivField_algebraMap_apply_coe p).symm
  calc constantCoeff (taylorOnTranscendenceSubfield (K := K) k tt htt a)
      = ((constantCoeff).comp (taylorOnFractions (K := K) k tt htt)) (htt.aevalEquivField.symm a) := rfl
    _ = algebraMap κ K ((htt.aevalEquivField (htt.aevalEquivField.symm a) : transcendenceSubfield k tt) : κ) := by
        rw [h]; rfl
    _ = algebraMap κ K (a : κ) := by rw [AlgEquiv.apply_symm_apply]

end T0

section Ext

variable {κ K : Type*} [Field κ] [Field K] [Algebra κ K] {d : ℕ} (k : Type*) [Field k] [CharZero k] [Algebra k κ]
  (tt : Fin d → κ)

omit [CharZero k] in
theorem mem_maximalIdeal_iff_constantCoeff_eq_zero {σ : Type*} (f : MvPowerSeries σ K) :
    f ∈ IsLocalRing.maximalIdeal (MvPowerSeries σ K) ↔ constantCoeff f = 0 := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff, isUnit_iff_ne_zero, not_not]

theorem exists_taylorMap_residueField (htt : AlgebraicIndependent k tt) [FiniteDimensional (transcendenceSubfield k tt) κ] :
    ∃ T : κ →+* MvPowerSeries (Fin d) K,
      (∀ a : transcendenceSubfield k tt, T (a : κ) = taylorOnTranscendenceSubfield (K := K) k tt htt a) ∧ (∀ c : κ, constantCoeff (T c) = algebraMap κ K c) := by
  classical
  have : CharZero κ := charZero_of_injective_algebraMap (algebraMap k κ).injective
  haveI : CharZero (transcendenceSubfield k tt) := charZero_of_injective_algebraMap (algebraMap k (transcendenceSubfield k tt)).injective
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (transcendenceSubfield k tt) κ
  have hint : IsIntegral (transcendenceSubfield k tt) α := .of_finite _ _
  set pb := IntermediateField.adjoin.powerBasis hint with hpb
  have : HenselianLocalRing (MvPowerSeries (Fin d) K) := Curves.Local.Derivations.mvPowerSeries_henselian (Fin d) K
  set TFh := taylorOnTranscendenceSubfield (K := K) k tt htt with hTFh
  have hccTF : (constantCoeff).comp TFh = (algebraMap κ K).comp (transcendenceSubfield k tt).val.toRingHom :=
    RingHom.ext fun a => constantCoeff_taylorOnTranscendenceSubfield k tt htt a

  have key : ∀ p : Polynomial (transcendenceSubfield k tt), constantCoeff ((p.map TFh).eval (MvPowerSeries.C (algebraMap κ K α))) =
      algebraMap κ K (Polynomial.aeval α p) := by
    intro p
    rw [Polynomial.eval_map, Polynomial.hom_eval₂, hccTF, constantCoeff_C, Polynomial.aeval_def,
      Polynomial.hom_eval₂]
    rfl
  set f := (minpoly (transcendenceSubfield k tt) α).map TFh with hf
  have hmon : f.Monic := (minpoly.monic hint).map _
  have h1 : Polynomial.eval (MvPowerSeries.C (algebraMap κ K α)) f ∈
      IsLocalRing.maximalIdeal (MvPowerSeries (Fin d) K) := by
    rw [mem_maximalIdeal_iff_constantCoeff_eq_zero, hf, key, minpoly.aeval, map_zero]
  have hsep : (minpoly (transcendenceSubfield k tt) α).Separable := Algebra.IsSeparable.isSeparable (transcendenceSubfield k tt) α
  have h2 : IsUnit (Polynomial.eval (MvPowerSeries.C (algebraMap κ K α)) (Polynomial.derivative f)) := by
    rw [isUnit_iff_constantCoeff, hf, Polynomial.derivative_map, key, isUnit_iff_ne_zero, ne_eq,
      map_eq_zero_iff _ (algebraMap κ K).injective]
    exact hsep.aeval_derivative_ne_zero (minpoly.aeval _ _)
  obtain ⟨a, ha, ham⟩ := HenselianLocalRing.is_henselian f hmon _ h1 h2
  have hcca : constantCoeff a = algebraMap κ K α := by
    rw [mem_maximalIdeal_iff_constantCoeff_eq_zero, map_sub, constantCoeff_C, sub_eq_zero] at ham
    exact ham
  letI : Algebra (transcendenceSubfield k tt) (MvPowerSeries (Fin d) K) := TFh.toAlgebra
  have hroot : Polynomial.aeval a (minpoly (transcendenceSubfield k tt) pb.gen) = 0 := by
    rw [hpb, IntermediateField.adjoin.powerBasis_gen, IntermediateField.minpoly_gen, Polynomial.aeval_def,
      ← Polynomial.eval_map]
    exact ha
  set φ0 := pb.lift a hroot with hφ0
  set e : (IntermediateField.adjoin (transcendenceSubfield k tt) ({α} : Set κ)) ≃ₐ[transcendenceSubfield k tt] κ := (IntermediateField.equivOfEq hα).trans IntermediateField.topEquiv with he
  have he_coe : ∀ x : (IntermediateField.adjoin (transcendenceSubfield k tt) ({α} : Set κ)), e x = (x : κ) := fun x => rfl
  refine ⟨φ0.toRingHom.comp e.symm.toRingEquiv.toRingHom, fun b => ?_, fun c => ?_⟩
  · show φ0 (e.symm (algebraMap (transcendenceSubfield k tt) κ b)) = _
    rw [AlgEquiv.commutes, AlgHom.commutes]
    rfl
  · letI : Algebra (transcendenceSubfield k tt) K := ((algebraMap κ K).comp (transcendenceSubfield k tt).val.toRingHom).toAlgebra
    let g1 : (IntermediateField.adjoin (transcendenceSubfield k tt) ({α} : Set κ)) →ₐ[transcendenceSubfield k tt] K :=
      { (constantCoeff).comp φ0.toRingHom with
        commutes' := fun b => by
          show constantCoeff (φ0 (algebraMap (transcendenceSubfield k tt) _ b)) = _
          rw [AlgHom.commutes]
          exact constantCoeff_taylorOnTranscendenceSubfield k tt htt b }
    let g2 : (IntermediateField.adjoin (transcendenceSubfield k tt) ({α} : Set κ)) →ₐ[transcendenceSubfield k tt] K :=
      { (algebraMap κ K).comp ((IntermediateField.adjoin (transcendenceSubfield k tt) ({α} : Set κ)).restrictScalars (transcendenceSubfield k tt)).val.toRingHom with
        commutes' := fun b => rfl }
    have hg : g1 = g2 := by
      apply pb.algHom_ext
      show constantCoeff (φ0 pb.gen) = algebraMap κ K (pb.gen : κ)
      rw [hφ0, PowerBasis.lift_gen, hcca, hpb, IntermediateField.adjoin.powerBasis_gen]
      rfl
    have := congrArg (fun g : (IntermediateField.adjoin (transcendenceSubfield k tt) ({α} : Set κ)) →ₐ[transcendenceSubfield k tt] K => g (e.symm c)) hg
    show constantCoeff (φ0 (e.symm c)) = _
    change g1 (e.symm c) = _
    rw [this]
    show algebraMap κ K ((e.symm c : (IntermediateField.adjoin (transcendenceSubfield k tt) ({α} : Set κ))) : κ) = _
    rw [← he_coe, AlgEquiv.apply_symm_apply]

end Ext

end Foliation.AllRanks.Local.TerminalCase
