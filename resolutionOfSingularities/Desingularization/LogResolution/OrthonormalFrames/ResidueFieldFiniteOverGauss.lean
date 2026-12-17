import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.OrthonormalFrames.ResidueClassesConstant
import Desingularization.LogResolution.OrthonormalFrames.CoeffFieldClosed
open scoped NNReal Topology
open MvPowerSeries Filter

universe u
namespace Desingularization.LogResolution.DeckTransformations.ReductionRelations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NilpotentDerivations.Reduction Desingularization.LogResolution.DeckTransformations.TateFractionField Desingularization.PowerSeriesHomomorphisms.BoundedSeriesTaylorMap Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration Desingularization.LogResolution.DeckTransformations.AdjoinRangeClosure Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis
  Desingularization.LogResolution.DeckTransformations.CompletedCompositum

private lemma not_linearIndependent_of_mul_mem_span {R M S : Type*} [CommRing R] [IsDomain R] [CommRing M] [Algebra R M]
    [CommRing S] (ψ : M →+* S) (hψ : Function.Injective ψ) {d : ℕ}
    (f : Fin (d + 1) → M) (q : Fin (d + 1) → R) (hq : ∀ k, q k ≠ 0)
    (β : Fin d → S) (pp : Fin (d + 1) → Fin d → R)
    (hrel : ∀ k, ψ (algebraMap R M (q k) * f k) = ∑ i, ψ (algebraMap R M (pp k i)) * β i) :
    ¬ LinearIndependent R f := by
  classical
  intro hli
  letI : Module R S := Module.compHom S (ψ.comp (algebraMap R M))
  have hsm : ∀ (r : R) (s : S), r • s = ψ (algebraMap R M r) * s := fun _ _ => rfl
  set g : Fin (d + 1) → S := fun k => ψ (algebraMap R M (q k) * f k) with hg
  have hgli : LinearIndependent R g := by
    rw [Fintype.linearIndependent_iff]
    intro a ha k
    have h1 : ψ (∑ k, (a k * q k) • f k) = ψ 0 := by
      rw [map_zero, ← ha, map_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      show ψ ((a k * q k) • f k) = a k • ψ (algebraMap R M (q k) * f k)
      rw [hsm, Algebra.smul_def]
      simp only [map_mul, mul_assoc]
    have h3 := Fintype.linearIndependent_iff.1 hli (fun k => a k * q k) (hψ h1) k
    exact (mul_eq_zero.1 h3).resolve_right (hq k)
  have hspan : Set.range g ≤ Submodule.span R (Set.range β) := by
    rintro _ ⟨k, rfl⟩
    have e : g k = ∑ i, pp k i • β i := by
      rw [hg]; simp only [hsm]; exact hrel k
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hc := linearIndependent_le_span' g hgli (Set.range β) hspan
  have h2 : Fintype.card (Set.range β) ≤ d := (Fintype.card_range_le β).trans (by simp)
  rw [Cardinal.mk_fintype, Fintype.card_fin] at hc
  have hc' : d + 1 ≤ Fintype.card (Set.range β) := by exact_mod_cast hc
  omega

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n n' j m : ℕ}
variable {T : SettingWithHull p η n n' j m} {M : ℕ} {h : Fin M → K} {A : Matrix (Fin M) (Fin M) P}

private lemma mem_sup_fieldRange_of_mem_generatedSubring (T : SettingWithHull p η n n' j m) {x : P} (hx : x ∈ generatedSubring T.toUltrametricSetting) :
    x ∈ T.K' ⊔ η.fieldRange.toSubfield := by
  have hle : generatedSubring T.toUltrametricSetting ≤ (T.K' ⊔ η.fieldRange.toSubfield).toSubring := by
    show Subring.closure ((T.K' : Set P) ∪ Set.range η) ≤ _
    rw [Subring.closure_le]
    refine Set.union_subset (fun z hz => (le_sup_left : T.K' ≤ T.K' ⊔ η.fieldRange.toSubfield) hz) ?_
    rintro _ ⟨g, rfl⟩
    exact (le_sup_right : η.fieldRange.toSubfield ≤ T.K' ⊔ η.fieldRange.toSubfield) ⟨g, rfl⟩
  exact hle hx

private lemma coe_eval_ambientField (T : SettingWithHull p η n n' j m) {r : ℕ} (Q : MvPolynomial (Fin r) T.KK)
    (xs : Fin r → T.KK) :
    ((MvPolynomial.eval xs Q : T.KK) : P) =
      MvPolynomial.eval (fun a => (xs a : P)) (MvPolynomial.map T.KK.subtype Q) := by
  rw [MvPolynomial.eval_map]
  have := MvPolynomial.eval₂_comp_left T.KK.subtype (RingHom.id T.KK) xs Q
  rw [RingHom.comp_id] at this
  exact this

set_option maxHeartbeats 1000000 in
theorem exists_not_linearIndependent_of_residueFieldFiniteOverGauss [Fact p.Prime] [CharP P p] (hRFp : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.ResidueFieldFiniteOverGauss.{u} p) (hR : RestrictTaylorProperties T) (hFlagBasis : IsOrthonormalFlagBasis T.toUltrametricSetting h A)
    (wb : Fin m → MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P))
    (hwb : ∀ i, wb i ∈ Algebra.adjoin (residueSubfield T.K') (Set.range (frameVectorReduction hR hFlagBasis)))
    (hind : AlgebraicIndependent (residueSubfield T.K') wb) :
    ∃ D : ℕ, ∀ f : Fin (D + 1) → reductionSubalgebra hR,
      ¬ LinearIndependent (Algebra.adjoin (residueSubfield T.K') (Set.range wb))
        fun i => (f i : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) := by
  classical
  obtain ⟨W, hW, hWr⟩ := exists_polynomial_lift_of_mem_adjoin_frameVectorReduction hR hFlagBasis wb hwb
  set wK : Fin m → T.KK := fun i => evalAmbient (W i) (fun I => (hW i I).1) (frameVectorAmbient hFlagBasis) with hwK
  have hw1 : ∀ i, ‖(wK i : P)‖ ≤ 1 := fun i => norm_evalAmbient_le_one hR hFlagBasis (W i) (hW i)
  have hwr : ∀ i, (wb i : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) = Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (wK i)) := fun i => (hWr i).symm
  have hG : IsGaussVariables T.K' (fun i => (wK i : P)) := isGaussVariables_of_algebraicIndependent_reduction hR wK hw1 wb hwr hind
  haveI : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.big.sph
  haveI : CompleteSpace T.KK := by exact T.closed.completeSpace_coe
  haveI : CharP T.KK p := (RingHom.charP_iff_charP T.KK.subtype p).2 inferInstance
  haveI : CharP K p := (RingHom.charP_iff_charP (η : K →+* P) p).2 inferInstance
  have hK'c : IsClosed ((T.K'.comap T.KK.subtype : Subfield T.KK) : Set T.KK) := by
    haveI : CompleteSpace T.K' := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete T.sph
    exact (completeSpace_coe_iff_isComplete.1 inferInstance).isClosed.preimage continuous_subtype_val
  have hGE : IsGaussVariables (T.K'.comap T.KK.subtype) wK := by
    refine ⟨hw1, fun Q hQ I => ?_⟩
    have h1 := hG.2 (MvPolynomial.map T.KK.subtype Q) (fun J => by rw [MvPolynomial.coeff_map]; exact hQ J) I
    rw [MvPolynomial.coeff_map, ← coe_eval_ambientField T Q wK] at h1
    exact h1
  obtain ⟨y, hy⟩ := T.ysep
  have hmemF : ∀ z : T.KK, (z : P) ∈ generatedSubring T.toUltrametricSetting → z ∈ (Desingularization.LogResolution.DeckTransformations.CompletedCompositum.pBasisDatum T y hy).completedCompositum := fun z hz =>
    Desingularization.LogResolution.DeckTransformations.CompletedCompositum.mem_completedCompositum_pBasisDatum T y hy z (mem_sup_fieldRange_of_mem_generatedSubring T hz)
  have hRF' : ∃ (d : ℕ) (b : Fin d → T.KK), (∀ i, b i ∈ (Desingularization.LogResolution.DeckTransformations.CompletedCompositum.pBasisDatum T y hy).completedCompositum ∧ ‖b i‖ ≤ 1) ∧
      ∀ a ∈ (Desingularization.LogResolution.DeckTransformations.CompletedCompositum.pBasisDatum T y hy).completedCompositum, ‖a‖ ≤ 1 →
        ∃ (Q : MvPolynomial (Fin m) T.KK) (Pp : Fin d → MvPolynomial (Fin m) T.KK),
          (∀ I, Q.coeff I ∈ T.K'.comap T.KK.subtype ∧ ‖Q.coeff I‖ ≤ 1) ∧ (∃ I, ‖Q.coeff I‖ = 1) ∧
          (∀ i I, (Pp i).coeff I ∈ T.K'.comap T.KK.subtype ∧ ‖(Pp i).coeff I‖ ≤ 1) ∧
          ‖MvPolynomial.eval wK Q * a - ∑ i, MvPolynomial.eval wK (Pp i) * b i‖ < 1 :=
    hRFp T.KK (T.K'.comap T.KK.subtype) hK'c K (Desingularization.LogResolution.DeckTransformations.CompletedCompositum.pBasisDatum T y hy) wK
      (fun i => ⟨hmemF _ (evalAmbient_mem_generatedSubring hFlagBasis (W i) _), hw1 i⟩) hGE
  obtain ⟨d, b, hbF, hrel⟩ := hRF'
  refine ⟨d, fun f hli => ?_⟩
  choose z hzS hz1 hzr using fun k => exists_lift_of_mem_reductionSubalgebra hR (f k : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) (f k).2
  choose Q Pp hQc hQ1 hPc hlt using fun k => hrel (z k) (hmemF _ (hzS k)) (hz1 k)
  have hmapc : ∀ (R : MvPolynomial (Fin m) T.KK),
      (∀ I, R.coeff I ∈ T.K'.comap T.KK.subtype ∧ ‖R.coeff I‖ ≤ 1) →
      ∀ I, (MvPolynomial.map T.KK.subtype R).coeff I ∈ T.K' ∧
        ‖(MvPolynomial.map T.KK.subtype R).coeff I‖ ≤ 1 :=
    fun R hR' I => by rw [MvPolynomial.coeff_map]; exact hR' I
  have hred : ∀ (R : MvPolynomial (Fin m) T.KK),
      (∀ I, R.coeff I ∈ T.K'.comap T.KK.subtype ∧ ‖R.coeff I‖ ≤ 1) →
      ∃ R₀ : MvPolynomial (Fin m) (residueSubfield T.K'), ‖((MvPolynomial.eval wK R : T.KK) : P)‖ ≤ 1 ∧
        Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (MvPolynomial.eval wK R)) =
          ((MvPolynomial.aeval wb R₀ : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) ∧
        ∀ I, ‖R.coeff I‖ = 1 → R₀.coeff I ≠ 0 := by
    intro R hR'
    obtain ⟨R', R₀, hR'm, hR'r⟩ := exists_unitBall_lift_and_reduction T.K' _ (hmapc R hR')
    have he : evalAmbient (MvPolynomial.map T.KK.subtype R) (fun I => (hmapc R hR' I).1) wK =
        MvPolynomial.eval wK R :=
      Subtype.ext (by rw [coe_evalAmbient, coe_eval_ambientField])
    refine ⟨R₀, ?_, ?_, fun I hI => ?_⟩
    · rw [coe_eval_ambientField]; exact norm_eval_le_of_norm_coeff_le hw1 _ zero_le_one fun J => (hmapc R hR' J).2
    · rw [← he]; exact reduction_restrictTaylor_evalAmbient hR wK hw1 wb hwr _ (hmapc R hR') R' R₀ hR'm hR'r
    · intro h0
      have h6 := congrArg (MvPolynomial.coeff I) hR'r
      rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map, h0, map_zero] at h6
      have h7 : ‖((R'.coeff I : Desingularization.NilpotentDerivations.Reduction.unitBall P) : P)‖ = 1 := by
        have := congrArg (MvPolynomial.coeff I) hR'm
        rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map] at this
        rw [show ((R'.coeff I : Desingularization.NilpotentDerivations.Reduction.unitBall P) : P) = ((R.coeff I : T.KK) : P) from this]; exact hI
      exact (Desingularization.NilpotentDerivations.Reduction.residue_ne_zero_iff _).2 h7 h6
  choose Q₀ hQn hQr hQ0 using fun k => hred (Q k) (hQc k)
  choose P₀ hPn hPr hP0 using fun k i => hred (Pp k i) (hPc k i)
  set β : Fin d → MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P) := fun i => Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (b i)) with hβ
  have hrelk : ∀ k, ((MvPolynomial.aeval wb (Q₀ k) * (f k : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) :
      MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) =
      ∑ i, ((MvPolynomial.aeval wb (P₀ k i) : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) :
        MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) * β i := by
    intro k
    have hx1 : ‖((MvPolynomial.eval wK (Q k) * z k : T.KK) : P)‖ ≤ 1 := by
      rw [Subfield.coe_mul, norm_mul]; exact mul_le_one₀ (hQn k) (norm_nonneg _) (hz1 k)
    have hterm : ∀ i, ‖((MvPolynomial.eval wK (Pp k i) * b i : T.KK) : P)‖ ≤ 1 := fun i => by
      rw [Subfield.coe_mul, norm_mul]; exact mul_le_one₀ (hPn k i) (norm_nonneg _) (hbF i).2
    have hy1 : ‖((∑ i, MvPolynomial.eval wK (Pp k i) * b i : T.KK) : P)‖ ≤ 1 := by
      have e : ((∑ i, MvPolynomial.eval wK (Pp k i) * b i : T.KK) : P) =
          ∑ i, ((MvPolynomial.eval wK (Pp k i) * b i : T.KK) : P) := map_sum T.KK.subtype _ _
      rw [e]
      exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun i _ => hterm i
    have hxy : ‖((MvPolynomial.eval wK (Q k) * z k : T.KK) : P) -
        ((∑ i, MvPolynomial.eval wK (Pp k i) * b i : T.KK) : P)‖ < 1 := hlt k
    have e := reduction_restrictTaylor_eq_of_norm_sub_lt_one hR hx1 hy1 hxy
    have eL : ((MvPolynomial.aeval wb (Q₀ k) * (f k : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) :
        MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) : MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) =
        Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (MvPolynomial.eval wK (Q k) * z k)) := by
      rw [MvPolynomial.coe_mul, ← hQr k, ← hzr k, (hR.add _ _).2,
        Desingularization.NilpotentDerivations.Reduction.reduction_mul (hasIntegralCoeffs_restrictTaylor hR (hQn k)) (hasIntegralCoeffs_restrictTaylor hR (hz1 k))]
    have eR : Desingularization.NilpotentDerivations.Reduction.reduction (T.restrictTaylor (∑ i, MvPolynomial.eval wK (Pp k i) * b i)) =
        ∑ i, ((MvPolynomial.aeval wb (P₀ k i) : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) :
          MvPowerSeries (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) * β i := by
      rw [← restrictTaylorHom_apply hR, map_sum]
      rw [(reduction_sum_and_hasIntegralCoeffs_sum Finset.univ _ fun i => by rw [restrictTaylorHom_apply]; exact hasIntegralCoeffs_restrictTaylor hR (hterm i)).1]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [restrictTaylorHom_apply, (hR.add _ _).2, Desingularization.NilpotentDerivations.Reduction.reduction_mul (hasIntegralCoeffs_restrictTaylor hR (hPn k i)) (hasIntegralCoeffs_restrictTaylor hR (hbF i).2), hPr k i]
    rw [eL, e, eR]
  have hmem : ∀ R₀ : MvPolynomial (Fin m) (residueSubfield T.K'),
      MvPolynomial.aeval wb R₀ ∈ Algebra.adjoin (residueSubfield T.K') (Set.range wb) := fun R₀ => by
    rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨_, rfl⟩
  refine not_linearIndependent_of_mul_mem_span (R := Algebra.adjoin (residueSubfield T.K') (Set.range wb))
    (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin m) (R := Desingularization.NilpotentDerivations.Reduction.residueField P))
    (MvPolynomial.coe_injective (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)) (fun k => (f k : MvPolynomial (Fin m) (Desingularization.NilpotentDerivations.Reduction.residueField P)))
    (fun k => ⟨_, hmem (Q₀ k)⟩) (fun k => ?_) β (fun k i => ⟨_, hmem (P₀ k i)⟩) (fun k => ?_) hli
  · intro h0
    have h1 : MvPolynomial.aeval wb (Q₀ k) = 0 := congrArg Subtype.val h0
    have h2 : Q₀ k = 0 := (injective_iff_map_eq_zero _).1 hind _ h1
    obtain ⟨I, hI⟩ := hQ1 k
    exact hQ0 k I hI (by rw [h2, MvPolynomial.coeff_zero_apply])
  · exact hrelk k

end
end Desingularization.LogResolution.DeckTransformations.ReductionRelations
