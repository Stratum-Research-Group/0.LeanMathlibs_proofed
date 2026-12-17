import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.SemistableReduction.InitialFrames.UnitBallLift
open scoped NNReal
open MvPowerSeries Set

universe u
namespace Desingularization.SemistableReduction.AffinoidFrames.ResidueSubfields
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

lemma eval₂Hom_option_elim_injective_of_transcendental {κ : Type u} [Field κ] {m : ℕ} (K₀ : Subfield κ) {t : κ}
    (htr : Transcendental K₀ t) :
    Function.Injective (MvPolynomial.eval₂Hom ((MvPolynomial.C).comp (algebraMap K₀ κ))
      (fun o : Option (Fin m) => Option.elim o (MvPolynomial.C t) MvPolynomial.X)) := by
  have heq : MvPolynomial.eval₂Hom ((MvPolynomial.C).comp (algebraMap K₀ κ))
      (fun o : Option (Fin m) => Option.elim o (MvPolynomial.C t) MvPolynomial.X) =
      (MvPolynomial.map (Polynomial.aeval t).toRingHom).comp
        (MvPolynomial.optionEquivRight K₀ (Fin m)).toRingEquiv.toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp
    · intro o
      cases o <;> simp
  rw [heq]
  exact (MvPolynomial.map_injective _ (transcendental_iff_injective.1 htr)).comp
    (AlgEquiv.injective _)

variable {P : Type u} [NormedField P] [IsUltrametricDist P] {m : ℕ}

theorem eval₂_ne_zero_of_transcendental_residue (K' : Subfield P) (y : Fin m → MvPowerSeries (Fin m) P)
    (hyR : ∀ l, Desingularization.NonarchimedeanAnalysis.IsRestricted (y l)) (hyI : ∀ l, CoeffsNormLeOne (y l))
    (hG : ∀ (G : MvPolynomial (Fin m) P) I, ‖G.coeff I‖ ≤ Desingularization.NonarchimedeanAnalysis.supNorm (MvPolynomial.aeval y G))
    (ρx : MvPowerSeries (Fin m) P) (x : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) (h0 : constantCoeff ρx = x)
    (hI : ∀ I, I ≠ 0 → ‖coeff I ρx‖ < 1) (htr : Transcendental (residueSubfield K') (residue x))
    (F : MvPolynomial (Option (Fin m)) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) (hFK : ∀ J, ((F.coeff J : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P) ∈ K')
    (J₁ : Option (Fin m) →₀ ℕ) (hF1 : ‖((F.coeff J₁ : Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) : P)‖ = 1) :
    MvPolynomial.eval₂ C (fun o => Option.elim o ρx y) (F.map unitBallSubtype) ≠ 0 := by
  classical
  intro hzero
  set r := IsLocalRing.residue (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) with hr
  set V : Option (Fin m) → MvPowerSeries (Fin m) P := fun o => Option.elim o ρx y with hVdef
  have hρI : CoeffsNormLeOne ρx := by
    intro I
    by_cases h : I = 0
    · subst h; rw [coeff_zero_eq_constantCoeff_apply, h0]; exact norm_coe_le_one x
    · exact (hI I h).le
  have hVI : ∀ o, CoeffsNormLeOne (V o) := by
    intro o; cases o
    · exact hρI
    · exact hyI _
  have hE0 : MvPolynomial.eval₂ C (fun o => liftToUnitBall (V o)) F = 0 := by
    apply map_unitBallSubtype_injective; rw [map_unitBallSubtype_eval₂_liftToUnitBall V hVI, map_zero]; exact hzero
  have hred := congrArg (map (σ := Fin m) r) hE0
  rw [map_residue_eval₂, map_zero] at hred
  set yb : Fin m → MvPowerSeries (Fin m) (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) :=
    fun l => map r (liftToUnitBall (y l)) with hyb
  have hVb : (fun o => map r (liftToUnitBall (V o))) = fun o => Option.elim o (C (residue x)) yb := by
    funext o; cases o
    · exact map_residue_liftToUnitBall_eq_C x h0 hI
    · rfl
  rw [hVb] at hred
  obtain ⟨Gb, hGbdef⟩ : ∃ Gb : MvPolynomial (Fin m) (IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)),
      Gb = MvPolynomial.eval₂ MvPolynomial.C
        (fun o => Option.elim o (MvPolynomial.C (residue x)) MvPolynomial.X) (F.map r) := ⟨_, rfl⟩
  have hGb : MvPolynomial.eval₂Hom C yb Gb = 0 := by
    have e := MvPolynomial.eval₂_comp_left (MvPolynomial.eval₂Hom C yb) MvPolynomial.C
      (fun o => Option.elim o (MvPolynomial.C (residue x)) MvPolynomial.X) (F.map r)
    have hc : (MvPolynomial.eval₂Hom C yb).comp MvPolynomial.C = C := by
      ext a : 1; simp
    have hg : (MvPolynomial.eval₂Hom C yb) ∘
        (fun o => Option.elim o (MvPolynomial.C (residue x)) MvPolynomial.X) =
        fun o => Option.elim o (C (residue x)) yb := by
      funext o; cases o <;> simp
    rw [hGbdef, e, hc, hg]; exact hred
  have hmem : ∀ J, r (F.coeff J) ∈ residueSubfield K' := fun J => residue_mem_residueSubfield _ (hFK J)
  let Ft : MvPolynomial (Option (Fin m)) (residueSubfield K') :=
    ∑ J ∈ F.support, MvPolynomial.monomial J ⟨r (F.coeff J), hmem J⟩
  have hFt : ∀ J, ((Ft.coeff J : residueSubfield K') : IsLocalRing.ResidueField (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P)) = r (F.coeff J) := by
    intro J
    simp only [Ft, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · rfl
    · rw [MvPolynomial.notMem_support_iff.1 h, map_zero]; rfl
  have hmapFt : Ft.map (algebraMap (residueSubfield K') _) = F.map r := by
    ext J; rw [MvPolynomial.coeff_map, MvPolynomial.coeff_map]; exact hFt J
  have hGbFt : Gb = MvPolynomial.eval₂Hom ((MvPolynomial.C).comp (algebraMap (residueSubfield K') _))
      (fun o : Option (Fin m) => Option.elim o (MvPolynomial.C (residue x)) MvPolynomial.X) Ft := by
    rw [hGbdef, ← hmapFt, MvPolynomial.eval₂_map]; rfl
  have hFt0 : Ft ≠ 0 := by
    intro h
    have := hFt J₁
    rw [h, MvPolynomial.coeff_zero_apply, ZeroMemClass.coe_zero] at this
    exact (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).2 hF1 this.symm
  have hGb0 : Gb ≠ 0 := by
    rw [hGbFt]
    exact fun h => hFt0 (eval₂Hom_option_elim_injective_of_transcendental _ htr (h.trans (map_zero _).symm))
  obtain ⟨J₂, hJ₂⟩ := MvPolynomial.ne_zero_iff.1 hGb0
  let sec := Function.surjInv (IsLocalRing.residue_surjective (R := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P))
  let G0 : MvPolynomial (Fin m) (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.ringOfIntegers P) :=
    ∑ J ∈ Gb.support, MvPolynomial.monomial J (sec (Gb.coeff J))
  have hG0 : G0.map r = Gb := by
    ext J
    rw [MvPolynomial.coeff_map]
    simp only [G0, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    rw [Finset.sum_ite_eq']
    split_ifs with h
    · exact Function.surjInv_eq _ _
    · rw [map_zero, MvPolynomial.notMem_support_iff.1 h]
  set G := G0.map unitBallSubtype with hGdef
  have hGJ : ‖G.coeff J₂‖ = 1 := by
    rw [hGdef, MvPolynomial.coeff_map]
    apply (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.residue_ne_zero_iff_norm_eq_one _).1
    rw [← MvPolynomial.coeff_map, hG0]; exact hJ₂
  have halgP : algebraMap P (MvPowerSeries (Fin m) P) = C := RingHom.ext (Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.algebraMap_mvPowerSeries_eq_C _ _)
  have hyG : MvPolynomial.aeval y G = map unitBallSubtype (MvPolynomial.eval₂ C (fun l => liftToUnitBall (y l)) G0) := by
    rw [map_unitBallSubtype_eval₂_liftToUnitBall y hyI, MvPolynomial.aeval_def, halgP]
  have hred2 : map r (MvPolynomial.eval₂ C (fun l => liftToUnitBall (y l)) G0) = 0 := by
    rw [map_residue_eval₂, hG0]; exact hGb
  have hlt : ∀ I, ‖coeff I (MvPolynomial.aeval y G)‖ < 1 := by
    intro I
    rw [hyG, coeff_map]
    apply (residue_eq_zero_iff_norm_lt_one _).1
    have := congrArg (coeff I) hred2
    rw [coeff_map, map_zero] at this
    exact this
  have hR : Desingularization.NonarchimedeanAnalysis.IsRestricted (MvPolynomial.aeval y G) := Desingularization.SemistableReduction.UniversalPolydiscs.TateAlgebraEvaluation.isRestricted_aeval hyR G
  have := hG G J₂
  rw [hGJ] at this
  exact absurd (supNorm_lt_one_of_forall_norm_coeff_lt_one hR hlt) (not_lt.2 this)

end Desingularization.SemistableReduction.AffinoidFrames.ResidueSubfields
