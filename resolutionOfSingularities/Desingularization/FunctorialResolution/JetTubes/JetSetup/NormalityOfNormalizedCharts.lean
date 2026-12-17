import Desingularization.FunctorialResolution.JetTubes.JetSetup.NormalizedCharts
import Desingularization.FunctorialResolution.JetTubes.SmoothCoverDescent.NormalDilatations
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

theorem chartRing_isNormalDomain (h : MvPolynomial (Fin S.L) k) (hh : h ≠ 0) :
    IsDomain (S.LocalizedParameterRing h) ∧ IsIntegrallyClosed (S.LocalizedParameterRing h) := by
  have h0 : (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing) ≠ 0 := fun e =>
    hh (MvPolynomial.rename_injective _ Sum.inl_injective (e.trans (map_zero _).symm))
  have hle : Submonoid.powers (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing) ≤ nonZeroDivisors S.ParameterPolynomialRing :=
    powers_le_nonZeroDivisors_of_noZeroDivisors h0
  have : IsIntegrallyClosed S.ParameterPolynomialRing := inferInstance
  exact ⟨IsLocalization.isDomain_localization hle,
    isIntegrallyClosed_of_isLocalization (S.LocalizedParameterRing h) _ hle⟩

theorem parameter_ne_zero_in_chart (h : MvPolynomial (Fin S.L) k) (hh : h ≠ 0) :
    algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable ≠ 0 := by
  have h0 : (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing) ≠ 0 := fun e =>
    hh (MvPolynomial.rename_injective _ Sum.inl_injective (e.trans (map_zero _).symm))
  have hle : Submonoid.powers (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing) ≤ nonZeroDivisors S.ParameterPolynomialRing :=
    powers_le_nonZeroDivisors_of_noZeroDivisors h0
  intro e
  exact MvPolynomial.X_ne_zero _ (IsLocalization.injective (S.LocalizedParameterRing h) hle (e.trans (map_zero _).symm))

theorem blowupChart_isNormalDomain (h : MvPolynomial (Fin S.L) k) (hh : h ≠ 0) (b : S.DilatationPolynomialRing h) (hb : b ≠ 0) :
    IsDomain (S.ParameterAwayLocalization h b) ∧ IsIntegrallyClosed (S.ParameterAwayLocalization h b) := by
  obtain ⟨h1, h2⟩ := S.chartRing_isNormalDomain h hh
  exact SmoothCoverDescent.dilatation_localization_isNormalDomain (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable) (S.dilatationCenter h) S.M (S.parameter_ne_zero_in_chart h hh) S.jetData.rank b hb

theorem blowupChart_subsingleton (h : MvPolynomial (Fin S.L) k) (b : S.DilatationPolynomialRing h) (hhb : h = 0 ∨ b = 0) :
    Subsingleton (S.ParameterAwayLocalization h b) := by
  rcases hhb with rfl | rfl
  · have hP : Subsingleton (S.LocalizedParameterRing 0) := by
      refine subsingleton_of_zero_eq_one ?_
      have hu := IsLocalization.Away.algebraMap_isUnit (S := S.LocalizedParameterRing 0)
        (MvPolynomial.rename Sum.inl (0 : MvPolynomial (Fin S.L) k) : S.ParameterPolynomialRing)
      have e0 : algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing 0) (MvPolynomial.rename Sum.inl (0 : MvPolynomial (Fin S.L) k)) =
          algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing 0) 0 := congrArg _ (map_zero _)
      rw [e0] at hu
      exact isUnit_zero_iff.1 (Eq.mp (congrArg IsUnit (map_zero _)) hu)
    have hX : Subsingleton (S.DilatationPolynomialRing 0) := by
      refine subsingleton_of_zero_eq_one ?_
      have e : (1 : S.LocalizedParameterRing 0) = 0 := Subsingleton.elim _ _
      have := congrArg (fun z => (MvPolynomial.C (algebraMap (S.LocalizedParameterRing 0) (S.chartDilatation 0) z) : S.DilatationPolynomialRing 0)) e
      simpa using this.symm
    refine subsingleton_of_zero_eq_one ?_
    have e : (1 : S.DilatationPolynomialRing 0) = 0 := Subsingleton.elim _ _
    simpa using (congrArg (algebraMap (S.DilatationPolynomialRing 0) (S.ParameterAwayLocalization 0 b)) e).symm
  · refine subsingleton_of_zero_eq_one ?_
    have hu := IsLocalization.Away.algebraMap_isUnit (S := S.ParameterAwayLocalization h 0) ((0 : S.DilatationPolynomialRing h) * S.chartParameter h)
    have e0 : algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h 0) ((0 : S.DilatationPolynomialRing h) * S.chartParameter h) =
        algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h 0) 0 :=
      congrArg _ (zero_mul _)
    rw [e0] at hu
    exact isUnit_zero_iff.1 (Eq.mp (congrArg IsUnit (map_zero _)) hu)

def normalizationEquiv (h : MvPolynomial (Fin S.L) k) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) :
    integralClosure (S.adjoinedChart h 𝔞 b) (S.ParameterAwayLocalization h b) ≃+* S.normalizedChart h 𝔞 b where
  toFun x := ⟨x.1, x.2⟩
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem normalization_isNormalDomain (h : MvPolynomial (Fin S.L) k) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) (hh : h ≠ 0)
    (hb : b ≠ 0) : IsDomain (S.normalizedChart h 𝔞 b) ∧ IsIntegrallyClosed (S.normalizedChart h 𝔞 b) := by
  have hl := S.blowupChart_isNormalDomain h hh b hb
  have hd := hl.1
  have hi := hl.2
  have hc := SmoothCoverDescent.integralClosure_isNormalDomain (C := S.adjoinedChart h 𝔞 b) (L := S.ParameterAwayLocalization h b)
  have h1 := hc.1
  have h2 := hc.2
  exact ⟨(S.normalizationEquiv h 𝔞 b).symm.toMulEquiv.isDomain,
    IsIntegrallyClosed.of_equiv (R := integralClosure (S.adjoinedChart h 𝔞 b) (S.ParameterAwayLocalization h b)) (S.normalizationEquiv h 𝔞 b)⟩

theorem normalization_localization_normal (h : MvPolynomial (Fin S.L) k) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h)
    (p : Ideal (S.normalizedChart h 𝔞 b)) [hp : p.IsPrime] :
    IsDomain (Localization.AtPrime p) ∧ IsIntegrallyClosed (Localization.AtPrime p) := by
  by_cases hhb : h = 0 ∨ b = 0
  · have := S.blowupChart_subsingleton h b hhb
    have : Subsingleton (S.normalizedChart h 𝔞 b) := ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
    exact absurd (Ideal.eq_top_of_isUnit_mem p p.zero_mem
      (by simp [Subsingleton.elim (0 : S.normalizedChart h 𝔞 b) 1])) hp.ne_top
  · have hh : h ≠ 0 := fun e => hhb (Or.inl e)
    have hb : b ≠ 0 := fun e => hhb (Or.inr e)
    have hn := S.normalization_isNormalDomain h 𝔞 b hh hb
    have hd := hn.1
    have hi := hn.2
    exact SmoothCoverDescent.localization_isNormalDomain p

theorem chartRing_finiteType (h : MvPolynomial (Fin S.L) k) : Algebra.FiniteType k (S.LocalizedParameterRing h) := by
  have : Algebra.FinitePresentation S.ParameterPolynomialRing (S.LocalizedParameterRing h) :=
    IsLocalization.Away.finitePresentation (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing)
  exact Algebra.FiniteType.trans (S := S.ParameterPolynomialRing) inferInstance inferInstance

theorem dilatedChart_finiteType (h : MvPolynomial (Fin S.L) k) : Algebra.FiniteType k (S.chartDilatation h) := by
  have hP := S.chartRing_finiteType h
  have : IsNoetherianRing (S.LocalizedParameterRing h) := Algebra.FiniteType.isNoetherianRing k (S.LocalizedParameterRing h)
  obtain ⟨F, hF⟩ := (IsNoetherian.noetherian (S.dilatationCenter h) : (S.dilatationCenter h).FG)
  have hfg : (S.chartDilatation h).FG := by
    classical
    refine ⟨F.image fun a => algebraMap (S.LocalizedParameterRing h) _ a *
      IsLocalization.Away.invSelf (S := Localization.Away (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable))
        (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable) ^ S.M, le_antisymm ?_ ?_⟩
    · refine Algebra.adjoin_le ?_
      rintro _ hx
      rw [Finset.coe_image] at hx
      obtain ⟨a, ha, rfl⟩ := hx
      exact Algebra.subset_adjoin ⟨a, hF ▸ Submodule.subset_span ha, rfl⟩
    · have e := SmoothCoverDescent.adjoin_mul_span_le (F : Set (S.LocalizedParameterRing h))
        (IsLocalization.Away.invSelf (S := Localization.Away (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable))
          (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable) ^ S.M)
      rw [Finset.coe_image]
      refine le_trans ?_ e
      show dilatation _ _ _ ≤ _
      unfold dilatation
      rw [← hF]
  have hPB : Algebra.FiniteType (S.LocalizedParameterRing h) (S.chartDilatation h) := (Subalgebra.fg_iff_finiteType _).1 hfg
  exact Algebra.FiniteType.trans (S := S.LocalizedParameterRing h) hP hPB

theorem baseChart_finiteType (h : MvPolynomial (Fin S.L) k) : Algebra.FiniteType k (S.DilatationPolynomialRing h) := by
  have := S.dilatedChart_finiteType h
  infer_instance

theorem descendedChart_finiteType (h : MvPolynomial (Fin S.L) k) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) :
    Algebra.FiniteType k (S.adjoinedChart h 𝔞 b) := by
  have hX := S.baseChart_finiteType h
  have : IsNoetherianRing (S.DilatationPolynomialRing h) := Algebra.FiniteType.isNoetherianRing k (S.DilatationPolynomialRing h)
  have hset : {x | ∃ a ∈ 𝔞, x = algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (a * b ^ S.innerBound) *
        IsLocalization.Away.invSelf (b * S.chartParameter h) ^ S.innerBound} =
      {x | ∃ a ∈ 𝔞, x = algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) a *
        (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (b ^ S.innerBound) *
        IsLocalization.Away.invSelf (b * S.chartParameter h) ^ S.innerBound)} := by
    ext x
    simp only [map_mul, mul_assoc]
  have hfg : (S.adjoinedChart h 𝔞 b).FG := by
    have := SmoothCoverDescent.adjoin_fg_of_ideal
      (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (S.chartParameter h) * IsLocalization.Away.invSelf (b * S.chartParameter h))
      (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (b ^ S.innerBound) *
        IsLocalization.Away.invSelf (b * S.chartParameter h) ^ S.innerBound) 𝔞
    unfold adjoinedChart
    rw [hset]
    exact this
  have hXD : Algebra.FiniteType (S.DilatationPolynomialRing h) (S.adjoinedChart h 𝔞 b) := (Subalgebra.fg_iff_finiteType _).1 hfg
  exact Algebra.FiniteType.trans (S := S.DilatationPolynomialRing h) hX hXD

theorem isUnit_parameter_blowupChart (h : MvPolynomial (Fin S.L) k) (b : S.DilatationPolynomialRing h) :
    IsUnit (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (S.chartParameter h)) := by
  have := IsLocalization.Away.algebraMap_isUnit (S := S.ParameterAwayLocalization h b) (b * S.chartParameter h)
  rw [map_mul] at this
  exact isUnit_of_mul_isUnit_right this

theorem blowupChart_isLocalization (h : MvPolynomial (Fin S.L) k) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) :
    IsLocalization.Away (algebraMap (S.DilatationPolynomialRing h) (S.adjoinedChart h 𝔞 b) (S.chartParameter h)) (S.ParameterAwayLocalization h b) :=
  SmoothCoverDescent.isLocalization_of_subalgebra b (S.chartParameter h) (S.adjoinedChart h 𝔞 b) (Algebra.subset_adjoin (Or.inl rfl))

def normalizationAlgEquiv (h : MvPolynomial (Fin S.L) k) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) :
    integralClosure (S.adjoinedChart h 𝔞 b) (S.ParameterAwayLocalization h b) ≃ₐ[k] S.normalizedChart h 𝔞 b :=
  { S.normalizationEquiv h 𝔞 b with commutes' := fun _ => rfl }

theorem normalization_finiteType (h : MvPolynomial (Fin S.L) k) (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) :
    Algebra.FiniteType k (S.normalizedChart h 𝔞 b) := by
  by_cases hhb : h = 0 ∨ b = 0
  · have := S.blowupChart_subsingleton h b hhb
    have : Subsingleton (S.normalizedChart h 𝔞 b) := ⟨fun x y => Subtype.ext (Subsingleton.elim _ _)⟩
    exact Algebra.FiniteType.of_surjective (Algebra.ofId k (S.normalizedChart h 𝔞 b))
      fun x => ⟨0, Subsingleton.elim _ _⟩
  · letI := S.perfectField
    have hh : h ≠ 0 := fun e => hhb (Or.inl e)
    have hb : b ≠ 0 := fun e => hhb (Or.inr e)
    have hn := S.blowupChart_isNormalDomain h hh b hb
    have hd := hn.1
    have hft := S.descendedChart_finiteType h 𝔞 b
    have hloc := S.blowupChart_isLocalization h 𝔞 b
    have hT0 : algebraMap (S.DilatationPolynomialRing h) (S.adjoinedChart h 𝔞 b) (S.chartParameter h) ≠ 0 := by
      intro e
      have hu := S.isUnit_parameter_blowupChart h b
      have e' : algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (S.chartParameter h) = 0 := congrArg Subtype.val e
      rw [e'] at hu
      exact not_isUnit_zero hu
    have hle : Submonoid.powers (algebraMap (S.DilatationPolynomialRing h) (S.adjoinedChart h 𝔞 b) (S.chartParameter h)) ≤
        nonZeroDivisors (S.adjoinedChart h 𝔞 b) :=
      powers_le_nonZeroDivisors_of_noZeroDivisors hT0
    have hD : IsDomain (S.adjoinedChart h 𝔞 b) := inferInstance
    let R := S.adjoinedChart h 𝔞 b
    let B := S.ParameterAwayLocalization h b
    let aKR : Algebra k R := (R.restrictScalars k).algebra
    let aRB : Algebra R B := R.toAlgebra
    let aKB : Algebra k B := inferInstance
    letI hTw : @IsScalarTower k R B aKR.toSMul aRB.toSMul aKB.toSMul :=
      @IsScalarTower.of_algebraMap_eq k R B inferInstance R.toCommSemiring inferInstance
        aKR aRB aKB (fun _ => rfl)
    have h2 : Algebra.FiniteType k (integralClosure (S.adjoinedChart h 𝔞 b) (S.ParameterAwayLocalization h b)) :=
      @SmoothCoverDescent.integralClosure_finiteType k _ _ (S.adjoinedChart h 𝔞 b) (S.ParameterAwayLocalization h b) _ hD _ hft _ _ _ hTw _ hle hloc
    exact h2.equiv (S.normalizationAlgEquiv h 𝔞 b)

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
