import Desingularization.FunctorialResolution.JetTubes.NormalTargetMaps.MembershipUnderMaps
import Desingularization.FunctorialResolution.JetTubes.JetSetup.LocallyInFiber
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubePointsLocallyInFiber
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PointsOfCoordinates
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PatchAtlas.StandardPatches
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

variable {B : Type u} [CommRing B] [Algebra k B] {F : Type u} [Field F] [Algebra k F]
  (ι : B →ₐ[k] F) (Ψ : S.AmbientFunctionField →ₐ[k] F)
  (σ : powerSubalgebra k Q.baseIdeal q →+* B) (hσ : ∀ c : k, σ (algebraMap k (powerSubalgebra k Q.baseIdeal q) c) = algebraMap k B c)
  (G : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) B) (l : B) (hu : IsUnit (l * G.det * σ S.f))
  (t : B) (av : Fin S.L → B) (X : Fin S.jetData.rank → B)

lemma generic_frame_lift_eq (P' : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q) →+* F)
    (hP' : IsUnit (P' ((MvPolynomial.X none : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) *
      (Matrix.of fun a b : Fin S.jetData.rank =>
        (MvPolynomial.X (some (a, b)) : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))).det *
      MvPolynomial.C S.f)))
    (h1 : ∀ c, ι (σ c) = P' (MvPolynomial.C c)) (h2 : ι l = P' (MvPolynomial.X none))
    (h3 : ∀ a b, ι (G a b) = P' (MvPolynomial.X (some (a, b)))) (z : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) :
    ι (S.frameRingLift σ G l hu z) = IsLocalization.Away.lift _ hP' z := by
  have key : (ι : B →+* F).comp (S.frameRingLift σ G l hu) = IsLocalization.Away.lift _ hP' := by
    apply IsLocalization.ringHom_ext (Submonoid.powers ((MvPolynomial.X none : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q)) *
      (Matrix.of fun a b : Fin S.jetData.rank =>
        (MvPolynomial.X (some (a, b)) : MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))).det *
      MvPolynomial.C S.f))
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, frameRingLift, IsLocalization.Away.lift_eq, RingHom.coe_coe]
      simpa only [framePolyEval, MvPolynomial.eval₂Hom_C] using h1 c
    · rintro (_ | ⟨a, b⟩)
      · simp only [RingHom.comp_apply, frameRingLift, IsLocalization.Away.lift_eq, RingHom.coe_coe]
        simpa only [framePolyEval, MvPolynomial.eval₂Hom_X'] using h2
      · simp only [RingHom.comp_apply, frameRingLift, IsLocalization.Away.lift_eq, RingHom.coe_coe]
        simpa only [framePolyEval, MvPolynomial.eval₂Hom_X'] using h3 a b
  exact RingHom.congr_fun key z

abbrev genericPoint : S.ParameterRing →ₐ[k] B := S.pointOfCoordinates σ hσ G l hu t av (Matrix.vecMul X G)

def MatchesGenericCoordinates : Prop :=
  (∀ l', Ψ (S.ambientCoordinate (Sum.inl l')) = ι (S.frameRingLift σ G l hu (S.coefficientMap (MvPolynomial.X l')) + t ^ S.M * av l')) ∧
  Ψ (S.ambientCoordinate (Sum.inr (Sum.inl ()))) = ι t ∧
  ∀ b, Ψ (S.ambientCoordinate (Sum.inr (Sum.inr b))) = ι (Matrix.vecMul X G b)

variable {S ι Ψ σ hσ G l hu t av X}

lemma coordinate_eq_genericPoint (hc : S.MatchesGenericCoordinates ι Ψ σ G l hu t av X) (p : S.ParameterPolynomialRing) :
    Ψ (S.polynomialEmbed p) = ι (S.genericPoint σ hσ G l hu t av X (S.parameterSubstitution p)) := by
  obtain ⟨h1, h2, -⟩ := hc
  have key : Ψ.comp S.polynomialEmbed = ι.comp ((S.genericPoint σ hσ G l hu t av X).comp S.parameterSubstitution) := by
    apply MvPolynomial.algHom_ext
    rintro (l' | u)
    · simpa only [AlgHom.comp_apply, polynomialEmbed, parameterSubstitution, MvPolynomial.rename_X, IsScalarTower.toAlgHom_apply,
        Sum.elim_inl, MvPolynomial.aeval_X, map_add, map_mul, map_pow, genericPoint, ofFraction, ambientCoordinate,
        pointOfCoordinates_C, pointOfCoordinates_parameter, pointOfCoordinates_offset] using h1 l'
    · simpa only [AlgHom.comp_apply, polynomialEmbed, parameterSubstitution, MvPolynomial.rename_X, IsScalarTower.toAlgHom_apply,
        Sum.elim_inr, MvPolynomial.aeval_X, genericPoint, ambientCoordinate, pointOfCoordinates_parameter] using h2
  exact AlgHom.congr_fun key p

lemma genericPoint_isUnit (hι : Function.Injective ι) (hc : S.MatchesGenericCoordinates ι Ψ σ G l hu t av X) {h : MvPolynomial (Fin S.L) k}
    (hh : S.baseEmbedding h ≠ 0) (hinv : (Ψ (S.baseEmbedding h))⁻¹ ∈ ι.range) :
    IsUnit (S.genericPoint σ hσ G l hu t av X (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) := by
  have hb : S.polynomialEmbed (MvPolynomial.rename Sum.inl h) = S.baseEmbedding h := by
    simp only [polynomialEmbed, baseEmbedding, AlgHom.comp_apply, MvPolynomial.rename_rename, Sum.elim_comp_inl]
  have key := coordinate_eq_genericPoint (hσ := hσ) hc (MvPolynomial.rename Sum.inl h)
  rw [hb] at key
  obtain ⟨y, hy⟩ := (AlgHom.mem_range ι).mp hinv
  have hne : Ψ (S.baseEmbedding h) ≠ 0 := (map_ne_zero Ψ).mpr hh
  refine isUnit_iff_exists_inv.mpr ⟨y, hι ?_⟩
  rw [map_mul, map_one, ← key, hy, mul_inv_cancel₀ hne]

theorem genericPoint_compat_chart (hc : S.MatchesGenericCoordinates ι Ψ σ G l hu t av X) {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0)
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hφ : S.IsCoordinateCompatible h φ)
    (hχ : IsUnit (S.genericPoint σ hσ G l hu t av X (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))) (z : S.DilatationPolynomialRing h) :
    Ψ (toField hh z) = ι (IsLocalization.Away.lift _ hχ (φ z)) := by
  have e1 : ∀ p : S.ParameterPolynomialRing, subringToField hh (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
      (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p)) = S.polynomialEmbed p := by
    intro p
    unfold subringToField
    rw [RingHom.comp_apply]
    show parameterAwayToField hh (algebraMap (S.LocalizedParameterRing h)
      (Localization.Away ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable))
      (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p)) = _
    unfold parameterAwayToField
    rw [IsLocalization.Away.lift_eq]
    unfold awayToField
    rw [IsLocalization.Away.lift_eq]
    rfl
  have hbase : ∀ p : S.ParameterPolynomialRing,
      Ψ (subringToField hh (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
        (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      ι (IsLocalization.Away.lift _ hχ (φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
        (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))))) := by
    intro p
    rw [e1, hφ.1 p, IsLocalization.Away.lift_eq]
    exact coordinate_eq_genericPoint (hσ := hσ) hc p
  have hloc : ∀ a : S.LocalizedParameterRing h,
      Ψ (subringToField hh (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) a)) =
      ι (IsLocalization.Away.lift _ hχ (φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) a)))) := by
    have hcomp : (Ψ : S.AmbientFunctionField →+* F).comp ((subringToField hh).comp (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h))) =
        (ι : B →+* F).comp ((IsLocalization.Away.lift _ hχ).comp (φ.comp ((MvPolynomial.C : S.chartDilatation h →+* S.DilatationPolynomialRing h).comp
          (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h))))) := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (MvPolynomial.rename Sum.inl h : S.ParameterPolynomialRing))
      exact RingHom.ext fun p => hbase p
    intro a
    exact RingHom.congr_fun hcomp a
  have hpv : S.polynomialEmbed S.parameterVariable ≠ 0 := by
    simp only [polynomialEmbed, parameterVariable, AlgHom.comp_apply, MvPolynomial.rename_X, IsScalarTower.toAlgHom_apply, Sum.elim_inr]
    exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero (MvPolynomial.X_ne_zero _))
  have hC : ∀ c : S.chartDilatation h, Ψ (subringToField hh c) = ι (IsLocalization.Away.lift _ hχ (φ (MvPolynomial.C c))) := by
    intro c
    obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.mk'_surjective
      (Submonoid.powers ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable)) (c : Localization.Away
        ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable))
    obtain ⟨n, hn⟩ := s.2
    have hprod : c * (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
        ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable)) ^ n =
        algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) a := by
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap]
      rw [← map_pow, show _ ^ n = (s : S.LocalizedParameterRing h) from hn, ← hs, IsLocalization.mk'_spec]
    have ht : Ψ (subringToField hh (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
        ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable))) ≠ 0 := by
      rw [e1]
      exact (map_ne_zero Ψ).mpr hpv
    have key1 := congrArg (fun x => Ψ (subringToField hh x)) hprod
    have key2 := congrArg (fun x => ι (IsLocalization.Away.lift _ hχ (φ (MvPolynomial.C x)))) hprod
    simp only [map_mul, map_pow] at key1 key2
    have hT := hloc ((algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h)) S.parameterVariable)
    have hA := hloc a
    refine mul_right_cancel₀ (pow_ne_zero n ht) ?_
    refine key1.trans (hA.trans (key2.symm.trans ?_))
    rw [hT]
  have hmain : (Ψ : S.AmbientFunctionField →+* F).comp (toField hh) = (ι : B →+* F).comp ((IsLocalization.Away.lift _ hχ).comp φ) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, toField, MvPolynomial.eval₂Hom_C, RingHom.coe_coe]
      exact hC c
    · intro j
      simp only [RingHom.comp_apply, toField, MvPolynomial.eval₂Hom_X', RingHom.coe_coe]
      have hj : φ (MvPolynomial.X j) = algebraMap S.ParameterRing (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
          (MvPolynomial.X (some (Sum.inr j))) := hφ.2 j
      show Ψ (S.ambientCoordinate (Sum.inr (Sum.inr j))) = ι ((IsLocalization.Away.lift _ hχ) (φ (MvPolynomial.X j)))
      refine (hc.2.2 j).trans ((congrArg ι (S.pointOfCoordinates_coordinate σ hσ G l hu t av (Matrix.vecMul X G) j).symm).trans ?_)
      have hl : IsLocalization.Away.lift (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)) hχ
          (algebraMap S.ParameterRing (Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))
            (MvPolynomial.X (some (Sum.inr j)))) = S.genericPoint σ hσ G l hu t av X (MvPolynomial.X (some (Sum.inr j))) :=
        IsLocalization.Away.lift_eq _ hχ _
      refine (congrArg ι hl).symm.trans ?_
      exact (congrArg (fun w => ι (IsLocalization.Away.lift _ hχ w)) hj).symm
  exact RingHom.congr_fun hmain z

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
