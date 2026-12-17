import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeCharts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PointConditions
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes TensorProduct

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

section

omit [IsDomain (powerSubalgebra k Q.baseIdeal q)] in
private lemma away_lift_eq_of_algHom {R' L P : Type u} [CommSemiring R'] [Algebra k R'] [CommSemiring L] [Algebra R' L] [CommSemiring P]
    [Algebra k P] (s : R') [IsLocalization.Away s L] (ξ : R' →ₐ[k] P) (hu : IsUnit (ξ s)) (f : L →+* P)
    (hg : ∀ x, ξ x = f (algebraMap R' L x)) : IsLocalization.Away.lift s hu = f := by
  apply IsLocalization.ringHom_ext (Submonoid.powers s)
  refine RingHom.ext fun x => ?_
  rw [RingHom.comp_apply, RingHom.comp_apply, IsLocalization.Away.lift_eq]
  exact hg x

omit [IsDomain (powerSubalgebra k Q.baseIdeal q)] in
private lemma ideal_generators_lift {R Aa κ : Type u} [CommRing R] [CommRing Aa] [Algebra R Aa] [CommRing κ] (ψ : R →+* κ) (ρ' : Aa →+* κ)
    (hc : ∀ z, ψ z = ρ' (algebraMap R Aa z)) (𝔞 𝔟 : Ideal R) (T : Aa) (M : ℕ) (hM : M ≠ 0) (hT0 : ρ' T = 0)
    (hfac : ∀ a ∈ 𝔞, ∃ e : Aa, algebraMap R Aa a = T ^ M * e)
    (b : R) (hb : b ∈ 𝔟) (hbu : IsUnit (algebraMap R Aa b)) :
    𝔞 ≤ RingHom.ker ψ ∧ Ideal.map ψ 𝔟 = ⊤ := by
  refine ⟨fun a ha => ?_, ?_⟩
  · obtain ⟨e, he⟩ := hfac a ha
    rw [RingHom.mem_ker, hc a, he, map_mul, map_pow, hT0, zero_pow hM, zero_mul]
  · have hψb : IsUnit (ψ b) := by
      rw [hc b]
      exact hbu.map ρ'
    exact Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem ψ hb) hψb

private theorem exists_tube_of_formalFiber {κ : Type u} [Field κ] [Algebra k κ] (ξ : S.ParameterRing →ₐ[k] κ)
    (hIn : S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ)) :
    ∃ α : S.TubeIndex, ξ (S.frameCoordHom (MvPolynomial.X (some α.1.1) * MvPolynomial.X (some α.1.2.1))) ≠ 0 := by
  unfold JetSetup.InFormalFiber at hIn
  obtain ⟨lam, hl, -⟩ := hIn
  obtain ⟨i, j, ⟨n, hi⟩, ⟨n', hj⟩, hunit⟩ := lam.coords_spec
  refine ⟨⟨(i, j, n, n'), hi, hj⟩, ?_⟩
  show ξ (S.frameCoordHom (MvPolynomial.X (some i) * MvPolynomial.X (some j))) ≠ 0
  rw [S.frameCoordHom_X_mul_X, map_mul, ← S.frameCoordinates_eq_eval, ← S.frameCoordinates_eq_eval, ← hl]
  exact hunit.ne_zero

variable (h : MvPolynomial (Fin S.L) k) {R Aa : Type u} [CommRing R] [CommRing Aa] [Algebra R Aa]
  [iR : Algebra R (S.AwayShiftedCoord h)]

omit [IsDomain (powerSubalgebra k Q.baseIdeal q)] in
private lemma tmul_one_eq_one_tmul_algebraMap {R₀ B C : Type u} [CommRing R₀] [CommRing B] [CommRing C] [Algebra R₀ B] [Algebra R₀ C]
    (r : R₀) : (algebraMap R₀ B r) ⊗ₜ[R₀] (1 : C) = (1 : B) ⊗ₜ[R₀] algebraMap R₀ C r := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]

private lemma tensor_parameter_generator (t : R)
    (ht : algebraMap R (S.AwayShiftedCoord h) t = (algebraMap S.ParameterRing (S.AwayShiftedCoord h) (MvPolynomial.X none) : S.AwayShiftedCoord h)) :
    algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) (algebraMap R Aa t) = S.toTensorChart h (R := R) (Aa := Aa) (MvPolynomial.X none) := by
  show (algebraMap R Aa t) ⊗ₜ[R] (1 : S.AwayShiftedCoord h) = (1 : Aa) ⊗ₜ[R] algebraMap S.ParameterRing (S.AwayShiftedCoord h) (MvPolynomial.X none)
  rw [← ht]
  exact tmul_one_eq_one_tmul_algebraMap t

private lemma isUnit_point {κ : Type u} [Field κ] [Algebra k κ] (ρ : SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h) →+* κ) (ξ : S.ParameterRing →ₐ[k] κ)
    (hξ : ∀ x, ξ x = ρ (S.toTensorChart h (R := R) (Aa := Aa) x)) :
    IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) := by
  have hx : IsUnit (S.toTensorChart h (R := R) (Aa := Aa) (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))) :=
    (IsLocalization.Away.algebraMap_isUnit (S := S.AwayShiftedCoord h) (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))).map
      (SmoothCoverDescent.tensorIncludeRight R Aa (S.AwayShiftedCoord h)).toRingHom
  rw [hξ]
  exact hx.map ρ

private lemma parameter_value_point {κ : Type u} [Field κ] [Algebra k κ] (ρ : SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h) →+* κ) (ξ : S.ParameterRing →ₐ[k] κ)
    (hξ : ∀ x, ξ x = ρ (S.toTensorChart h (R := R) (Aa := Aa) x)) (T : Aa)
    (HT : algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) T = S.toTensorChart h (R := R) (Aa := Aa) (MvPolynomial.X none))
    (hT0 : ρ (algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) T) = 0) : S.tValue ξ = 0 := by
  show ξ (MvPolynomial.X none) = 0
  rw [hξ, ← HT, hT0]

private lemma lift_point {κ : Type u} [Field κ] [Algebra k κ] (ρ : SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h) →+* κ) (ξ : S.ParameterRing →ₐ[k] κ)
    (hξ : ∀ x, ξ x = ρ (S.toTensorChart h (R := R) (Aa := Aa) x)) (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))) :
    ∀ z : R, (IsLocalization.Away.lift _ hu).comp (algebraMap R (S.AwayShiftedCoord h)) z =
      ρ (algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) (algebraMap R Aa z)) := by
  intro z
  have key : IsLocalization.Away.lift _ hu = ρ.comp (SmoothCoverDescent.tensorIncludeRight R Aa (S.AwayShiftedCoord h)).toRingHom :=
    away_lift_eq_of_algHom _ ξ hu _ (fun x => hξ x)
  refine (DFunLike.congr_fun key (algebraMap R (S.AwayShiftedCoord h) z)).trans ?_
  show ρ ((1 : Aa) ⊗ₜ[R] algebraMap R (S.AwayShiftedCoord h) z) = ρ (algebraMap R Aa z ⊗ₜ[R] (1 : S.AwayShiftedCoord h))
  rw [tmul_one_eq_one_tmul_algebraMap z]

end

section

variable (h : MvPolynomial (Fin S.L) k) {R Aa : Type u} [CommRing R] [CommRing Aa] [Algebra R Aa]
  [iR : Algebra R (S.AwayShiftedCoord h)]

private theorem cover_point {κ : Type u} [Field κ] [Algebra k κ] (ρ : SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h) →+* κ) (ξ : S.ParameterRing →ₐ[k] κ)
    (hξ : ∀ x, ξ x = ρ (S.toTensorChart h (R := R) (Aa := Aa) x)) (𝔞 𝔟 : Ideal R)
    (h3 : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ)
        (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))), S.tValue ξ ^ S.innerBound = 0 →
        (S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ) ↔
          (𝔞 ≤ RingHom.ker ((IsLocalization.Away.lift _ hu).comp (algebraMap R (S.AwayShiftedCoord h))) ∧
            Ideal.map ((IsLocalization.Away.lift _ hu).comp (algebraMap R (S.AwayShiftedCoord h))) 𝔟 = ⊤)))
    (T : Aa) (HT : algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) T = S.toTensorChart h (R := R) (Aa := Aa) (MvPolynomial.X none))
    (hfac : ∀ a ∈ 𝔞, ∃ e : Aa, algebraMap R Aa a = T ^ S.innerBound * e)
    (b : R) (hb : b ∈ 𝔟) (hbu : IsUnit (algebraMap R Aa b))
    (hT0 : ρ (algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) T) = 0) :
    ∃ α : S.TubeIndex, ρ (S.tubeChartUnit h (R := R) (Aa := Aa) α) ≠ 0 := by
  have hu := S.isUnit_point h ρ ξ hξ
  have ht := S.parameter_value_point h ρ ξ hξ T HT hT0
  have hfib : S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ) := by
    refine (h3 κ ξ hu ?_).2 ?_
    · rw [ht, zero_pow S.levelExponent_ne_zero]
    · exact ideal_generators_lift _ (ρ.comp (algebraMap Aa _)) (S.lift_point h ρ ξ hξ hu) 𝔞 𝔟 T S.innerBound
        S.levelExponent_ne_zero hT0 hfac b hb hbu
  obtain ⟨α, hα⟩ := S.exists_tube_of_formalFiber ξ hfib
  refine ⟨α, ?_⟩
  show ρ (S.toTensorChart h (S.frameCoordHom (MvPolynomial.X (some α.1.1) * MvPolynomial.X (some α.1.2.1)))) ≠ 0
  rw [← hξ]
  exact hα

private theorem cover_generators (𝔞 𝔟 : Ideal R)
    (h3 : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ)
        (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))), S.tValue ξ ^ S.innerBound = 0 →
        (S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ) ↔
          (𝔞 ≤ RingHom.ker ((IsLocalization.Away.lift _ hu).comp (algebraMap R (S.AwayShiftedCoord h))) ∧
            Ideal.map ((IsLocalization.Away.lift _ hu).comp (algebraMap R (S.AwayShiftedCoord h))) 𝔟 = ⊤)))
    (T : Aa) (HT : algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) T = S.toTensorChart h (R := R) (Aa := Aa) (MvPolynomial.X none))
    (hfac : ∀ a ∈ 𝔞, ∃ e : Aa, algebraMap R Aa a = T ^ S.innerBound * e)
    (b : R) (hb : b ∈ 𝔟) (hbu : IsUnit (algebraMap R Aa b)) :
    ∀ qq : Ideal (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)), qq.IsPrime → algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) T ∈ qq →
      ∃ α : S.TubeIndex, S.tubeChartUnit h (R := R) (Aa := Aa) α ∉ qq := by
  intro qq hqq hT
  haveI := hqq
  letI : Algebra k qq.ResidueField :=
    (((algebraMap _ qq.ResidueField).comp (S.toTensorChart h (R := R) (Aa := Aa))).comp (algebraMap k S.ParameterRing)).toAlgebra
  let ξ : S.ParameterRing →ₐ[k] qq.ResidueField :=
    { (algebraMap _ qq.ResidueField).comp (S.toTensorChart h (R := R) (Aa := Aa)) with commutes' := fun _ => rfl }
  obtain ⟨α, hα⟩ := S.cover_point h (algebraMap _ qq.ResidueField) ξ (fun _ => rfl) 𝔞 𝔟 h3 T HT hfac b hb hbu
    (Ideal.algebraMap_residueField_eq_zero.mpr hT)
  exact ⟨α, fun hmem => hα (Ideal.algebraMap_residueField_eq_zero.mpr hmem)⟩

end

def TensorParameterCompatible : Prop :=
  ∀ (h : MvPolynomial (Fin S.L) k) (φ : S.DilatationPolynomialRing h →+* S.AwayShiftedCoord h)
      (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
        algebraMap S.ParameterRing _ (S.parameterSubstitution p))
      (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h),
    letI := φ.toAlgebra
    algebraMap (S.normalizedChart h 𝔞 b) (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)) (S.normalizedChartParameter h 𝔞 b) =
      S.toTensorChart h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b) (MvPolynomial.X none)

private theorem tensor_parameter_of_chart (h : MvPolynomial (Fin S.L) k) (φ : S.DilatationPolynomialRing h →+* S.AwayShiftedCoord h)
    (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p))
    (𝔞 : Ideal (S.DilatationPolynomialRing h)) (b : S.DilatationPolynomialRing h) :
    letI := φ.toAlgebra
    algebraMap (S.normalizedChart h 𝔞 b) (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)) (S.normalizedChartParameter h 𝔞 b) =
      S.toTensorChart h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b) (MvPolynomial.X none) := by
  letI := φ.toAlgebra
  refine S.tensor_parameter_generator h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b) (S.chartParameter h) ?_
  show φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h)
    (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) S.parameterVariable))) = _
  rw [h1]
  congr 1
  unfold JetSetup.parameterSubstitution JetSetup.parameterVariable
  rw [MvPolynomial.aeval_X]
  rfl

theorem tensor_parameter_compatible : S.TensorParameterCompatible := by
  intro h φ h1 𝔞 b
  exact S.tensor_parameter_of_chart h φ h1 𝔞 b

def TensorPointsCover : Prop :=
  ∀ (h : MvPolynomial (Fin S.L) k) (φ : S.DilatationPolynomialRing h →+* S.AwayShiftedCoord h)
      (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
        algebraMap S.ParameterRing _ (S.parameterSubstitution p))
      (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h))
      (h3 : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ)
          (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))), S.tValue ξ ^ S.innerBound = 0 →
          (S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ) ↔
            (𝔞 ≤ RingHom.ker ((IsLocalization.Away.lift _ hu).comp φ) ∧
              Ideal.map ((IsLocalization.Away.lift _ hu).comp φ) 𝔟 = ⊤)))
      (b : S.DilatationPolynomialRing h) (hb : b ∈ 𝔟),
    letI := φ.toAlgebra
    ∀ qq : Ideal (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)), qq.IsPrime →
      algebraMap (S.normalizedChart h 𝔞 b) (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)) (S.normalizedChartParameter h 𝔞 b) ∈ qq →
      ∃ α : S.TubeIndex, S.tubeChartUnit h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b) α ∉ qq

private theorem tensor_points_cover_of_chart (h : MvPolynomial (Fin S.L) k) (φ : S.DilatationPolynomialRing h →+* S.AwayShiftedCoord h)
    (h1 : ∀ p : S.ParameterPolynomialRing, φ (MvPolynomial.C (algebraMap (S.LocalizedParameterRing h) (S.chartDilatation h) (algebraMap S.ParameterPolynomialRing (S.LocalizedParameterRing h) p))) =
      algebraMap S.ParameterRing _ (S.parameterSubstitution p))
    (𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h))
    (h3 : ∀ (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ)
        (hu : IsUnit (ξ (S.parameterSubstitution (MvPolynomial.rename Sum.inl h)))), S.tValue ξ ^ S.innerBound = 0 →
        (S.InFormalFiber (S.uValues ξ) (S.baseMap ξ).toRingHom (S.tValue ξ) ↔
          (𝔞 ≤ RingHom.ker ((IsLocalization.Away.lift _ hu).comp φ) ∧
            Ideal.map ((IsLocalization.Away.lift _ hu).comp φ) 𝔟 = ⊤)))
    (b : S.DilatationPolynomialRing h) (hb : b ∈ 𝔟) :
    letI := φ.toAlgebra
    ∀ qq : Ideal (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)), qq.IsPrime →
      algebraMap (S.normalizedChart h 𝔞 b) (SmoothCoverDescent.TensorFiber (S.DilatationPolynomialRing h) (S.normalizedChart h 𝔞 b) (S.AwayShiftedCoord h)) (S.normalizedChartParameter h 𝔞 b) ∈ qq →
      ∃ α : S.TubeIndex, S.tubeChartUnit h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b) α ∉ qq := by
  letI := φ.toAlgebra
  exact S.cover_generators h (R := S.DilatationPolynomialRing h) (Aa := S.normalizedChart h 𝔞 b) 𝔞 𝔟 h3
    (S.normalizedChartParameter h 𝔞 b) (S.tensor_parameter_of_chart h φ h1 𝔞 b)
    (fun a ha => S.idealFactorsThroughParameter h 𝔞 b ha) b hb (S.denominatorIsUnit h 𝔞 b)

theorem tensor_points_cover : S.TensorPointsCover := by
  intro h φ h1 𝔞 𝔟 h3 b hb
  exact S.tensor_points_cover_of_chart h φ h1 𝔞 𝔟 h3 b hb

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
