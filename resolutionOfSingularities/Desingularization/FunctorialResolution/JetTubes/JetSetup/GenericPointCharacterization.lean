import Desingularization.FunctorialResolution.JetTubes.JetSetup.GenericPoints
import Desingularization.Statements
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

theorem NormalTargetMaps.normal_range_of_away_lift {k B₀ F : Type u} [Field k] [CommRing B₀] [IsDomain B₀] [IsIntegrallyClosed B₀]
    [Algebra k B₀] [Field F] [Algebra B₀ F] [IsFractionRing B₀ F] [Algebra k F] {s : B₀} (hs : s ≠ 0)
    (ι : Localization.Away s →ₐ[k] F) (hι : ∀ b, ι (algebraMap B₀ _ b) = algebraMap B₀ F b)
    (hinj : Function.Injective ι) : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal ι.range := by
  intro x hx
  let _ : Algebra (Localization.Away s) F := ι.toRingHom.toAlgebra
  have : IsScalarTower B₀ (Localization.Away s) F :=
    IsScalarTower.of_algebraMap_eq (fun b => (hι b).symm)
  have hx' : IsIntegral (Localization.Away s) x := by
    obtain ⟨p, hp, hpx⟩ := hx
    let e : ι.range ≃ₐ[k] Localization.Away s := (AlgEquiv.ofInjective ι hinj).symm
    refine ⟨p.map (e : ι.range →+* Localization.Away s), hp.map _, ?_⟩
    rw [Polynomial.eval₂_map]
    have hcomp : (algebraMap (Localization.Away s) F).comp (e : ι.range →+* Localization.Away s) =
        algebraMap ι.range F := by
      ext y
      exact congrArg Subtype.val ((AlgEquiv.ofInjective ι hinj).apply_symm_apply y)
    rw [hcomp]
    exact hpx
  obtain ⟨⟨m, hm⟩, hmx⟩ := IsIntegral.exists_multiple_integral_of_isLocalization (Submonoid.powers s) x hx'
  obtain ⟨n, hn⟩ := hm
  obtain ⟨y, hy⟩ := (IsIntegrallyClosed.isIntegral_iff (K := F)).1 hmx
  have hy' : algebraMap B₀ F y = algebraMap B₀ F s ^ n * x := by
    rw [hy, Submonoid.smul_def, Algebra.smul_def]
    simp [← hn]
  have hs' : algebraMap B₀ F s ≠ 0 := by
    intro h0
    exact hs (IsFractionRing.injective B₀ F (h0.trans (map_zero _).symm))
  have hinv : ι (IsLocalization.Away.invSelf s) = (algebraMap B₀ F s)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← hι s, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
  refine (AlgHom.mem_range _).2 ⟨algebraMap B₀ _ y * (IsLocalization.Away.invSelf s) ^ n, ?_⟩
  rw [map_mul, map_pow, hinv, hι, hy', inv_pow, mul_right_comm,
    mul_inv_cancel₀ (pow_ne_zero n hs'), one_mul]

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

attribute [local instance] chartAlgebra tubeRingAlgebra

variable {B : Type u} [CommRing B] [Algebra k B] {F : Type u} [Field F] [Algebra k F]
  {ι : B →ₐ[k] F} {Ψ : S.AmbientFunctionField →ₐ[k] F}
  {σ : powerSubalgebra k Q.baseIdeal q →+* B}
  {G : Matrix (Fin S.jetData.rank) (Fin S.jetData.rank) B} {l : B} {hu : IsUnit (l * G.det * σ S.f)}
  {t : B} {av : Fin S.L → B} {X : Fin S.jetData.rank → B}

theorem genericPoint_chartIdealCharacterization {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
    (hσ : ∀ c : k, σ (algebraMap k (powerSubalgebra k Q.baseIdeal q) c) = algebraMap k B c) (TA : S.TubeChart i j h₁ h₂) (θ : S.TubeRing i j →+* B)
    (hσθ : ∀ c, σ c = θ (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)))
    (htθ : t = θ TA.embeddingData.parameter)
    (hXθ : ∀ l', X l' = θ (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l'))))
    (hI : ∀ x ∈ TA.embeddingData.vanishingIdeal S.innerBound, θ x ∈ Ideal.span {θ TA.embeddingData.parameter ^ S.innerBound})
    (hι : Function.Injective ι) (hR : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal ι.range) (hc : S.MatchesGenericCoordinates ι Ψ σ G l hu t av X)
    (hN : ∀ x ∈ S.normalizedBaseAlgebra, Ψ x ∈ ι.range) {h : MvPolynomial (Fin S.L) k} (hh : S.baseEmbedding h ≠ 0)
    {φ : S.DilatationPolynomialRing h →+* Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))} (hφ : S.IsCoordinateCompatible h φ)
    {𝔞 𝔟 : Ideal (S.DilatationPolynomialRing h)} (hD : S.BlowupChartCharacterizesFrameLocus h φ 𝔞 𝔟) {b : S.DilatationPolynomialRing h}
    (hhinv : (Ψ (S.baseEmbedding h))⁻¹ ∈ ι.range) (hbinv : (Ψ (toField hh b))⁻¹ ∈ ι.range) :
    ∀ x ∈ idealBlowupChart hh 𝔞 b, Ψ x ∈ ι.range := by
  have hχt : S.genericPoint σ hσ G l hu t av X (MvPolynomial.X none) = t :=
    S.pointOfCoordinates_parameter σ hσ G l hu t av _
  have hχ := genericPoint_isUnit (hσ := hσ) hι hc hh hhinv
  have hFF : S.LocallyInFiber (S.genericPoint σ hσ G l hu t av X) :=
    S.tube_point_locallyInFiber TA θ _ hI
      (fun c => (S.pointOfCoordinates_base σ hσ G l hu t av _ c).trans (hσθ c))
      (hχt.trans htθ)
      (fun l' => (S.pointOfCoordinates_frameCoordinate σ hσ G l hu t av _ X rfl l').trans (hXθ l'))
  have ht : Ψ S.tCoordinate = ι t := hc.2.1
  refine NormalTargetMaps.map_mem_of_mem_normalizedBlowupChart Ψ hR ?_ ?_
  · exact NormalTargetMaps.map_mem_of_mem_away Ψ (NormalTargetMaps.map_mem_of_mem_away Ψ hN hhinv) hbinv
  · intro g hg
    rcases hg with rfl | ⟨a, ha, rfl⟩
    · by_cases h0 : Ψ (S.tCoordinate ^ S.innerBound) = 0
      · rw [h0, div_zero]; exact Subalgebra.zero_mem _
      · rw [div_self h0]; exact Subalgebra.one_mem _
    · have hmem := S.chartIdeal_mem_of_locallyInFiber (φ := φ) hD _ hχ hFF ha
      rw [hχt, Ideal.mem_span_singleton'] at hmem
      obtain ⟨y, hy⟩ := hmem
      rw [genericPoint_compat_chart (hσ := hσ) hc hh hφ hχ a, ← hy, map_pow, ht, map_mul, map_pow]
      by_cases h0 : ι t ^ S.innerBound = 0
      · rw [h0, div_zero]; exact Subalgebra.zero_mem _
      · rw [mul_div_cancel_right₀ _ h0]; exact AlgHom.mem_range_self _ _

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
