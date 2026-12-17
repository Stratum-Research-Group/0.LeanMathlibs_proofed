import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.LiftExistenceDefs
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.MoveMonomialValuation.UntiltTubeModel
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TeichmullerExpansion.TeichmullerExpansion
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.MonomialNorm
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.ValuationOfUnitNearOne
import Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.CenterUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.CubeFrames
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SeminormPoint
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.BoundaryChartBalls
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltFieldRing
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.UntiltPointRestrictionToBase
section
section

open NNReal

universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.comp_algebraMap_eq (hk : ∃ M : Submonoid ℤ, IsLocalization M k) (ξ : WittVector p O) (η : L →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) :
    η.comp (algebraMap k L) = algebraMap k (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) := by
  obtain ⟨M, hM⟩ := hk
  exact IsLocalization.ringHom_ext M (RingHom.ext_int _ _)

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.topSubalgebraToUntiltField (hk : ∃ M : Submonoid ℤ, IsLocalization M k) (ξ : WittVector p O) (η : L →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) :
    (⊤ : Subalgebra k L) →ₐ[k] _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ :=
  { toRingHom := η.comp (⊤ : Subalgebra k L).val.toRingHom
    commutes' := fun r => by
      have := RingHom.congr_fun (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.comp_algebraMap_eq hk ξ η) r
      simpa using this }

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.isUnitIn_top_iff {x : L} : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (⊤ : Subalgebra k L) x ↔ x ≠ 0 :=
  ⟨fun h => h.2.1, fun h => ⟨Algebra.mem_top, h, Algebra.mem_top⟩⟩

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.untiltPointOfFieldMap (hk : ∃ M : Submonoid ℤ, IsLocalization M k) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ)
    (hD : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)) (η : L →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k L where
  ξ := ξ
  dist := hξ
  R := ⊤
  η := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.topSubalgebraToUntiltField hk ξ η
  ker x := by
    have := hD
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.isUnitIn_top_iff, not_not]
    change η (x : L) = 0 ↔ (x : L) = 0
    exact map_eq_zero_iff η η.injective

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.untiltPointOfFieldMap_seminorm (hk : ∃ M : Submonoid ℤ, IsLocalization M k) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ)
    (hD : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)) (η : L →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) (f : L) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.untiltPointOfFieldMap hk ξ hξ hD η).seminorm f = (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltFieldNorm Vp ξ (η f) : ℝ) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos (show f ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.untiltPointOfFieldMap hk ξ hξ hD η).R from Algebra.mem_top)]
  rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.untiltPointOfFieldMap_fieldMap (hk : ∃ M : Submonoid ℤ, IsLocalization M k) (ξ : WittVector p O) (hξ : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished Vp ξ)
    (hD : IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltRing Vp ξ)) (η : L →+* _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltField Vp ξ) (f : L) (h : f ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.untiltPointOfFieldMap hk ξ hξ hD η).R) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.untiltPointOfFieldMap hk ξ hξ hD η).η ⟨f, h⟩ = η f := rfl

end

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.localizationAt_bot {A : Subalgebra k L} (hA : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A ⊥ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨a, ha, b, hb, hb0, rfl⟩ := hA.2.1 x
  have h1 : a ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A ⊥ := Algebra.subset_adjoin (Or.inl ha)
  have h2 : b⁻¹ ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A ⊥ := by
    refine Algebra.subset_adjoin (Or.inr ⟨⟨b, hb⟩, ?_, rfl⟩)
    rw [Ideal.mem_bot]
    intro h
    exact hb0 (congrArg Subtype.val h)
  rw [div_eq_mul_inv]
  exact mul_mem h1 h2

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.exists_isNormalAffineChart_spec_subset {W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k L} (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety W) :
    ∃ A : Subalgebra k L, _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A ⊆ W := by
  obtain ⟨⟨s, -, ⟨A, hA⟩, hch, hWs⟩, -⟩ := hW
  refine ⟨A, hch A hA, ?_⟩
  rw [hWs]
  exact Set.subset_biUnion_of_mem (u := fun A => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec A) hA

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.top_mem_of_isNormalVariety {W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k L} (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety W) : (⊤ : Subalgebra k L) ∈ W := by
  obtain ⟨A, hA, hAW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.exists_isNormalAffineChart_spec_subset hW
  exact hAW ⟨⊥, Ideal.isPrime_bot, (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.localizationAt_bot hA).symm⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.one_mem_top_of_isCoherentIdeal {W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k L} (hW : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety W) {J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k L} (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal W J) :
    (1 : L) ∈ J ⊤ := by
  obtain ⟨A, hA, hAW⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.exists_isNormalAffineChart_spec_subset hW
  obtain ⟨S, -, hSA, ⟨f, hfS, hf0⟩, hJS⟩ := hJ A hA hAW
  rw [hJS ⊤ ⟨⊥, Ideal.isPrime_bot, (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.localizationAt_bot hA).symm⟩]
  have h := Submodule.smul_mem (Submodule.span (⊤ : Subalgebra k L) S)
    (⟨f⁻¹, Algebra.mem_top⟩ : (⊤ : Subalgebra k L)) (Submodule.subset_span hfS)
  rw [Subalgebra.smul_def, smul_eq_mul] at h
  change f⁻¹ * f ∈ _ at h
  rw [inv_mul_cancel₀ hf0] at h
  exact h

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.idealNorm_congr {W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k L} {J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k L} {w₁ w₂ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm k L} (hR : w₁.R = w₂.R)
    (hv : ∀ f, w₁.v f = w₂.v f) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm W J w₁ = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm W J w₂ := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LocalSeminorm.IsCentredAt
  simp only [hR, hv]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.idealNorm_toLocalSeminorm (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) (W : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k L) (J : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k L) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k L) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.idealNorm W J (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.SeminormPoint.toSeminormPoint hC P) = _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm W J P := rfl

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.seminorm_eq_of_isTiltAt (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k L} {x : L} {c : O} (h : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsTiltOfValue P x c) :
    P.seminorm x = (Vp.v c : ℝ) := by
  obtain ⟨hx, e⟩ := h
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  rw [dif_pos hx, e, (hC P.ξ P.dist).2.2.2.2.2.1, (hC P.ξ P.dist).1, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation Vp P.ξ P.dist).1]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.seminorm_le_of_mem_of_isChartLift (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k L} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety X) {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k L} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π X)
    {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k L} {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (AlgHom.id k L) P j τ)
    {R : Subalgebra k L} (hR : R ∈ X) (hcR : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R) {f : L} (hf : f ∈ π R) :
    P.seminorm f ≤ (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := by
  obtain ⟨R₁, hR₁, hc₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.exists_center_of_lift hC c hL
  have hm : ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : L) ∈ P.R := (hL.1 _ (c.σ _).2).1
  have hmv : P.seminorm ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : L) = (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.valuation_chartSection hC hL, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.untiltNorm_monomial P.dist c.C hL.2.1]
  have e : R = R₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.center_unique hC hX P hR (c.sub hR₁) hcR hc₁
  subst e
  rw [c.pi R hR₁] at hf
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointsOfCharts.seminorm_le_of_mem_spanIn hC P hc₁.1 (fun f hf => (hc₁.2 f hf).1) (by rintro x rfl; exact hm)
    (NNReal.coe_nonneg _) (by rintro x rfl; exact hmv.le) f hf

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.untiltIdealNorm_eq_of_isChartLift (hC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.UntiltFieldIsValued Vp) {X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k L} (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety X) {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k L} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π X)
    {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k L} {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (AlgHom.id k L) P j τ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.untiltIdealNorm X π P = (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := by
  obtain ⟨R₁, hR₁, hc₁⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.exists_center_of_lift hC c hL
  have hmv : P.seminorm ((c.σ (∏ i, c.C.coord i ^ c.C.α i) : c.A) : L) = (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.valuation_chartSection hC hL, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.TwistedMoveLift.untiltNorm_monomial P.dist c.C hL.2.1]
  have hub : ∀ t ∈ {t | ∃ R ∈ X, _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R ∧ ∃ f ∈ π R, t = P.seminorm f},
      t ≤ (Vp.v (∏ i, τ i ^ c.C.α i) : ℝ) := by
    rintro t ⟨R, hR, hcR, f, hf, rfl⟩
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.seminorm_le_of_mem_of_isChartLift hC hX c hL hR hcR hf
  refine le_antisymm (Real.sSup_le hub (NNReal.coe_nonneg _)) (le_csSup ⟨_, hub⟩ ?_)
  refine ⟨R₁, c.sub hR₁, hc₁, _, ?_, hmv.symm⟩
  rw [c.pi R₁ hR₁]
  exact Submodule.subset_span rfl

end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K']
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O} [Algebra k (WittVector p O)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.comapBase_top : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase (K := K) (⊤ : Subalgebra k K') = ⊤ := by
  ext x; simp [_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.isUnitIn_comapBase_iff {R : Subalgebra k K'} {x : K} : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase R) x ↔ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R (algebraMap K K' x) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase
  simp only [Subalgebra.mem_comap, IsScalarTower.coe_toAlgHom', map_inv₀, ne_eq,
    map_eq_zero_iff _ (algebraMap K K').injective]

noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.restrictUntiltPoint (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K') : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K where
  ξ := P.ξ
  dist := P.dist
  R := _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase P.R
  η := P.η.comp (((IsScalarTower.toAlgHom k K K').comp (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase P.R).val).codRestrict P.R (fun x => x.2))
  ker x := by
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.isUnitIn_comapBase_iff]
    exact P.ker _

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.restrictUntiltPoint_seminorm (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K') (f : K) : (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.restrictUntiltPoint (K := K) P).seminorm f = P.seminorm (algebraMap K K' f) := by
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint.seminorm
  by_cases h : f ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.restrictUntiltPoint (K := K) P).R
  · rw [dif_pos h, dif_pos (show algebraMap K K' f ∈ P.R from h)]
    rfl
  · rw [dif_neg h, dif_neg (show algebraMap K K' f ∉ P.R from h)]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.isChartLift_restrictUntiltPoint {π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K} {U : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryZariskiChart p π U) {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K'}
    {j : c.S →+* WittVector p O} {τ : Fin c.n → O} (hL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (IsScalarTower.toAlgHom k K K') P j τ) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsChartLift c (AlgHom.id k K) (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.restrictUntiltPoint P) j τ := by
  refine ⟨fun a ha => ⟨(hL.1 a ha).1, ?_⟩, hL.2.1, fun s => ?_⟩
  · rw [AlgHom.id_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.restrictUntiltPoint_seminorm]; exact (hL.1 a ha).2
  · obtain ⟨h, e⟩ := hL.2.2 s
    exact ⟨h, e⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.isCenter_restrictUntiltPoint_comapBase {P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint Vp k K'} {R : Subalgebra k K'} (c : _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf P R) :
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsCenterOf (_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.restrictUntiltPoint (K := K) P) (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.comapBase R) := by
  refine ⟨fun x hx => c.1 hx, fun f hf => ?_⟩
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.restrictUntiltPoint_seminorm, _root_.Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.isUnitIn_comapBase_iff]
  exact c.2 _ hf

end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas.GradedChartTransitions.UntiltPointRestrictionToBase.UntiltPointRestrictionToBase
