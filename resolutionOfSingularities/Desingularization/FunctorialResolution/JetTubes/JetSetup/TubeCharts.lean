import Desingularization.FunctorialResolution.JetTubes.ChartFittingNorms.ArcsOnCoverCharts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.PointConditions
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes TensorProduct

noncomputable section

private theorem hahnNorm_pow_aux {κ : Type u} [Field κ] (x : HahnRing κ) (n : ℕ) :
    hahnNorm (x ^ n) = hahnNorm x ^ n := by
  induction n with
  | zero => simp [HahnNorm.hahnNorm_one]
  | succ n ih => rw [pow_succ, HahnNorm.hahnNorm_mul, ih, pow_succ]

theorem ChartFittingNorms.sSup_norm_sup_span_pow_mul {C : Type u} [CommRing C] {κ : Type u} [Field κ] (z : C →+* HahnRing κ) (I J : Ideal C) (T : C) (M : ℕ) :
    sSup ((fun x => hahnNorm (z x)) '' ((I ⊔ Ideal.span {T ^ M} * J : Ideal C) : Set C)) =
      max (sSup ((fun x => hahnNorm (z x)) '' (I : Set C))) (hahnNorm (z T) ^ M * sSup ((fun x => hahnNorm (z x)) '' (J : Set C))) := by
  have hb : ∀ S : Set C, BddAbove ((fun x => hahnNorm (z x)) '' S) :=
    fun S => ChartFittingNorms.bddAbove_norm (fun x => z x) S
  have hne : ∀ K : Ideal C, ((fun x => hahnNorm (z x)) '' (K : Set C)).Nonempty :=
    fun K => ⟨_, 0, K.zero_mem, rfl⟩
  have hle : ∀ (K : Ideal C) (x : C), x ∈ K → hahnNorm (z x) ≤ sSup ((fun x => hahnNorm (z x)) '' (K : Set C)) :=
    fun K x hx => le_csSup (hb _) ⟨x, hx, rfl⟩
  have hnn : ∀ K : Ideal C, 0 ≤ sSup ((fun x => hahnNorm (z x)) '' (K : Set C)) :=
    fun K => le_trans (HahnNorm.hahnNorm_nonneg _) (hle K 0 K.zero_mem)
  apply le_antisymm
  · apply csSup_le (hne _)
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨i, hi, y, hy, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨j, hj, rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
    show hahnNorm (z (i + T ^ M * j)) ≤ _
    rw [map_add]
    refine le_trans (HahnNorm.hahnNorm_add_le_max _ _) (max_le_max (hle I i hi) ?_)
    rw [map_mul, HahnNorm.hahnNorm_mul, map_pow, hahnNorm_pow_aux]
    exact mul_le_mul_of_nonneg_left (hle J j hj) (pow_nonneg (HahnNorm.hahnNorm_nonneg _) _)
  · apply max_le
    · exact csSup_le_csSup (hb _) (hne _) (Set.image_mono (SetLike.coe_mono le_sup_left))
    · rcases (pow_nonneg (HahnNorm.hahnNorm_nonneg (z T)) M).eq_or_lt with h0 | hpos
      · rw [← h0, zero_mul]
        exact hnn _
      · rw [← le_div_iff₀' hpos]
        apply csSup_le (hne _)
        rintro _ ⟨j, hj, rfl⟩
        rw [le_div_iff₀' hpos]
        have hm : T ^ M * j ∈ (I ⊔ Ideal.span {T ^ M} * J : Ideal C) :=
          Ideal.mem_sup_right (Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hj)
        have h := hle _ _ hm
        rwa [map_mul, HahnNorm.hahnNorm_mul, map_pow, hahnNorm_pow_aux] at h

theorem ChartFittingNorms.pow_mem_jacobian {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A]
    {F : GenericallySmoothFamily k B} (E : EtaleCoordinateChart F A) (N n : ℕ) (hn : F.fittingExponent + 1 ≤ n) : E.parameter ^ n ∈ E.jacobianIdeal N := by
  unfold EtaleCoordinateChart.jacobianIdeal
  apply Ideal.mem_sup_right
  rw [Ideal.mem_span_singleton]
  exact pow_dvd_pow _ hn

theorem ChartFittingNorms.pow_mem_tubeIdeal_sup_jacobian {k B A : Type u} [Field k] [CommRing B] [Algebra k B] [CommRing A] [Algebra k A]
    {F : GenericallySmoothFamily k B} (E : EtaleCoordinateChart F A) (N M n : ℕ) (hn : F.fittingExponent + 1 ≤ n) :
    E.parameter ^ (M + n) ∈ E.newtonIdeal N ⊔ Ideal.span {E.parameter ^ M} * E.jacobianIdeal N := by
  apply Ideal.mem_sup_right
  rw [pow_add]
  exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) (ChartFittingNorms.pow_mem_jacobian E N n hn)

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

def TubeIndex : Type :=
  {p : Fin S.jetData.rank × Fin S.jetData.rank × ℕ × ℕ // S.jetData.degree p.1 = (p.2.2.1 + 1, 0) ∧ S.jetData.degree p.2.1 = (0, p.2.2.2 + 1)}

instance instFiniteTubeIndex : Finite S.TubeIndex := by
  refine Finite.of_injective (fun p : S.TubeIndex => (p.1.1, p.1.2.1)) ?_
  rintro ⟨⟨i, j, a, b⟩, hi, hj⟩ ⟨⟨i', j', a₂, b₂⟩, hi', hj'⟩ he
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  have e1 : a = a₂ := by rw [hi] at hi'; simp only [Prod.mk.injEq] at hi'; omega
  have e2 : b = b₂ := by rw [hj] at hj'; simp only [Prod.mk.injEq] at hj'; omega
  subst e1 e2
  rfl

def frameCoordHom : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank →+* S.ParameterRing :=
  MvPolynomial.eval₂Hom ((MvPolynomial.C : MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f →+* S.ParameterRing).comp
    (algebraMap (powerSubalgebra k Q.baseIdeal q) (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f)))
    (fun o => match o with
      | none => MvPolynomial.X none
      | some l => S.universalFrameCoordinate l)

lemma frameCoordHom_comp_point {Λ : Type u} [CommRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ) :
    (ξ : S.ParameterRing →+* Λ).comp S.frameCoordHom = S.ambientEvaluation (S.baseMap ξ).toRingHom (S.tValue ξ) (S.uValues ξ) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp [frameCoordHom, ambientEvaluation, baseMap, MvPolynomial.algebraMap_eq]
  · intro o
    cases o with
    | none => simp [frameCoordHom, ambientEvaluation, tValue]
    | some l => simp [frameCoordHom, ambientEvaluation, frameCoordinates_eq_eval]

lemma frameCoordHom_X_mul_X (i j : Fin S.jetData.rank) :
    S.frameCoordHom (MvPolynomial.X (some i) * MvPolynomial.X (some j)) = S.universalFrameCoordinate i * S.universalFrameCoordinate j := by
  simp [frameCoordHom]

abbrev AwayShiftedCoord (h : MvPolynomial (Fin S.L) k) : Type u := Localization.Away (S.parameterSubstitution (MvPolynomial.rename Sum.inl h))

section

variable (h : MvPolynomial (Fin S.L) k) {R Aa : Type u} [CommRing R] [CommRing Aa] [Algebra R Aa]
  [Algebra R (S.AwayShiftedCoord h)]

def toTensorChart : S.ParameterRing →+* SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h) :=
  (SmoothCoverDescent.tensorIncludeRight R Aa (S.AwayShiftedCoord h)).toRingHom.comp (algebraMap S.ParameterRing (S.AwayShiftedCoord h))

def tubeChartUnit (α : S.TubeIndex) : SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h) :=
  S.toTensorChart h (S.frameCoordHom (MvPolynomial.X (some α.1.1) * MvPolynomial.X (some α.1.2.1)))

lemma frameCoord_isUnit_tubeChart (α : S.TubeIndex) :
    IsUnit (((algebraMap (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) (Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) α))).comp
      ((S.toTensorChart h).comp S.frameCoordHom)) (MvPolynomial.X (some α.1.1) * MvPolynomial.X (some α.1.2.1))) := by
  exact IsLocalization.Away.algebraMap_isUnit (S.tubeChartUnit h (R := R) (Aa := Aa) α)

def frameCoordToTubeChart (α : S.TubeIndex) : S.TubeRing α.1.1 α.1.2.1 →+* Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) α) :=
  IsLocalization.Away.lift (MvPolynomial.X (some α.1.1) * MvPolynomial.X (some α.1.2.1) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank)
    (g := (algebraMap (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) (Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) α))).comp
      ((S.toTensorChart h).comp S.frameCoordHom))
    (S.frameCoord_isUnit_tubeChart h α)

lemma frameCoordToTubeChart_algebraMap (α : S.TubeIndex) (p : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) :
    S.frameCoordToTubeChart h (R := R) (Aa := Aa) α (algebraMap _ (S.TubeRing α.1.1 α.1.2.1) p) =
      algebraMap (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) _ (S.toTensorChart h (S.frameCoordHom p)) := by
  unfold frameCoordToTubeChart
  rw [IsLocalization.Away.lift_eq]
  rfl

abbrev tubeChartAt (T6 : S.TubeCover) (α : S.TubeIndex) :
    S.TubeChart α.1.1 α.1.2.1 (α.2.1 ▸ S.isJetOf.1 α.1.1) (α.2.2 ▸ S.isJetOf.1 α.1.2.1) :=
  T6.chart α.1.1 α.1.2.1 α.1.2.2.1 α.1.2.2.2 α.2.1 α.2.2 _ _

def tubeJacobianIdeal (T6 : S.TubeCover) (α : S.TubeIndex) : Ideal (Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) α)) :=
  ((S.tubeChartAt T6 α).embeddingData.jacobianIdeal S.tubeLevel).map (S.frameCoordToTubeChart h α)

def tubeNormalIdeal (T6 : S.TubeCover) (α : S.TubeIndex) : Ideal (Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) α)) :=
  ((S.tubeChartAt T6 α).embeddingData.newtonIdeal S.tubeLevel ⊔
    Ideal.span {(S.tubeChartAt T6 α).embeddingData.parameter ^ S.M} * (S.tubeChartAt T6 α).embeddingData.jacobianIdeal S.tubeLevel).map (S.frameCoordToTubeChart h α)

variable (T : Aa)

def coverJacobianIdeal (T6 : S.TubeCover) : Ideal (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) :=
  Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (ChartFittingNorms.coverIdeal T (S.tubeChartUnit h (R := R) (Aa := Aa)) (S.tubeJacobianIdeal h T6))

def coverNormalIdeal (T6 : S.TubeCover) : Ideal (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) :=
  Desingularization.FunctorialResolution.IntegralClosurePowers.integralClosureIdeal (ChartFittingNorms.coverIdeal T (S.tubeChartUnit h (R := R) (Aa := Aa)) (S.tubeNormalIdeal h T6))

lemma integralClosure_coverJacobianIdeal (T6 : S.TubeCover) : Desingularization.FunctorialResolution.Ingredients.integralClosureSet (S.coverJacobianIdeal h (R := R) T T6) = SetLike.coe (S.coverJacobianIdeal h (R := R) T T6) := by
  exact ChartFittingNorms.integralClosure_integralClosureIdeal _

lemma integralClosure_coverNormalIdeal (T6 : S.TubeCover) : Desingularization.FunctorialResolution.Ingredients.integralClosureSet (S.coverNormalIdeal h (R := R) T T6) = SetLike.coe (S.coverNormalIdeal h (R := R) T T6) := by
  exact ChartFittingNorms.integralClosure_integralClosureIdeal _

theorem pow_mem_coverJacobianIdeal (T6 : S.TubeCover) (HT : algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) T = S.toTensorChart h (MvPolynomial.X none)) :
    algebraMap Aa (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) T ^ (S.M + S.fittingExponent + 1) ∈ S.coverJacobianIdeal h (R := R) T T6 ∧
      algebraMap Aa (SmoothCoverDescent.CoverProduct T (S.tubeChartUnit h (R := R) (Aa := Aa))) T ^ (S.M + S.fittingExponent + 1) ∈ S.coverNormalIdeal h (R := R) T T6 := by
  have e2 : S.frameCoordHom (MvPolynomial.X none) = MvPolynomial.X none := by simp [frameCoordHom]
  have key : ∀ α : S.TubeIndex,
      algebraMap Aa (Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) α)) T ^ (S.M + S.fittingExponent + 1) =
        S.frameCoordToTubeChart h (R := R) (Aa := Aa) α ((S.tubeChartAt T6 α).embeddingData.parameter ^ (S.M + S.fittingExponent + 1)) := by
    intro α
    have e1 := (S.tubeChartAt T6 α).embeddingData_parameter
    have e3 := S.frameCoordToTubeChart_algebraMap h (R := R) (Aa := Aa) α (MvPolynomial.X none)
    have e4 : algebraMap Aa (Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) α)) T = algebraMap (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) (Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) α)) (algebraMap Aa (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) T) :=
      IsScalarTower.algebraMap_apply _ _ _ _
    have e5 : algebraMap Aa (Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) α)) T =
        S.frameCoordToTubeChart h (R := R) (Aa := Aa) α (S.tubeChartAt T6 α).embeddingData.parameter :=
      e4.trans ((congrArg (algebraMap (SmoothCoverDescent.TensorFiber R Aa (S.AwayShiftedCoord h)) (Localization.Away (S.tubeChartUnit h (R := R) (Aa := Aa) α))) (HT.trans (congrArg (S.toTensorChart h) e2.symm))).trans
        (e3.symm.trans (congrArg (S.frameCoordToTubeChart h (R := R) (Aa := Aa) α) e1.symm)))
    exact (congrArg (· ^ (S.M + S.fittingExponent + 1)) e5).trans (map_pow _ _ _).symm
  have hfe : ∀ α : S.TubeIndex, (S.tubeChartAt T6 α).fiberData.fittingExponent = S.fittingExponent :=
    fun α => (S.tubeChartAt T6 α).fiberData_height
  constructor
  · refine IntegralClosurePowers.le_integralClosureIdeal _ (ChartFittingNorms.pow_mem_coverIdeal _ _ _ _ fun α => ?_)
    have hm := Ideal.mem_map_of_mem (S.frameCoordToTubeChart h (R := R) (Aa := Aa) α)
      (ChartFittingNorms.pow_mem_jacobian (S.tubeChartAt T6 α).embeddingData S.tubeLevel (S.M + S.fittingExponent + 1)
        (by rw [hfe]; omega))
    exact (key α).symm ▸ hm
  · refine IntegralClosurePowers.le_integralClosureIdeal _ (ChartFittingNorms.pow_mem_coverIdeal _ _ _ _ fun α => ?_)
    have hx := ChartFittingNorms.pow_mem_tubeIdeal_sup_jacobian (S.tubeChartAt T6 α).embeddingData S.tubeLevel S.M
      (S.fittingExponent + 1) (by rw [hfe])
    rw [← add_assoc] at hx
    have hm := Ideal.mem_map_of_mem (S.frameCoordToTubeChart h (R := R) (Aa := Aa) α) hx
    have hm' : S.frameCoordToTubeChart h (R := R) (Aa := Aa) α
        ((S.tubeChartAt T6 α).embeddingData.parameter ^ (S.M + S.fittingExponent + 1)) ∈
          S.tubeNormalIdeal h (R := R) (Aa := Aa) T6 α := by
      unfold tubeNormalIdeal
      exact hm
    exact Eq.mpr (congrArg (· ∈ S.tubeNormalIdeal h (R := R) (Aa := Aa) T6 α) (key α)) hm'

end

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
