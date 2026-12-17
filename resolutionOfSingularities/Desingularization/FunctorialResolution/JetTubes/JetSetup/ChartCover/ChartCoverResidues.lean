import Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.ChartCoverCompatibility
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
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

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}

attribute [local instance] chartAlgebra tubeRingAlgebra

namespace ChartCover

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  {TA : S.TubeChart i j h₁ h₂} {B : Type u} [CommRing B] [Algebra k B] (d : ChartData S TA B)

omit [IsDomain (powerSubalgebra k Q.baseIdeal q)] in
lemma awayToField_injective {L : Type u} [Field L] [Algebra k L] (ι : B →ₐ[k] L) (hι : Function.Injective ι) {s : B}
    (hs : s ≠ 0) : Function.Injective (_root_.Desingularization.FunctorialResolution.JetTubes.JetSetup.ChartCover.awayToField ι hι hs) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers s) x
  dsimp only at hx ⊢
  have h2 := congrArg (awayToField ι hι hs) (IsLocalization.mk'_spec (Localization.Away s) a m)
  rw [map_mul, hx, zero_mul, awayToField_algebraMap] at h2
  have ha : a = 0 := hι (h2.symm.trans (map_zero ι).symm)
  rw [ha, IsLocalization.mk'_zero]

omit [IsDomain (powerSubalgebra k Q.baseIdeal q)] in
lemma inv_mem_away_of_mul_eq {L : Type u} [Field L] [Algebra k L] (ι : B →ₐ[k] L) {w : B} (hw : ι w ≠ 0) {Y : L}
    (u : B) (hY : Y * ι u = ι w) : Y⁻¹ ∈ Desingularization.SemistableReduction.BirationalAlgebra.away ι.range (ι w) := by
  have hY0 : Y ≠ 0 := by
    rintro rfl
    rw [zero_mul] at hY
    exact hw hY.symm
  have hu : ι u ≠ 0 := by
    intro h
    rw [h, mul_zero] at hY
    exact hw hY.symm
  have hinv : Y⁻¹ = ι u * (ι w)⁻¹ := by
    rw [← hY]
    field_simp
  rw [hinv]
  show _ ∈ Algebra.adjoin k _
  exact Subalgebra.mul_mem _ (Algebra.subset_adjoin (Set.mem_union_left _ (AlgHom.mem_range_self ι u)))
    (Algebra.subset_adjoin (Set.mem_union_right _ (Set.mem_singleton _)))

lemma frameCoordinates_eq (s : B) (b : Fin S.jetData.rank) :
    frameCoordinates d s b = algebraMap B (Localization.Away s) (∑ l, d.hom (frameElement S i j l) * d.frame l b) := by
  simp only [frameCoordinates, Matrix.vecMul, dotProduct, Matrix.map_apply, map_sum, map_mul]

variable (𝔪 : Ideal B) [h𝔪 : 𝔪.IsMaximal]

omit [IsDomain (powerSubalgebra k Q.baseIdeal q)] in
lemma mk_ne_zero_of_not_mem {b : B} (hb : b ∉ 𝔪) : Ideal.Quotient.mk 𝔪 b ≠ 0 := by
  intro h
  exact hb (Ideal.Quotient.eq_zero_iff_mem.1 h)

def awayToResidue {s : B} (hs : s ∉ 𝔪) : Localization.Away s →ₐ[k] B ⧸ 𝔪 :=
  IsLocalization.Away.liftAlgHom s (f := Ideal.Quotient.mkₐ k 𝔪)
    (by letI := Ideal.Quotient.field 𝔪; exact isUnit_iff_ne_zero.2 (mk_ne_zero_of_not_mem 𝔪 hs))

omit [IsDomain (powerSubalgebra k Q.baseIdeal q)] in
lemma awayToResidue_algebraMap {s : B} (hs : s ∉ 𝔪) (b : B) :
    awayToResidue (k := k) 𝔪 hs (algebraMap B (Localization.Away s) b) = Ideal.Quotient.mk 𝔪 b := by
  simp [awayToResidue, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]

variable {s : B} (hs : s ∉ 𝔪) (hf : IsUnit (algebraMap B (Localization.Away s) (d.hom (unitElement S i j))))

lemma residue_parameter : S.tValue ((awayToResidue (k := k) 𝔪 hs).comp (coordinateMap d hf)) = Ideal.Quotient.mk 𝔪 (d.hom TA.embeddingData.parameter) := by
  simp only [JetSetup.tValue, AlgHom.comp_apply, coordinateMap_parameter, awayToResidue_algebraMap]

lemma residue_in_formal_fibre (hT : d.hom TA.embeddingData.parameter ∈ 𝔪) :
    S.InFormalFiber (S.uValues ((awayToResidue (k := k) 𝔪 hs).comp (coordinateMap d hf))) (S.baseMap ((awayToResidue (k := k) 𝔪 hs).comp (coordinateMap d hf))).toRingHom
      (S.tValue ((awayToResidue (k := k) 𝔪 hs).comp (coordinateMap d hf))) := by
  have : IsLocalRing (B ⧸ 𝔪) := by
    let := Ideal.Quotient.field 𝔪
    infer_instance
  obtain ⟨hb, -, -⟩ := S.consts
  have hn : S.innerBound ≠ 0 := by omega
  have hI : ∀ x ∈ TA.embeddingData.vanishingIdeal S.innerBound,
      ((Ideal.Quotient.mk 𝔪).comp d.hom) x = 0 := by
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.2
    have h2 : Ideal.span {d.hom TA.embeddingData.parameter ^ S.innerBound} ≤ 𝔪 :=
      Ideal.span_le.2 (Set.singleton_subset_iff.2 (Ideal.pow_mem_of_mem 𝔪 hT _ (Nat.pos_of_ne_zero hn)))
    exact h2 (d.hom_tubeIdeal_mem x hx)
  have hT' : ((Ideal.Quotient.mk 𝔪).comp d.hom) TA.embeddingData.parameter ^ S.innerBound = 0 := by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.2 hT, zero_pow hn]
  have key := JetSetup.tube_point_in_fiber_of_nilpotent S TA ((Ideal.Quotient.mk 𝔪).comp d.hom) hI hT'
  have hdet : IsUnit (d.frame.map (Ideal.Quotient.mk 𝔪)).det := by
    have e : (d.frame.map (Ideal.Quotient.mk 𝔪)).det = Ideal.Quotient.mk 𝔪 d.frame.det := by
      rw [RingHom.map_det]
      rfl
    rw [e]
    exact (isUnit_of_mul_isUnit_right d.isUnit_scale_mul_det).map _
  have hG : S.groupMatrix ((awayToResidue (k := k) 𝔪 hs).comp (coordinateMap d hf)) =
      d.frame.map (Ideal.Quotient.mk 𝔪) := by
    ext a b
    simp only [JetSetup.groupMatrix, Matrix.of_apply, Matrix.map_apply, JetSetup.ofFraction, AlgHom.comp_apply,
      coordinateMap_C, fractionMap_frame, awayToResidue_algebraMap]
  have hX : S.xValues ((awayToResidue (k := k) 𝔪 hs).comp (coordinateMap d hf)) =
      Matrix.vecMul (fun l => Ideal.Quotient.mk 𝔪 (d.hom (frameElement S i j l))) (d.frame.map (Ideal.Quotient.mk 𝔪)) := by
    funext b
    simp only [JetSetup.xValues, AlgHom.comp_apply, coordinateMap_frame, frameCoordinates_eq, awayToResidue_algebraMap,
      map_sum, map_mul, Matrix.vecMul, dotProduct, Matrix.map_apply]
  have e1 : S.uValues ((awayToResidue (k := k) 𝔪 hs).comp (coordinateMap d hf)) =
      fun l => ((Ideal.Quotient.mk 𝔪).comp d.hom)
        ((algebraMap (Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)) (MvPolynomial.X (some l))) := by
    rw [JetSetup.uValues, hX, hG, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hdet, Matrix.vecMul_one]
    rfl
  have e2 : (S.baseMap ((awayToResidue (k := k) 𝔪 hs).comp (coordinateMap d hf))).toRingHom =
      ((Ideal.Quotient.mk 𝔪).comp d.hom).comp
        ((algebraMap (Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j)).comp MvPolynomial.C) := by
    ext c
    simp only [JetSetup.baseMap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply, RingHom.comp_apply,
      IsScalarTower.coe_toAlgHom']
    rw [IsScalarTower.algebraMap_apply (↥(powerSubalgebra k Q.baseIdeal q))
      (GeneralLinearTorsor.MatrixPolynomialRing (↥(powerSubalgebra k Q.baseIdeal q)) S.jetData.rank)
      (MatrixCoordinateLocalization (↥(powerSubalgebra k Q.baseIdeal q)) S.jetData.rank S.f) c]
    rw [MvPolynomial.algebraMap_eq, MvPolynomial.algebraMap_eq, coordinateMap_C]
    rw [fractionMap_C, awayToResidue_algebraMap, constantMap_apply]
  have e3 : S.tValue ((awayToResidue (k := k) 𝔪 hs).comp (coordinateMap d hf)) =
      ((Ideal.Quotient.mk 𝔪).comp d.hom) TA.embeddingData.parameter :=
    residue_parameter d 𝔪 hs hf
  rw [e1, e2, e3]
  exact key

lemma residue_mem_base_ideal : PointOfIdeals S.quotientIdealI S.quotientIdealA (S.coefficientMapValues ((awayToResidue (k := k) 𝔪 hs).comp (coordinateMap d hf))) := by
  have hval : S.coefficientMapValues ((awayToResidue (k := k) 𝔪 hs).comp (coordinateMap d hf)) =
      fun l => (GeneralLinearTorsor.pointScalarUnit ((awayToResidue (k := k) 𝔪 hs).comp (fractionMap d hf)) : B ⧸ 𝔪) *
        invariantEval S.κ S.N (GeneralLinearTorsor.pointBase ((awayToResidue (k := k) 𝔪 hs).comp (fractionMap d hf)))
          (GeneralLinearTorsor.pointGL ((awayToResidue (k := k) 𝔪 hs).comp (fractionMap d hf))) l := by
    funext l
    rw [GeneralLinearTorsor.coe_pointScalarUnit,
      ← GeneralLinearTorsor.invariantCoordinate_eval S.κ S.N ((awayToResidue (k := k) 𝔪 hs).comp (fractionMap d hf)) l,
      ← S.quotient.2.2.2.1 l]
    simp only [JetSetup.coefficientMapValues, JetSetup.ofFraction, AlgHom.comp_apply, coordinateMap_C]
  rw [hval]
  exact S.quotient.2.2.2.2.2.2.1 (B ⧸ 𝔪) _ _ _
    (GeneralLinearTorsor.isUnit_pointBase_apply ((awayToResidue (k := k) 𝔪 hs).comp (fractionMap d hf)))

end ChartCover

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
