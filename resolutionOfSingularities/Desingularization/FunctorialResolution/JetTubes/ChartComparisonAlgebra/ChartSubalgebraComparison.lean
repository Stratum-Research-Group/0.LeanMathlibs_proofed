import Desingularization.FunctorialResolution.JetTubes.JetSetup.ComparisonProperties
import Desingularization.FunctorialResolution.JetTubes.CoefficientExtension.Normalization
import Desingularization.FunctorialResolution.JetTubes.NormalTargetMaps.MembershipUnderMaps
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TowerActions
import Desingularization.Statements
import Desingularization.HironakaResolution.Schemes.IdealSheafDataSupplement
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.NormalizeIntegralSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.CloseUpSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.IdealSheafBasicsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.ValuativeBlowupPropertiesSupplement
import Desingularization.SemistableReduction.SeriesFamilies.DeformationDefs
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.SemistableReduction.BirationalAlgebra

noncomputable section

namespace ChartComparisonAlgebra

theorem span_eq_singleton_of_divides {k L : Type u} [Field k] [Field L] [Algebra k L] (P : Subalgebra k L) (G : Set L) {d : L}
    (hd : d ∈ P) (hdG : d ∈ G) (hG : ∀ x ∈ G, x / d ∈ P) (hd0 : d ≠ 0) :
    Ideal.span {p : P | (p : L) ∈ G} = Ideal.span {(⟨d, hd⟩ : P)} := by
  apply le_antisymm
  · rw [Ideal.span_le]
    intro p hp
    have hq : (p : L) / d ∈ P := hG _ hp
    have hpd : p = (⟨d, hd⟩ : P) * ⟨(p : L) / d, hq⟩ := by
      apply Subtype.ext
      show (p : L) = d * ((p : L) / d)
      field_simp
    rw [hpd]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.subset_span (show ((⟨d, hd⟩ : P) : L) ∈ G from hdG)

private theorem div_mem_of_mem_spanIn {k K L : Type u} [Field k] [Field K] [Field L] [Algebra k K] [Algebra k L]
    (Ψ : K →ₐ[k] L) (A : Subalgebra k K) (P : Subalgebra k L) (hA : ∀ x ∈ A, Ψ x ∈ P) (G : Set K) {d : L}
    (hG : ∀ g ∈ G, Ψ g / d ∈ P) {x : K} (hx : x ∈ Desingularization.LogRegularModels.spanIn A G) : Ψ x / d ∈ P := by
  have hx' : x ∈ Submodule.span A G := hx
  clear hx
  induction hx' using Submodule.span_induction with
  | mem y hy => exact hG y hy
  | zero => simp
  | add y z _ _ hy hz =>
    rw [map_add, add_div]
    exact add_mem hy hz
  | smul c y _ hy =>
    change Ψ ((c : K) * y) / d ∈ P
    rw [map_mul, mul_div_assoc]
    exact mul_mem (hA _ c.2) hy

section

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] {S : JetSetup k A K Q q m}
  {L : Type u} [Field L] [Algebra k L]

private theorem map_descent_mem_patch {D : S.PatchAtlas} (hG : D.IsAdmissible) (Ψ : S.AmbientFunctionField →ₐ[k] L) {X' : Subalgebra k L} {a : Fin D.numPatches}
    (hXX : ∀ x ∈ D.patchRing a, Ψ x ∈ X') (j₀ : Fin (D.numFittingGenerators a)) (e₀ : Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a)) :
    ∀ x ∈ D.blowupChart a, Ψ x ∈ SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex) := by
  intro x hx
  let N₁ := Desingularization.SemistableReduction.BirationalAlgebra.normalizedBlowupChart X' (Ψ '' D.centerSet a) (Ψ (S.tCoordinate ^ S.innerBound))
  have hN₁ : Desingularization.SemistableReduction.BirationalAlgebra.IsNormal N₁ := CoefficientExtension.normal_normalize _
  have hXN : ∀ y ∈ X', y ∈ N₁ := fun y hy =>
    CoefficientExtension.le_normalize _ (Algebra.subset_adjoin (Or.inl hy))
  have hxN : Ψ x ∈ N₁ := by
    unfold JetSetup.PatchAtlas.blowupChart at hx
    refine NormalTargetMaps.map_mem_of_mem_normalizedBlowupChart Ψ hN₁ (fun y hy => hXN _ (hXX y hy)) ?_ x hx
    intro y hy
    exact CoefficientExtension.le_normalize _ (Algebra.subset_adjoin (Or.inr ⟨Ψ y, ⟨y, hy, rfl⟩, rfl⟩))
  apply SmoothRestriction.ChartFamilies.double_blowup_le_chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex)
  exact CoefficientExtension.le_normalize _ (Algebra.subset_adjoin (Or.inl hxN))

private theorem norm_eq_of_span_eq {P : Subalgebra k L} {T' : L} (hT : T' ∈ P) (G₁ G₂ : Set L) {δ : L} (hδ : δ ∈ P)
    (h : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ → ∀ y : HahnArc k κ P ⟨T', hT⟩,
      supNorm y (Ideal.span {p : P | (p : L) ∈ G₁} : Set P) = supNorm y (Ideal.span {p : P | (p : L) ∈ G₂} : Set P))
    (hs : Ideal.span {p : P | (p : L) ∈ G₁} = Ideal.span {(⟨δ, hδ⟩ : P)}) :
    SmoothRestriction.ChartFamilies.SupNormEqOnPoints P hT G₂ hδ := by
  intro κ _ _ hκ y
  rw [← hs]
  exact (h κ hκ y).symm

private theorem parameter_pow_mem_span {D : S.PatchAtlas} (Ψ : S.AmbientFunctionField →ₐ[k] L) {P : Subalgebra k L} {a : Fin D.numPatches}
    (hD0 : ∀ x ∈ D.blowupChart a, Ψ x ∈ P) (hTP : Ψ S.tCoordinate ∈ P) {n : ℕ} (G' : Set S.AmbientFunctionField) {d : L} (hd : d ∈ P)
    (hd0 : d ≠ 0) (hG' : ∀ x ∈ G', Ψ x / d ∈ P) (hmem : S.tCoordinate ^ n ∈ Desingularization.LogRegularModels.spanIn (D.blowupChart a) G') :
    ∃ n' : ℕ, (⟨Ψ S.tCoordinate, hTP⟩ : P) ^ n' ∈ Ideal.span {(⟨d, hd⟩ : P)} := by
  refine ⟨n, ?_⟩
  have hq : Ψ (S.tCoordinate ^ n) / d ∈ P := div_mem_of_mem_spanIn Ψ (D.blowupChart a) P hD0 G' hG' hmem
  rw [Ideal.mem_span_singleton']
  refine ⟨⟨_, hq⟩, Subtype.ext ?_⟩
  show Ψ (S.tCoordinate ^ n) / d * d = ((⟨Ψ S.tCoordinate, hTP⟩ : P) ^ n : P)
  rw [div_mul_cancel₀ _ hd0, map_pow]
  rfl

private theorem patch_membership_of_divisibility {D : S.PatchAtlas} (hG : D.IsAdmissible) (Ψ : S.AmbientFunctionField →ₐ[k] L) (X' : Subalgebra k L) {a : Fin D.numPatches}
    (j₀ : Fin (D.numFittingGenerators a)) (e₀ : Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a)) {E : Type u} [CommRing E] (ee : E →+* L)
    {II Jac NNN : Set E} {TE : E} {h' : ℕ}
    (hD0 : ∀ x ∈ D.blowupChart a, Ψ x ∈ SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex))
    (hTe : Ψ S.tCoordinate = ee TE) (hTJ : TE ^ h' ∈ Jac)
    (hI : SmoothRestriction.ChartFamilies.SupNormEqOnPoints (SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex))
      (hD0 _ (ChartSubalgebras.parameter_mem_base D a)) (insert (Ψ S.tCoordinate ^ S.innerBound) (ee '' II)) (pow_mem (hD0 _ (ChartSubalgebras.parameter_mem_base D a)) S.innerBound))
    (hJ : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ y : HahnArc k κ (SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex)) ⟨Ψ S.tCoordinate, hD0 _ (ChartSubalgebras.parameter_mem_base D a)⟩,
        supNorm y (Ideal.span {p : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex) | (p : L) ∈
            Set.range fun j => Ψ (D.fittingGenerator a j)} : Set _) =
          supNorm y (Ideal.span {p : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex) | (p : L) ∈ ee '' Jac} : Set _))
    (hN : ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
      ∀ y : HahnArc k κ (SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex)) ⟨Ψ S.tCoordinate, hD0 _ (ChartSubalgebras.parameter_mem_base D a)⟩,
        supNorm y (Ideal.span {p : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex) | (p : L) ∈
            Set.range fun e => Ψ (D.mixedGenerator a e)} : Set _) =
          supNorm y (Ideal.span {p : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex) | (p : L) ∈
            ee '' NNN ∪ (fun x => Ψ S.tCoordinate ^ S.M * x) '' (ee '' Jac)} : Set _))
    {n : ℕ} (hTJn : S.tCoordinate ^ n ∈ Desingularization.LogRegularModels.spanIn (D.blowupChart a) (D.fittingSet a))
    (hTNn : S.tCoordinate ^ n ∈ Desingularization.LogRegularModels.spanIn (D.blowupChart a) (D.weightedFittingSet a)) :
    ∃ (hTP : Ψ S.tCoordinate ∈ SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex))
      (hj₀ : Ψ (D.fittingGenerator a j₀) ∈ SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex))
      (hn₀ : Ψ (D.mixedGenerator a e₀) ∈ SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex)),
      SmoothRestriction.ChartFamilies.SupNormEqOnPoints (SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex)) hTP
        (insert (Ψ S.tCoordinate ^ S.innerBound) (ee '' II)) (pow_mem hTP S.innerBound) ∧
      SmoothRestriction.ChartFamilies.SupNormEqOnPoints (SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex)) hTP (ee '' Jac) hj₀ ∧
      SmoothRestriction.ChartFamilies.SupNormEqOnPoints (SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex)) hTP
        (ee '' NNN ∪ (fun x => Ψ S.tCoordinate ^ S.M * x) '' (ee '' Jac)) hn₀ ∧
      (∃ n : ℕ, (⟨_, hTP⟩ : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex)) ^ n ∈
        Ideal.span {p : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex) | (p : L) ∈ ee '' Jac}) ∧
      (∃ n : ℕ, (⟨_, hTP⟩ : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex)) ^ n ∈
        Ideal.span {p : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex) |
          (p : L) ∈ ee '' NNN ∪ (fun x => Ψ S.tCoordinate ^ S.M * x) '' (ee '' Jac)}) ∧
      (∃ n : ℕ, (⟨_, hTP⟩ : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex)) ^ n ∈
        Ideal.span {(⟨_, hj₀⟩ : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex))}) ∧
      (∃ n : ℕ, (⟨_, hTP⟩ : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex)) ^ n ∈
        Ideal.span {(⟨_, hn₀⟩ : SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex))}) := by
  have hΨ : ∀ {x : S.AmbientFunctionField}, x ≠ 0 → Ψ x ≠ 0 := fun hx => (map_ne_zero Ψ).mpr hx
  have hfit0 : D.fittingGenerator a j₀ ≠ 0 := by
    have h := hG.selected_ne_zero a (Sum.inr j₀)
    exact right_ne_zero_of_mul h
  have hTP := hD0 _ (ChartSubalgebras.parameter_mem_base D a)
  have hj₀ := hD0 _ (hG.fittingGenerator_mem a j₀)
  have hn₀ := hD0 _ (ChartSubalgebras.selected_mem_base D hG a e₀)
  have hdivJ : ∀ j, Ψ (D.fittingGenerator a j) / Ψ (D.fittingGenerator a j₀) ∈
      SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex) := fun j =>
    SmoothRestriction.ChartFamilies.ideal_generator_div_mem D hG Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex) j
  have hdivN : ∀ e, Ψ (D.mixedGenerator a e) / Ψ (D.mixedGenerator a e₀) ∈
      SmoothRestriction.ChartFamilies.chartSubalgebra D Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex) := fun e =>
    SmoothRestriction.ChartFamilies.selected_div_mem D hG Ψ X' (Sigma.mk a (j₀, e₀) : D.ChartIndex) e
  have hsJ := span_eq_singleton_of_divides _ (Set.range fun j => Ψ (D.fittingGenerator a j)) hj₀ ⟨j₀, rfl⟩
    (by rintro _ ⟨j, rfl⟩; exact hdivJ j) (hΨ hfit0)
  have hsN := span_eq_singleton_of_divides _ (Set.range fun e => Ψ (D.mixedGenerator a e)) hn₀ ⟨e₀, rfl⟩
    (by rintro _ ⟨e, rfl⟩; exact hdivN e) (hΨ (hG.selected_ne_zero a e₀))
  refine ⟨hTP, hj₀, hn₀, hI, norm_eq_of_span_eq hTP _ _ hj₀ hJ hsJ, norm_eq_of_span_eq hTP _ _ hn₀ hN hsN, ?_, ?_, ?_, ?_⟩
  · refine ⟨h', Ideal.subset_span ?_⟩
    refine ⟨TE ^ h', hTJ, ?_⟩
    show ee (TE ^ h') = (Ψ S.tCoordinate) ^ h'
    rw [map_pow, hTe]
  · refine ⟨S.M + h', Ideal.subset_span (Or.inr ⟨ee (TE ^ h'), ⟨TE ^ h', hTJ, rfl⟩, ?_⟩)⟩
    show Ψ S.tCoordinate ^ S.M * ee (TE ^ h') = (Ψ S.tCoordinate) ^ (S.M + h')
    rw [map_pow, ← hTe, pow_add]
  · exact parameter_pow_mem_span Ψ hD0 hTP (D.fittingSet a) hj₀ (hΨ hfit0)
      (by rintro _ ⟨j, rfl⟩; exact hdivJ j) hTJn
  · exact parameter_pow_mem_span Ψ hD0 hTP (D.weightedFittingSet a) hn₀ (hΨ (hG.selected_ne_zero a e₀))
      (by rintro _ ⟨e, rfl⟩; exact hdivN (Sum.inl e)) hTNn

end

end ChartComparisonAlgebra

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra algebraTubeChartAlgebra algebraFrameChartAlgebra

def GeneratorComparison (D : S.PatchAtlas) : Prop :=
  S.SmoothChartsExist → ∀ _hG : D.IsAdmissible, D.AllPatchesStandardOrTrivial → D.IsCovering →
  ∀ {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)},
    S.jetData.degree i = (a' + 1, 0) → S.jetData.degree j = (0, b' + 1) →
    ∀ (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords),
    (∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) →
    ∀ [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm) (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu))
      (a : Fin D.numPatches), S.IsDescentPatch D a →
    ∀ (R : Subalgebra k (S.FrameChartField TA g Jm)), (∀ e, S.tubeToFraction TA g Jm e ∈ R) →
      (∀ z, algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameVariable TA g Jm z) ∈ R) →
      (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm)
        (algebraMap (MvPolynomial S.FrameVariables (S.TubeChartAlgebra TA g Jm)) (S.FrameChartAlgebra TA g Jm) (S.frameDeterminant (S.TubeChartAlgebra TA g Jm))))⁻¹ ∈ R →
      (algebraMap (S.FrameChartAlgebra TA g Jm) (S.FrameChartField TA g Jm) (S.frameFactor TA g Jm))⁻¹ ∈ R →
      ∀ hD0 : (∀ x ∈ D.blowupChart a, S.coordinateFieldMap TA g Jm hu hinj x ∈ R),
      SmoothRestriction.ChartFamilies.SupNormEqOnPoints R (hD0 _ (ChartSubalgebras.parameter_mem_base D a))
          (insert (S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate ^ S.innerBound) (S.tubeToFraction TA g Jm '' (TA.embeddingData.vanishingIdeal S.innerBound : Set (S.TubeRing i j))))
          (pow_mem (hD0 _ (ChartSubalgebras.parameter_mem_base D a)) S.innerBound) ∧
      (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ y : HahnArc k κ R ⟨S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate, hD0 _ (ChartSubalgebras.parameter_mem_base D a)⟩,
          supNorm y (Ideal.span {p : R | (p : S.FrameChartField TA g Jm) ∈
              Set.range fun j => S.coordinateFieldMap TA g Jm hu hinj (D.fittingGenerator a j)} : Set R) =
            supNorm y (Ideal.span {p : R | (p : S.FrameChartField TA g Jm) ∈
              S.tubeToFraction TA g Jm '' (TA.embeddingData.jacobianIdeal S.tubeLevel : Set (S.TubeRing i j))} : Set R)) ∧
      (∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
        ∀ y : HahnArc k κ R ⟨S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate, hD0 _ (ChartSubalgebras.parameter_mem_base D a)⟩,
          supNorm y (Ideal.span {p : R | (p : S.FrameChartField TA g Jm) ∈
              Set.range fun e => S.coordinateFieldMap TA g Jm hu hinj (D.mixedGenerator a e)} : Set R) =
            supNorm y (Ideal.span {p : R | (p : S.FrameChartField TA g Jm) ∈
              S.tubeToFraction TA g Jm '' (TA.embeddingData.newtonIdeal S.tubeLevel : Set (S.TubeRing i j)) ∪
                (fun x => S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate ^ S.M * x) ''
                  (S.tubeToFraction TA g Jm '' (TA.embeddingData.jacobianIdeal S.tubeLevel : Set (S.TubeRing i j)))} : Set R))

section

variable {i j : Fin S.jetData.rank} {a' b' : ℕ} {h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)} {h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)}
  (TA : S.TubeChart i j h₁ h₂) (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords)

def ChartComparison.PsiParameterProperty [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm)
    (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) : Prop :=
  S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate = S.tubeToFraction TA g Jm TA.embeddingData.parameter

private theorem ChartComparison.psi_parameter_eq_chart [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm)
    (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) : S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate = S.tubeToFraction TA g Jm TA.embeddingData.parameter := by
  have e1 : S.coordinateFieldMap TA g Jm hu hinj S.tCoordinate = S.coordinatePolyMap TA g Jm hu (MvPolynomial.X (Sum.inr (Sum.inl ()))) := by
    unfold JetSetup.coordinateFieldMap JetSetup.tCoordinate JetSetup.ambientCoordinate
    exact IsFractionRing.liftAlgHom_apply _ _ |>.trans (IsFractionRing.lift_algebraMap _ _)
  rw [e1]
  simp only [JetSetup.coordinatePolyMap, JetSetup.coordinateImage.eq_def, MvPolynomial.aeval_X, Sum.elim_inr, Sum.elim_inl]
  rfl

theorem ChartComparison.psi_parameter_property [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm)
    (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) : ChartComparison.PsiParameterProperty S TA g Jm hu hinj := by
  exact ChartComparison.psi_parameter_eq_chart S TA g Jm hu hinj

variable {S} in
private theorem ChartComparison.patch_membership_of_generators {D : S.PatchAtlas} (hGen : S.GeneratorComparison D) (h62 : S.SmoothChartsExist) (hG : D.IsAdmissible)
    (hF : D.AllPatchesStandardOrTrivial) (hC : D.IsCovering) (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1))
    (hg : ∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) [IsDomain (S.FrameChartAlgebra TA g Jm)] (hu : S.FrameDenominatorIsUnit TA g Jm)
    (hinj : Function.Injective (S.coordinatePolyMap TA g Jm hu)) (a : Fin D.numPatches) (hPa : S.IsDescentPatch D a)
    (X' : Subalgebra k (S.FrameChartField TA g Jm)) (hX : S.SubchartProperties TA g Jm D a (S.coordinateFieldMap TA g Jm hu hinj) X')
    (j₀ : Fin (D.numFittingGenerators a)) (e₀ : Fin (D.numWeightedFittingGenerators a) ⊕ Fin (D.numFittingGenerators a)) :
    S.PatchMembership TA g Jm D (Sigma.mk a (j₀, e₀) : D.ChartIndex) (S.coordinateFieldMap TA g Jm hu hinj) X' := by
  obtain ⟨-, -, ⟨hXX, -⟩, hE, hZ, hDet, hFac⟩ := hX
  have hle := SmoothRestriction.ChartFamilies.le_chartSubalgebra D (S.coordinateFieldMap TA g Jm hu hinj) X' (Sigma.mk a (j₀, e₀) : D.ChartIndex)
  have hD0 := ChartComparisonAlgebra.map_descent_mem_patch hG (S.coordinateFieldMap TA g Jm hu hinj) hXX j₀ e₀
  obtain ⟨hI, hJ, hN⟩ := hGen h62 hG hF hC hi hj TA g Jm hg hu hinj a hPa
    (SmoothRestriction.ChartFamilies.chartSubalgebra D (S.coordinateFieldMap TA g Jm hu hinj) X' (Sigma.mk a (j₀, e₀) : D.ChartIndex))
    (fun e => hle (hE e)) (fun z => hle (hZ z)) (hle hDet) (hle hFac) hD0
  have hTJ : TA.embeddingData.parameter ^ (TA.fiberData.fittingExponent + 1) ∈ TA.embeddingData.jacobianIdeal S.tubeLevel := by
    unfold FormalTubes.EtaleCoordinateChart.jacobianIdeal
    exact Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)
  obtain ⟨h, hh, φ, 𝔞, 𝔟, b, hb, n, jj, nf, hstd⟩ := hPa
  obtain ⟨-, -, -, -, -, hfit, -, -, -, -, -, hspJ, hspN⟩ := hstd
  obtain ⟨hjj, hnf, -⟩ := hfit
  have key : ∀ I : Ideal (S.normalizedChart h 𝔞 b), S.normalizedChartParameter h 𝔞 b ^ n ∈ I →
      S.tCoordinate ^ n ∈ Desingularization.LogRegularModels.spanIn (D.blowupChart a) (blowupRingToField hh 𝔞 b hb '' (I : Set (S.normalizedChart h 𝔞 b))) := by
    intro I hI'
    refine Submodule.subset_span ⟨_, hI', ?_⟩
    rw [map_pow]
    congr 1
    show localizedRingToField hh b hb (algebraMap (S.DilatationPolynomialRing h) (S.ParameterAwayLocalization h b) (S.chartParameter h)) = S.tCoordinate
    rw [localizedRingToField_algebraMap, toField_parameter]
  have hTJn : S.tCoordinate ^ n ∈ Desingularization.LogRegularModels.spanIn (D.blowupChart a) (D.fittingSet a) := by
    rw [hspJ]; exact key jj hjj
  have hTNn : S.tCoordinate ^ n ∈ Desingularization.LogRegularModels.spanIn (D.blowupChart a) (D.weightedFittingSet a) := by
    rw [hspN]; exact key nf hnf
  exact ChartComparisonAlgebra.patch_membership_of_divisibility hG (S.coordinateFieldMap TA g Jm hu hinj) X' j₀ e₀ (S.tubeToFraction TA g Jm)
    hD0 (ChartComparison.psi_parameter_eq_chart S TA g Jm hu hinj) hTJ hI hJ hN hTJn hTNn

end

variable {S} in
theorem chart_subalgebra_comparison {D : S.PatchAtlas} (hGen : S.GeneratorComparison D) : S.ChartSubalgebraComparison D := by
  unfold JetSetup.ChartSubalgebraComparison JetSetup.SubalgebraComparisonAt
  intro h62 hG hF hC i j a' b' h₁ h₂ hi hj TA g Jm hg _ hu hinj a hPa w _ _ _ _ X' hX _ j₀ e₀
  exact ChartComparison.patch_membership_of_generators TA g Jm hGen h62 hG hF hC hi hj hg hu hinj a hPa X' hX j₀ e₀

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
