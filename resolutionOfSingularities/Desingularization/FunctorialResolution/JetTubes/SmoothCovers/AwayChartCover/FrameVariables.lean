import Desingularization.FunctorialResolution.JetTubes.JetSetup.NormalizedCharts
import Desingularization.FunctorialResolution.JetTubes.JetSetup.TubeChart.TubeCovers
import Desingularization.FunctorialResolution.JetTubes.JetSetup.BlowupChartsAndJetPoints
import Desingularization.LogResolution.PresentationChains.PresentationFamiliesSupplement
import Desingularization.StatementDefinitionsSupplement
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

universe u

namespace Desingularization.FunctorialResolution.JetTubes

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidQuotient Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.FormalTubes Desingularization.FunctorialResolution

noncomputable section

namespace SmoothCovers

def awayPointExtension {k B : Type u} [Field k] [CommRing B] [Algebra k B] {κ : Type u} [Field κ] [Algebra k κ] {s : B}
    (ξ : B →ₐ[k] HahnRing κ) (hs : IsUnit (ξ s)) : Localization.Away s →ₐ[k] HahnRing κ :=
  { IsLocalization.Away.lift s (g := (ξ : B →+* HahnRing κ)) hs with
    commutes' := fun c => by
      show IsLocalization.Away.lift s hs (algebraMap k (Localization.Away s) c) = algebraMap k (HahnRing κ) c
      rw [IsScalarTower.algebraMap_apply k B (Localization.Away s)]
      unfold IsLocalization.Away.lift
      rw [IsLocalization.lift_eq]
      exact ξ.commutes c }

structure AwayChartCover {k KY : Type u} [Field k] [Field KY] [Algebra k KY] {ι V : Type} (Ach : ι → Subalgebra k KY)
    (co : V → KY) (hco : ∀ i v, co v ∈ Ach i) (vT : V) (B : Type u) [CommRing B] [Algebra k B] (T : B) where
  size : ℕ
  denominator : Fin size → B
  chartIndex : Fin size → ι
  chartMap : ∀ m, Ach (chartIndex m) →ₐ[k] Localization.Away (denominator m)
  span_eq_top : Ideal.span (Set.range denominator) ⊔ Ideal.span {T} = ⊤
  chartMap_parameter : ∀ m, chartMap m ⟨co vT, hco (chartIndex m) vT⟩ = algebraMap B (Localization.Away (denominator m)) T
  smooth : ∀ m, letI := (chartMap m).toRingHom.toAlgebra; Algebra.Smooth (Ach (chartIndex m)) (Localization.Away (denominator m))
  agree : ∀ (κ : Type u) [Field κ] [Algebra k κ] (ξ : B →ₐ[k] HahnRing κ), 0 < hahnNorm (ξ T) → hahnNorm (ξ T) < 1 →
    ∀ (m m' : Fin size) (hm : IsUnit (ξ (denominator m))) (hm' : IsUnit (ξ (denominator m'))) (v : V),
      awayPointExtension ξ hm (chartMap m ⟨co v, hco (chartIndex m) v⟩) = awayPointExtension ξ hm' (chartMap m' ⟨co v, hco (chartIndex m') v⟩)

end SmoothCovers

namespace JetSetup

variable {k : Type u} [Field k] {A K : Type u} [CommRing A] [Algebra k A] [CommRing K] [Algebra A K]
  {Q : BigradedData A K} {q m : ℕ} [IsDomain (powerSubalgebra k Q.baseIdeal q)] (S : JetSetup k A K Q q m)

attribute [local instance] chartAlgebra tubeRingAlgebra

abbrev FrameVariables : Type := (Fin S.jetData.rank × Fin S.jetData.rank) ⊕ Unit ⊕ Fin S.L

def frameDeterminant (R : Type u) [CommRing R] : MvPolynomial S.FrameVariables R :=
  (Matrix.of fun i j : Fin S.jetData.rank => (MvPolynomial.X (Sum.inl (i, j)) : MvPolynomial S.FrameVariables R)).det *
    MvPolynomial.X (Sum.inr (Sum.inl ()))

def frameParameterValue {Λ : Type u} [CommRing Λ] [Algebra k Λ] (ξ : S.ParameterRing →ₐ[k] Λ) : Λ :=
  ξ (S.ofFraction (algebraMap (MvPolynomial (Option (Fin S.jetData.rank × Fin S.jetData.rank)) (powerSubalgebra k Q.baseIdeal q))
    (MatrixCoordinateLocalization (powerSubalgebra k Q.baseIdeal q) S.jetData.rank S.f) (MvPolynomial.X none)))

def EquivariantResolvingIdeal {ι Λ : Type} (gY : Desingularization.FunctorialResolution.VectorExtensionGroup.LinearRepresentationData k S.jetData.rank (S.L + S.jetData.rank))
    (aY : S.AmbientFunctionField →ₐ[k] Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2))
    (Ach : ι → Subalgebra k S.AmbientFunctionField) (ci cj : Λ → ι) (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)
    (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) : Prop :=
  F.IsAdmissibleIdeal F.X J ∧ (∀ R ∈ F.X, Desingularization.LogRegularModels.integralClosureIdeal R (J R) = J R) ∧
  (∀ w, ∀ f ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach (cj w)),
    aY f ∈ Desingularization.LogRegularModels.spanIn (Desingularization.FunctorialResolution.VectorExtensionGroup.localizedCoordinateRing S.jetData.rank (S.L + S.jetData.rank) (Ach (ci w)) (hh w))
      (algebraMap S.AmbientFunctionField (Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) '' Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach (ci w)))) ∧
  ∀ R ∈ Desingularization.LogRegularModels.normalizedBlowup F.X J, Desingularization.LogRegularModels.IsRegularWithNormalCrossings (Desingularization.LogRegularModels.pullback F.X F.π) R

def TubeChartsMapSmoothly (T6 : S.TubeCover) {ι : Type} (Ach : ι → Subalgebra k S.AmbientFunctionField) (hco : ∀ i v, S.ambientCoordinate v ∈ Ach i) : Prop :=
  (∀ (i j : Fin S.jetData.rank) (a' b' : ℕ) (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1))
        (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)),
        let TA := T6.chart i j a' b' hi hj h₁ h₂
        ∀ (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords), (∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) →
          let B₁ := TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm
          letI : Algebra k B₁ := ((algebraMap (S.TubeRing i j) B₁).comp (algebraMap k (S.TubeRing i j))).toAlgebra
          letI : Algebra k (Localization.Away (S.frameDeterminant B₁)) :=
            ((algebraMap (MvPolynomial S.FrameVariables B₁) (Localization.Away (S.frameDeterminant B₁))).comp
              (MvPolynomial.C.comp (algebraMap k B₁))).toAlgebra
          let toB2 : S.TubeRing i j →+* Localization.Away (S.frameDeterminant B₁) :=
            (algebraMap (MvPolynomial S.FrameVariables B₁) (Localization.Away (S.frameDeterminant B₁))).comp
              (MvPolynomial.C.comp (algebraMap (S.TubeRing i j) B₁))
          let vZ : S.FrameVariables → Localization.Away (S.frameDeterminant B₁) := fun z =>
            algebraMap (MvPolynomial S.FrameVariables B₁) (Localization.Away (S.frameDeterminant B₁)) (MvPolynomial.X z)
          Nontrivial (Localization.Away (S.frameDeterminant B₁)) →
          IsDomain (Localization.Away (S.frameDeterminant B₁)) ∧ IsIntegrallyClosed (Localization.Away (S.frameDeterminant B₁)) ∧
          toB2 TA.embeddingData.parameter ≠ 0 ∧
          ∃ C : SmoothCovers.AwayChartCover Ach S.ambientCoordinate hco (Sum.inr (Sum.inl ())) (Localization.Away (S.frameDeterminant B₁)) (toB2 TA.embeddingData.parameter),
            ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
              ∀ (ξ : Localization.Away (S.frameDeterminant B₁) →ₐ[k] HahnRing κ), 0 < hahnNorm (ξ (toB2 TA.embeddingData.parameter)) →
                hahnNorm (ξ (toB2 TA.embeddingData.parameter)) < 1 →
                ∀ ξ₁ : S.ParameterRing →ₐ[k] HahnRing κ,
                  (∀ c : powerSubalgebra k Q.baseIdeal q, S.baseMap ξ₁ c =
                    ξ (toB2 (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)))) →
                  (∀ i' j', S.groupMatrix ξ₁ i' j' = ξ (vZ (Sum.inl (i', j')))) →
                  S.frameParameterValue ξ₁ = ξ (vZ (Sum.inr (Sum.inl ()))) →
                  (∀ l, S.aValues ξ₁ l = ξ (vZ (Sum.inr (Sum.inr l)))) →
                  S.tValue ξ₁ = ξ (toB2 TA.embeddingData.parameter) →
                  S.xValues ξ₁ = Matrix.vecMul
                    (fun l => ξ (toB2 (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l)))))
                    (S.groupMatrix ξ₁) →
                  ∀ (m' : Fin C.size) (hm : IsUnit (ξ (C.denominator m'))) v, SmoothCovers.awayPointExtension ξ hm (C.chartMap m' ⟨_, hco _ v⟩) = S.pointValues ξ₁ v)

def EquivariantResolutionData (T6 : S.TubeCover) (gY : Desingularization.FunctorialResolution.VectorExtensionGroup.LinearRepresentationData k S.jetData.rank (S.L + S.jetData.rank))
    (aY : S.AmbientFunctionField →ₐ[k] Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) : Prop :=
  ∃ (F : Desingularization.LogRegularModels.TorusInvariantPair k S.AmbientFunctionField (S.jetData.rank + 2)) (ι : Type) (_ : Fintype ι) (Ach : ι → Subalgebra k S.AmbientFunctionField)
    (Λ : Type) (_ : Fintype Λ) (ci cj : Λ → ι) (hh : Λ → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField),
    Desingularization.FunctorialResolution.VectorExtensionGroup.IsRationalAction gY aY ∧ Desingularization.FunctorialResolution.VectorExtensionGroup.IsChartCover aY Ach ci cj hh ∧
    (∀ i, ∃ w, ci w = i ∧ cj w = i ∧ ∃ (Sx : Finset (Desingularization.FunctorialResolution.VectorExtensionGroup.Coordinate S.jetData.rank (S.L + S.jetData.rank)))
      (cx : Desingularization.FunctorialResolution.VectorExtensionGroup.Coordinate S.jetData.rank (S.L + S.jetData.rank) → Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField),
      (∀ x, cx x ∈ Desingularization.FunctorialResolution.VectorExtensionGroup.coordinateRing S.jetData.rank (S.L + S.jetData.rank) (Ach i)) ∧
      hh w = 1 + ∑ x ∈ Sx, (algebraMap (MvPolynomial (Desingularization.FunctorialResolution.VectorExtensionGroup.Coordinate S.jetData.rank (S.L + S.jetData.rank)) S.AmbientFunctionField)
        (Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)
        (MvPolynomial.X x - MvPolynomial.C (Desingularization.FunctorialResolution.VectorExtensionGroup.identityValue x))) * cx x) ∧
    (∀ i, Desingularization.LogRegularModels.IsAffineChart (Ach i) ∧ F.G.IsInvariant (Ach i) ∧ Desingularization.LogRegularModels.spec (Ach i) ⊆ F.X) ∧
    (∀ R ∈ F.X, ∃ i, R ∈ Desingularization.LogRegularModels.spec (Ach i)) ∧
    (∀ l f, f ∈ F.G.pc l ↔ Desingularization.FunctorialResolution.VectorExtensionGroup.IsWeightVector aY l f) ∧
    (∀ R, F.π R = Desingularization.LogRegularModels.spanIn R {S.ambientCoordinate (Sum.inr (Sum.inl ()))}) ∧ S.ambientCoordinate (Sum.inr (Sum.inl ())) ≠ 0 ∧
    (∀ R ∈ F.X, S.ambientCoordinate (Sum.inr (Sum.inl ())) ∈ R) ∧
    aY (S.ambientCoordinate (Sum.inr (Sum.inl ()))) = algebraMap S.AmbientFunctionField (Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField)
      (S.ambientCoordinate (Sum.inr (Sum.inl ()))) *
      algebraMap (MvPolynomial (Desingularization.FunctorialResolution.VectorExtensionGroup.Coordinate S.jetData.rank (S.L + S.jetData.rank)) S.AmbientFunctionField)
        (Desingularization.FunctorialResolution.VectorExtensionGroup.FunctionField S.jetData.rank (S.L + S.jetData.rank) S.AmbientFunctionField) (MvPolynomial.X Desingularization.FunctorialResolution.VectorExtensionGroup.Coordinate.firstTorus) ∧
    (∀ i v, S.ambientCoordinate v ∈ Ach i) ∧
    (∀ R ∈ F.X, (S.ambientCoordinate (Sum.inr (Sum.inl ())))⁻¹ ∈ R → ∃ (B : Subalgebra k S.AmbientFunctionField), B = Algebra.adjoin k
        (Set.range S.ambientCoordinate ∪ {(S.ambientCoordinate (Sum.inr (Sum.inl ())))⁻¹}) ∧ R ∈ Desingularization.LogRegularModels.spec B) ∧
    (∀ R : Subalgebra k S.AmbientFunctionField, (∃ (B : Subalgebra k S.AmbientFunctionField), B = Algebra.adjoin k
        (Set.range S.ambientCoordinate ∪ {(S.ambientCoordinate (Sum.inr (Sum.inl ())))⁻¹}) ∧ R ∈ Desingularization.LogRegularModels.spec B) → R ∈ F.X) ∧
    (∀ hco : ∀ i v, S.ambientCoordinate v ∈ Ach i, S.TubeChartsMapSmoothly T6 Ach hco) ∧
    ∀ (J : Desingularization.LogRegularModels.IdealSheaf k S.AmbientFunctionField) (k₀ : ℕ), S.EquivariantResolvingIdeal gY aY F Ach ci cj hh J →
      (∀ R ∈ F.X, S.ambientCoordinate (Sum.inr (Sum.inl ())) ^ k₀ ∈ J R) →
      ∃ d : ℕ, 1 ≤ d ∧
      (∀ (i j : Fin S.jetData.rank) (a' b' : ℕ) (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1))
        (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)),
        let TA := T6.chart i j a' b' hi hj h₁ h₂
        ∀ (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords), (∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) →
          let B₁ := TA.embeddingData.ambientChartAt S.tubeLevel S.innerBound S.M g Jm
          letI : Algebra k B₁ := ((algebraMap (S.TubeRing i j) B₁).comp (algebraMap k (S.TubeRing i j))).toAlgebra
          letI : Algebra k (Localization.Away (S.frameDeterminant B₁)) :=
            ((algebraMap (MvPolynomial S.FrameVariables B₁) (Localization.Away (S.frameDeterminant B₁))).comp
              (MvPolynomial.C.comp (algebraMap k B₁))).toAlgebra
          let toB2 : S.TubeRing i j →+* Localization.Away (S.frameDeterminant B₁) :=
            (algebraMap (MvPolynomial S.FrameVariables B₁) (Localization.Away (S.frameDeterminant B₁))).comp
              (MvPolynomial.C.comp (algebraMap (S.TubeRing i j) B₁))
          let vZ : S.FrameVariables → Localization.Away (S.frameDeterminant B₁) := fun z =>
            algebraMap (MvPolynomial S.FrameVariables B₁) (Localization.Away (S.frameDeterminant B₁)) (MvPolynomial.X z)
          ∃ JB : Ideal (Localization.Away (S.frameDeterminant B₁)),
            toB2 TA.embeddingData.parameter ^ (k₀ * d) ∈ JB ∧ RegularOverParameter JB (toB2 TA.embeddingData.parameter) ∧
            ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
              ∀ (ξ : Localization.Away (S.frameDeterminant B₁) →ₐ[k] HahnRing κ), 0 < hahnNorm (ξ (toB2 TA.embeddingData.parameter)) →
                hahnNorm (ξ (toB2 TA.embeddingData.parameter)) < 1 →
                ∀ ξ₁ : S.ParameterRing →ₐ[k] HahnRing κ,
                  (∀ c : powerSubalgebra k Q.baseIdeal q, S.baseMap ξ₁ c =
                    ξ (toB2 (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.C c)))) →
                  (∀ i' j', S.groupMatrix ξ₁ i' j' = ξ (vZ (Sum.inl (i', j')))) →
                  S.frameParameterValue ξ₁ = ξ (vZ (Sum.inr (Sum.inl ()))) →
                  (∀ l, S.aValues ξ₁ l = ξ (vZ (Sum.inr (Sum.inr l)))) →
                  S.tValue ξ₁ = ξ (toB2 TA.embeddingData.parameter) →
                  S.xValues ξ₁ = Matrix.vecMul
                    (fun l => ξ (toB2 (algebraMap (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.ChartPolynomialRing k Q.baseIdeal q S.jetData.rank) (S.TubeRing i j) (MvPolynomial.X (some l)))))
                    (S.groupMatrix ξ₁) →
                  ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ),
                    (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀), y ⟨_, hv⟩ = S.pointValues ξ₁ v) ∧
                    setNorm ξ (↑JB : Set (Localization.Away (S.frameDeterminant B₁))) =
                      setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d) ∧
      (∀ (i j : Fin S.jetData.rank) (a' b' : ℕ) (hi : S.jetData.degree i = (a' + 1, 0)) (hj : S.jetData.degree j = (0, b' + 1))
        (h₁ : S.jetElements i ∈ Q.piece (a' + 1, 0)) (h₂ : S.jetElements j ∈ Q.piece (0, b' + 1)),
        let TA := T6.chart i j a' b' hi hj h₁ h₂
        ∀ (g : Fin TA.embeddingData.codim → S.TubeRing i j) (Jm : Fin TA.embeddingData.codim ↪ Fin TA.embeddingData.numCoords), (∀ ι', g ι' ∈ TA.embeddingData.vanishingIdeal S.tubeLevel) →
          let A₁ := TA.embeddingData.fittingChartAt g Jm
          letI : Algebra k A₁ := ((algebraMap (Q.Chart h₁ h₂) A₁).comp (algebraMap k (Q.Chart h₁ h₂))).toAlgebra
          ∃ JS : Ideal A₁, (algebraMap (Q.Chart h₁ h₂) A₁ TA.fiberData.parameter) ^ (k₀ * d) ∈ JS ∧
            ∀ (κ : Type u) [Field κ] [Algebra k κ], IsAlgClosed κ →
              ∀ (η : A₁ →ₐ[k] HahnRing κ), 0 < hahnNorm (η (algebraMap (Q.Chart h₁ h₂) A₁ TA.fiberData.parameter)) →
                hahnNorm (η (algebraMap (Q.Chart h₁ h₂) A₁ TA.fiberData.parameter)) < 1 →
                ∀ P : Q.FibrePoint (HahnRing κ),
                  (∀ s : Q.bigradedAlgebra, P.eval s = η (algebraMap (Q.Chart h₁ h₂) A₁ (algebraMap Q.bigradedAlgebra (Q.Chart h₁ h₂) s))) →
                  ∃ (i₀ : ι) (y : Ach i₀ →ₐ[k] HahnRing κ),
                    (∀ v (hv : S.ambientCoordinate v ∈ Ach i₀),
                      y ⟨_, hv⟩ = S.basePointCoordinates P (η (algebraMap (Q.Chart h₁ h₂) A₁ TA.fiberData.parameter)) v) ∧
                    setNorm η (↑JS : Set A₁) = setNorm y {a : Ach i₀ | (a : S.AmbientFunctionField) ∈ Desingularization.FunctorialResolution.EquivariantResolution.globalSections J (Ach i₀)} ^ d)

end JetSetup

end

end Desingularization.FunctorialResolution.JetTubes
