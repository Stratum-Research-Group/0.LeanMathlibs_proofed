import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.StrictNormalCrossingsCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.ProjectiveChartNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.SpecAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupCenters.CoherentPullbackAlong
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.FrameLogResolution.KrullDimQuotientSingleton
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.CohenPowerSeriesBase
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.LocalToGlobalLogResolution.MixedCharLogResolution.NormalizedBlowupChartAxioms.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.LogResolutionOverDedekind.ToricAdicCharts.ToricAdicChartProperties
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialDegreeIdeal Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.NormalizedBlowupImagePoint Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing IsLocalRing
  Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring

universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence

variable (p : Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.CohenPowerSeriesBase.{u}) [Fact (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.ToricAdicCharts.HasToricAdicChartProperties (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing p))]

def TraceBoundaryRadicalEqProdEquations : Prop :=
  ∀ (K : Type u) [Field K] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] [FaithfulSMul (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K] (F : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K 0),
  IsAdmissibleFrame p true F →
  ∀ {m : ℕ} (D : Fin (m + 1) → Set (Subalgebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K)), Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.IsDivisorData F D → IsFiberSaturated F D →
  ∀ W : PointSpace (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) K, F.IsBlowupModel W → ∀ O ∈ D 0,
  ∀ (KH : Type u) [Field KH] [Algebra (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] [TrivialAlgebraCondition (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH] (ρ : O →ₐ[Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p] KH),
    IsResidueMap O ρ → ∀ FH : EquivariantBoundaryVariety (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) KH 0, IsComponentFrame F W O ρ FH →
    ∀ R ∈ F.X, (1 : K) ∈ F.π R → ∀ hRO : R ≤ O,
    ∀ (C : LogCoordinates R (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors F.π D R)) (hC : IsPositiveOrthant C) (i₀ : Fin C.r),
    (∀ f : R, (f : K) ∈ nonUnitsIn O ↔ f ∈ Ideal.span {(⟨C.boundaryEquation i₀, boundaryEquation_mem C hC i₀⟩ : R)}) →
    ∀ (t : ℕ) (e : Fin t ≃ {j // j ≠ i₀}),
    radicalIn (residueSubalgebra O ρ R) (Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.LogRegularity.boundaryIdealWithDivisors FH.π (traceDivisors F D O ρ) (residueSubalgebra O ρ R)) =
      radicalIn (residueSubalgebra O ρ R) {∏ l, ρ ⟨C.boundaryEquation (e l), hRO (boundaryEquation_mem C hC (e l))⟩}

theorem traceBoundaryIsSncOffBoundary_of_radicalEqProdEquations (hRad : TraceBoundaryRadicalEqProdEquations.{u} p) : TraceBoundaryIsSncOffBoundary.{u} p := by
  intro K _ _ _ F hF m D hD hS W hW O hO KH _ _ _ ρ hρ FH hH R hRX hR1 hRO
  have hb : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SpecAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.specAxioms p
  have hv : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalVarietyAxioms (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.varietyProperties p
  have hnf : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.NormalizationIsFiniteChart (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.{u} p) := Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.normalizationIsFiniteChart p
  obtain ⟨hOX, hODVR, hO1⟩ := (hD.1 0).2 O hO
  obtain ⟨hWv, -, -, -, -, hiff⟩ := (Desingularization.LogResolution.ExistenceOfResolution.ComponentLogResolution.MixedCharacteristic.PowerSeriesBaseRing.NormalizedBlowupProperties.blowupModelProperties p).var (K := K) hW
  have hOW : O ∈ W := ((hiff O).2 ⟨hOX, hO1⟩).1
  have hRW : R ∈ W := ((hiff R).2 ⟨hRX, hR1⟩).1
  obtain ⟨hreg, hn⟩ := residueImageRegularNormalOffBoundary p K F hF D hD hS O hO KH ρ hρ R hRX hR1 hRO
  have hSl : IsLocalSubalgebra (residueSubalgebra O ρ R) := (hb.loc_iff).2 hreg.toIsLocalRing
  obtain ⟨A₁, hA₁, hA₁W, hA₁O, hSA₁⟩ := residueSubalgebra_mem_normalizedClosure hb hv hρ.2 hWv hRW hRO hSl hn
  have hSpt : IsChartPoint (residueSubalgebra O ρ R) :=
    ⟨_, (Normalization.isNormalAffineChart_normalization_imagePoint hb hv hnf hρ.2 hρ.1 hWv hOW hA₁ hA₁W hA₁O).1, hSA₁⟩
  obtain ⟨A, hA, hRA, hAX⟩ := hv.pt F.var hRX
  have hpt : IsChartPoint R := ⟨A, hA, hRA⟩
  have hRloc : IsLocalRing R := isLocalRing_of_isChartPoint hpt
  have : IsNoetherianRing R := isNoetherianRing_of_isChartPoint hpt
  have hRl : IsLocalSubalgebra R := (hb.loc_iff).2 hRloc
  have hAR : A ≤ R := RadiusTorsor.le_of_mem_spec hRA
  have hOA : O ∈ spec A := hv.chart_mem F.var hAX hOX (hAR.trans hRO)
  have hOR : O ∈ spec R := hb.mid hOA hAR hRO
  have hloc : IsLocalizationOf R O := ((hb.spec_iff).1 hOR).2
  have hOl : IsLocalSubalgebra O := ((hb.spec_iff).1 hOR).1
  obtain ⟨⟨C, hC⟩, -⟩ := hD.2 R hRX hR1
  obtain ⟨i₀, hi₀, hk⟩ := exists_nonUnitsIn_iff_mem_span_boundaryEquation C hC hRO hloc hODVR.1 (spanIn_boundaryIdealWithDivisors_subset_nonUnitsIn p F D hRX hO hRO hOl)
  have hx := boundaryEquation_mem C hC
  let t := Fintype.card {j // j ≠ i₀}
  let e : Fin t ≃ {j // j ≠ i₀} := (Fintype.equivFin _).symm
  let xb : Fin t → KH := fun l => ρ ⟨C.boundaryEquation (e l), hRO (hx (e l))⟩
  let yb : Fin C.c → KH := fun l => ρ ⟨C.y l, hRO (C.yR l)⟩
  have hxR : ∀ l, xb l ∈ residueSubalgebra O ρ R := fun l => ⟨⟨_, hRO (hx (e l))⟩, hx (e l), rfl⟩
  have hyR : ∀ l, yb l ∈ residueSubalgebra O ρ R := fun l => ⟨⟨_, hRO (C.yR l)⟩, C.yR l, rfl⟩
  have hx0 : ∀ l, xb l ≠ 0 := by
    intro l h0
    have hnU : C.boundaryEquation (e l) ∈ nonUnitsIn O := ⟨hRO (hx _), (hρ.2 _).1 h0⟩
    have hmem := (hk ⟨C.boundaryEquation (e l), hx (e l)⟩).1 hnU
    have hnot := notMem_span_image_comp_inl (maximalIdealGenerators C hx) (maximalIdealGenerators_mem_maximalIdeal C hC) (span_maximalIdealGenerators C hC) C.dim (S := {i₀}) (i := (e l).1)
      (by simpa using (e l).2)
    rw [Set.image_singleton] at hnot
    exact hnot hmem
  have hmax : nonUnitsIn (residueSubalgebra O ρ R) = spanIn (residueSubalgebra O ρ R) (Set.range xb ∪ Set.range yb) := by
    rw [nonUnitsIn_residueSubalgebra_eq_spanIn hb hρ.2 hRO hRl hSl (maximalIdealGenerators C hx) (span_maximalIdealGenerators C hC)]
    apply le_antisymm
    · apply Submodule.span_le.2
      rintro _ ⟨k, rfl⟩
      rcases k with j | j
      · by_cases hj : j = i₀
        · subst hj
          have h0 : ρ ⟨C.boundaryEquation j, hRO (hx j)⟩ = 0 := (hρ.2 _).2 hi₀.2
          show ρ ⟨C.boundaryEquation j, _⟩ ∈ _
          rw [h0]; exact Submodule.zero_mem _
        · refine Submodule.subset_span (Or.inl ⟨e.symm ⟨j, hj⟩, ?_⟩)
          show ρ ⟨C.boundaryEquation (e (e.symm ⟨j, hj⟩)), _⟩ = ρ ⟨C.boundaryEquation j, _⟩
          simp
      · exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    · apply Submodule.span_le.2
      rintro _ (⟨l, rfl⟩ | ⟨l, rfl⟩)
      · exact Submodule.subset_span ⟨Sum.inl (e l), rfl⟩
      · exact Submodule.subset_span ⟨Sum.inr l, rfl⟩
  set φ : R →+* residueSubalgebra O ρ R := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring.residueMapOnSubring ρ hRO with hφ
  have hker : RingHom.ker φ = Ideal.span {(⟨C.boundaryEquation i₀, hx i₀⟩ : R)} := by
    ext f
    rw [RingHom.mem_ker]
    constructor
    · intro h0
      have h0' : ρ ⟨f, hRO f.2⟩ = 0 := by
        have := congrArg Subtype.val h0
        rw [Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring.coe_residueMapOnSubring_apply] at this; exact this
      exact (hk f).1 ⟨hRO f.2, (hρ.2 _).1 h0'⟩
    · intro hf
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hf
      apply Subtype.ext
      rw [Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring.coe_residueMapOnSubring_apply]
      show ρ ⟨(c : K) * C.boundaryEquation i₀, _⟩ = 0
      have e2 : (⟨(c : K) * C.boundaryEquation i₀, hRO (c * ⟨C.boundaryEquation i₀, hx i₀⟩).2⟩ : O) = ⟨c, hRO c.2⟩ * ⟨C.boundaryEquation i₀, hRO (hx i₀)⟩ := rfl
      rw [e2, map_mul, (hρ.2 ⟨C.boundaryEquation i₀, hRO (hx i₀)⟩).2 hi₀.2, mul_zero]
  have hsurj : Function.Surjective φ := by
    rintro ⟨z, hz⟩
    obtain ⟨x, hxR', rfl⟩ := Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring.mem_residueSubalgebra.1 hz
    exact ⟨⟨x, hxR'⟩, Subtype.ext (by rw [Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.ResidueMapOnSubring.coe_residueMapOnSubring_apply])⟩
  have eq : (R ⧸ Ideal.span {(⟨C.boundaryEquation i₀, hx i₀⟩ : R)}) ≃+* residueSubalgebra O ρ R :=
    (Ideal.quotEquivOfEq hker.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  have hcard : t + 1 = C.r := by
    have h1 : t = C.r - 1 := by
      show Fintype.card {j // j ≠ i₀} = C.r - 1
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    have h2 : 0 < C.r := i₀.pos
    omega
  have hdimR : ringKrullDim R = (((t + C.c) + 1 : ℕ) : WithBot ℕ∞) := by
    rw [C.dim]; congr 1; omega
  have hxm : (⟨C.boundaryEquation i₀, hx i₀⟩ : R) ∈ maximalIdeal R := maximalIdealGenerators_mem_maximalIdeal C hC (Sum.inl i₀)
  have hx0' : (⟨C.boundaryEquation i₀, hx i₀⟩ : R) ≠ 0 := fun h => Units.ne_zero (C.e i₀) (congrArg Subtype.val h)
  have hdim : ringKrullDim (residueSubalgebra O ρ R) = ((t + C.c : ℕ) : WithBot ℕ∞) := by
    rw [← ringKrullDim_eq_of_ringEquiv eq]
    exact ringKrullDim_quotient_span_singleton_of_eq_succ hxm hx0' hdimR
  exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupHypotheses.SncGenerators.isSncAt_of_span_eq_nonUnitsIn hSpt xb yb hxR hyR hx0 hmax hdim
    (hRad K F hF D hD hS W hW O hO KH ρ hρ FH hH R hRX hR1 hRO C hC i₀ hk t e)

end Desingularization.LogResolution.ExistenceOfResolution.AdmissibleModification.BoundedMonomialCoordinates.HypersurfaceFrameExistence
