import Foliation.AllRanks.Local.Slicing.VectorFieldTransportFormulaProof
import Foliation.AllRanks.Local.Slicing.LogDerivationCompletionExtension

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing Curves.Local.Derivations Statement.RationalCharts Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def FieldTransportExists : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (Q : SliceLiftChoices P), Q.IsAdmissible n ρ →
  ∀ (xf xg : Fin Q.sliceChart.r → E) (tf tg : Fin Q.sliceChart.d → E) (al' : Fin Q.sliceChart.c → Fin D.numBoundary → ℤ) (yf yg : Fin Q.sliceChart.c → E)
    (fl gl : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E), Q.LiftsValid xf xg tf tg al' yf yg fl gl →
  ∃ D0 : ℕ, ∀ N m : ℕ, D0 ≤ m → m ≤ N + 1 →
  ∀ (xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField) (ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField) (yt atF : Fin Q.sliceChart.c → Q.ExtendedFractionField) (newF : Q.LiftedChartVars → Q.ExtendedFractionField),
    Q.IsLiftedParameters N m xf xg tf tg al' yf yg fl gl xt xtt ttF yt atF newF →
  ∀ (κ' : IntermediateField k E) (R'E : Subalgebra k E) (ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart) (yv : Q.LiftedChartVars → R'E)
    (tE : Fin Q.sliceChart.d → R'E), Q.IsLiftedChart newF ttF κ' R'E ι yv tE →
    ∀ θ ∈ P.chartFoliationLogDerivations, ∃ θb : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField, Q.IsMeromorphicContinuous θb ∧ ∀ z : R'E, Q.IsLiftedChartFractionImage ι (θ z) (θb (ι z))

def RestrictedFieldTransportExists : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (Q : SliceLiftChoices P), Q.IsAdmissible n ρ →
  ∀ θs ∈ P.sliceTangentDerivations, ∀ δ : Derivation k Q.sliceAmbient Q.sliceAmbient, P.RestrictsToSlice Q.sliceMap θs δ →
    ∃ Ybu : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField, Q.IsMeromorphicContinuous Ybu ∧ Ybu (Q.βb Q.completedSliceElement) = 0 ∧
      ∀ (z : Q.sliceChart.R) (x : Q.ExtendedFractionField), Q.IsSliceFractionImage (Q.galoisTwist (δ (Q.galoisTwist.symm z))) x → Ybu (Q.completionInclusion (Q.sliceCompletionMap z)) = x

set_option synthInstance.maxHeartbeats 150000 in
def FieldTransportFormula : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (Q : SliceLiftChoices P), Q.IsAdmissible n ρ →
  ∀ (xf xg : Fin Q.sliceChart.r → E) (tf tg : Fin Q.sliceChart.d → E) (al' : Fin Q.sliceChart.c → Fin D.numBoundary → ℤ) (yf yg : Fin Q.sliceChart.c → E)
    (fl gl : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E), Q.LiftsValid xf xg tf tg al' yf yg fl gl →
  ∃ D0 : ℕ, ∀ N m : ℕ, D0 ≤ m → m ≤ N + 1 →
  ∀ (xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField) (ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField) (yt atF : Fin Q.sliceChart.c → Q.ExtendedFractionField) (newF : Q.LiftedChartVars → Q.ExtendedFractionField),
    Q.IsLiftedParameters N m xf xg tf tg al' yf yg fl gl xt xtt ttF yt atF newF →
  ∀ (κ' : IntermediateField k E) (R'E : Subalgebra k E) (ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart) (yv : Q.LiftedChartVars → R'E)
    (tE : Fin Q.sliceChart.d → R'E), Q.IsLiftedChart newF ttF κ' R'E ι yv tE →
  ∀ dU : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart), Q.IsSliceVariableDerivative dU →
    ∀ θ ∈ P.chartFoliationLogDerivations, ∀ θh : Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart), IsCompletionDerivationExtension P.chart Q.completionMap θ θh →
      ∀ (a : ChartCompletion P.chart) (m : ℕ) (b : Fin m → ChartCompletion P.chart) (θs : Fin m → Derivation k E E)
        (Ys : Fin m → Derivation k (ChartCompletion P.chart) (ChartCompletion P.chart)),
        (∀ j, θs j ∈ P.sliceTangentDerivations ∧ Ys j ∈ P.flowInvariantDerivations Q.completionMap Q.completedDerivation ∧
          ∀ (z : P.chart.R) (h : θs j z ∈ P.chart.R), Ys j (Q.completionFlowMap (Q.completionMap z)) = Q.completionFlowMap (Q.completionMap ⟨θs j z, h⟩)) →
        θh = a • Q.completedDerivation + ∑ j, b j • Ys j →
      ∀ δ : Fin m → Derivation k Q.sliceAmbient Q.sliceAmbient, (∀ j, P.RestrictsToSlice Q.sliceMap (θs j) (δ j)) →
        ∀ (Ybu : Fin m → Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField),
          (∀ j, Q.IsMeromorphicContinuous (Ybu j) ∧ Ybu j (Q.βb Q.completedSliceElement) = 0 ∧
            ∀ (z : Q.sliceChart.R) (x : Q.ExtendedFractionField), Q.IsSliceFractionImage (Q.galoisTwist (δ j (Q.galoisTwist.symm z))) x → Ybu j (Q.completionInclusion (Q.sliceCompletionMap z)) = x) →
        ∀ θb : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField, Q.IsMeromorphicContinuous θb → (∀ z : R'E, Q.IsLiftedChartFractionImage ι (θ z) (θb (ι z))) →
          θb = (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb a) * (algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (sliceScaleMonomial Q.sliceChart Q.scaleExponent))))⁻¹) •
              (Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU +
            ∑ j, algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.βb (b j)) • Ybu j

set_option synthInstance.maxHeartbeats 150000 in
def LogDerivationTransportSpan : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (Q : SliceLiftChoices P), Q.IsAdmissible n ρ →
  ∀ (xf xg : Fin Q.sliceChart.r → E) (tf tg : Fin Q.sliceChart.d → E) (al' : Fin Q.sliceChart.c → Fin D.numBoundary → ℤ) (yf yg : Fin Q.sliceChart.c → E)
    (fl gl : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E), Q.LiftsValid xf xg tf tg al' yf yg fl gl →
  ∃ D0 : ℕ, ∀ N m : ℕ, D0 ≤ m → m ≤ N + 1 →
  ∀ (xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField) (ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField) (yt atF : Fin Q.sliceChart.c → Q.ExtendedFractionField) (newF : Q.LiftedChartVars → Q.ExtendedFractionField),
    Q.IsLiftedParameters N m xf xg tf tg al' yf yg fl gl xt xtt ttF yt atF newF →
  ∀ (κ' : IntermediateField k E) (R'E : Subalgebra k E) (ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart) (yv : Q.LiftedChartVars → R'E)
    (tE : Fin Q.sliceChart.d → R'E), Q.IsLiftedChart newF ttF κ' R'E ι yv tE →
  ∀ dU : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart), Q.IsSliceVariableDerivative dU →
    ∀ (m : ℕ) (th : Fin m → Derivation k Q.sliceChart.R Q.sliceChart.R),
      (∀ j, th j ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary) →
      (∀ δ ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary, ∃ c : Fin m → Q.sliceChart.R, δ = ∑ j, c j • th j) →
      (∀ j, ∃ thu : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField, Q.IsMeromorphicContinuous thu ∧ thu (Q.βb Q.completedSliceElement) = 0 ∧
        ∀ z : Q.sliceChart.R, thu (Q.completionInclusion (Q.sliceCompletionMap z)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (th j z)))) ∧
      ∀ thu : Fin m → Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField,
        (∀ j, Q.IsMeromorphicContinuous (thu j) ∧ thu j (Q.βb Q.completedSliceElement) = 0 ∧
          ∀ z : Q.sliceChart.R, thu j (Q.completionInclusion (Q.sliceCompletionMap z)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (th j z)))) →
        Submodule.span Q.ExtendedFractionField {θb : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField | Q.IsMeromorphicContinuous θb ∧
            ∃ θ ∈ P.chartFoliationLogDerivations, ∀ z : R'E, Q.IsLiftedChartFractionImage ι (θ z) (θb (ι z))} =
          Submodule.span Q.ExtendedFractionField (insert ((Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU) (Set.range thu))

set_option maxHeartbeats 4000000 in

theorem fieldTransportFormula (h11 : LiftedParametersExist k Ω) : FieldTransportFormula k Ω := by
  intro n ρ E _ _ D P Q hQ xf xg tf tg al' yf yg fl gl hL
  obtain ⟨-, h11'⟩ := h11 n ρ E D P Q hQ
  obtain ⟨D1, -, h11''⟩ := h11' xf xg tf tg al' yf yg fl gl hL
  refine ⟨D1, fun N m hm1 hm2 xt xtt ttF yt atF newF hNP κ' R'E ι yv tE hNC dU hdU => ?_⟩
  obtain ⟨-, ⟨-, -, -, halgv, halgt⟩, -⟩ := h11'' N m hm1 hm2 xt xtt ttF yt atF newF hNP
  intro θ hθ θh hθh a m' b θs Ys hs hdec δ hδ Ybu hYbu θb hθb hI
  exact fieldTransport_eq_formula Q hQ hNC halgv halgt hdU θ hθ θh hθh a m' b θs Ys hs hdec δ hδ Ybu hYbu θb hθb hI

set_option maxHeartbeats 4000000 in

theorem vectorFieldTransport_of_parts (h11 : LiftedParametersExist k Ω) (hA : FieldTransportExists k Ω) (hY : RestrictedFieldTransportExists k Ω)
    (hC : LogDerivationTransportSpan k Ω) : VectorFieldTransportToCompletion k Ω := by
  intro n ρ E _ _ D P Q hQ xf xg tf tg al' yf yg fl gl hL
  obtain ⟨DF, hF⟩ := fieldTransportFormula k Ω h11 n ρ E D P Q hQ xf xg tf tg al' yf yg fl gl hL
  obtain ⟨DA, hA'⟩ := hA n ρ E D P Q hQ xf xg tf tg al' yf yg fl gl hL
  obtain ⟨DC, hC'⟩ := hC n ρ E D P Q hQ xf xg tf tg al' yf yg fl gl hL
  refine ⟨max DF (max DA DC), fun N m hm1 hm2 xt xtt ttF yt atF newF hNP κ' R'E ι yv tE hNC dU hdU => ?_⟩
  have hF1 : DF ≤ m := le_trans (le_max_left _ _) hm1
  have hA1 : DA ≤ m := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hm1
  have hC1 : DC ≤ m := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hm1
  refine ⟨hA' N m hA1 hm2 xt xtt ttF yt atF newF hNP κ' R'E ι yv tE hNC, ?_,
    hC' N m hC1 hm2 xt xtt ttF yt atF newF hNP κ' R'E ι yv tE hNC dU hdU⟩
  intro θ hθ θh hθh a m' b θs Ys hs hdec δ hδ
  exact ⟨fun j => hY n ρ E D P Q hQ (θs j) (hs j).1 (δ j) (hδ j),
    hF N m hF1 hm2 xt xtt ttF yt atF newF hNP κ' R'E ι yv tE hNC dU hdU θ hθ θh hθh a m' b θs Ys hs hdec δ hδ⟩

def TransportSpanEq : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (Q : SliceLiftChoices P), Q.IsAdmissible n ρ →
  ∀ (xf xg : Fin Q.sliceChart.r → E) (tf tg : Fin Q.sliceChart.d → E) (al' : Fin Q.sliceChart.c → Fin D.numBoundary → ℤ) (yf yg : Fin Q.sliceChart.c → E)
    (fl gl : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E), Q.LiftsValid xf xg tf tg al' yf yg fl gl →
  ∃ D0 : ℕ, ∀ N m : ℕ, D0 ≤ m → m ≤ N + 1 →
  ∀ (xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField) (ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField) (yt atF : Fin Q.sliceChart.c → Q.ExtendedFractionField) (newF : Q.LiftedChartVars → Q.ExtendedFractionField),
    Q.IsLiftedParameters N m xf xg tf tg al' yf yg fl gl xt xtt ttF yt atF newF →
  ∀ (κ' : IntermediateField k E) (R'E : Subalgebra k E) (ι : R'E →ₐ[k] SliceCompletionWithVariable Q.sliceChart) (yv : Q.LiftedChartVars → R'E)
    (tE : Fin Q.sliceChart.d → R'E), Q.IsLiftedChart newF ttF κ' R'E ι yv tE →
  ∀ dU : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart), Q.IsSliceVariableDerivative dU →
    ∀ (m : ℕ) (th : Fin m → Derivation k Q.sliceChart.R Q.sliceChart.R),
      (∀ j, th j ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary) →
      (∀ δ ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary, ∃ c : Fin m → Q.sliceChart.R, δ = ∑ j, c j • th j) →
      ∀ thu : Fin m → Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField,
        (∀ j, Q.IsMeromorphicContinuous (thu j) ∧ thu j (Q.βb Q.completedSliceElement) = 0 ∧
          ∀ z : Q.sliceChart.R, thu j (Q.completionInclusion (Q.sliceCompletionMap z)) = algebraMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField (Q.completionInclusion (Q.sliceCompletionMap (th j z)))) →
        Submodule.span Q.ExtendedFractionField {θb : Derivation k (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField | Q.IsMeromorphicContinuous θb ∧
            ∃ θ ∈ P.chartFoliationLogDerivations, ∀ z : R'E, Q.IsLiftedChartFractionImage ι (θ z) (θb (ι z))} =
          Submodule.span Q.ExtendedFractionField (insert ((Algebra.linearMap (SliceCompletionWithVariable Q.sliceChart) Q.ExtendedFractionField).compDer dU) (Set.range thu))

set_option maxHeartbeats 4000000 in

theorem logDerivationTransportSpan_of_spanEquality (hS : TransportSpanEq k Ω) : LogDerivationTransportSpan k Ω := by
  intro n ρ E _ _ D P Q hQ xf xg tf tg al' yf yg fl gl hL
  obtain ⟨D0, hS'⟩ := hS n ρ E D P Q hQ xf xg tf tg al' yf yg fl gl hL
  refine ⟨D0, fun N m hm1 hm2 xt xtt ttF yt atF newF hNP κ' R'E ι yv tE hNC dU hdU m' th hth hgen => ?_⟩
  exact ⟨fun j => exists_logDerivation_transport Q hQ (th j) (Submodule.mem_inf.mp (hth j)).1,
    hS' N m hm1 hm2 xt xtt ttF yt atF newF hNP κ' R'E ι yv tE hNC dU hdU m' th hth hgen⟩

theorem vectorFieldTransport_of_spanEquality (h11 : LiftedParametersExist k Ω) (hA : FieldTransportExists k Ω) (hY : RestrictedFieldTransportExists k Ω)
    (hS : TransportSpanEq k Ω) : VectorFieldTransportToCompletion k Ω :=
  vectorFieldTransport_of_parts k Ω h11 hA hY (logDerivationTransportSpan_of_spanEquality k Ω hS)

end Foliation.AllRanks.Local.Slicing
