import Foliation.AllRanks.Local.Slicing.NewChartGGFromExtensionSpan
import Foliation.AllRanks.Local.Slicing.SliceExtensionFreeAtCompletion
import Foliation.AllRanks.Local.Slicing.FieldTransportAlongCompletion

universe u

namespace Foliation.AllRanks.Local.Slicing

open IsLocalRing MvPowerSeries Statement.RationalCharts CodimOne.Local GoodLocus Slicing

variable (k Ω : Type u) [Field k] [CharZero k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def LiftedChartExtensionSpanEq : Prop :=
  ∀ (n ρ : ℕ) (E : Type u) [Field E] [Algebra k E] (D : UniformizationData k Ω E) (P : SliceChoices D) (Q : SliceLiftChoices P), Q.IsAdmissible n ρ →
  ∀ (xf xg : Fin Q.sliceChart.r → E) (tf tg : Fin Q.sliceChart.d → E) (al' : Fin Q.sliceChart.c → Fin D.numBoundary → ℤ) (yf yg : Fin Q.sliceChart.c → E)
    (fl gl : (p : Fin Q.sliceChart.c) → Fin (Q.sliceChart.numCenterParams p) → E), Q.LiftsValid xf xg tf tg al' yf yg fl gl →
  ∃ D0 : ℕ, ∀ N m : ℕ, D0 ≤ m → m ≤ N + 1 →
  ∀ (xt xtt : Fin Q.sliceChart.r → Q.ExtendedFractionField) (ttF : Fin Q.sliceChart.d → Q.ExtendedFractionField) (yt atF : Fin Q.sliceChart.c → Q.ExtendedFractionField) (newF : Q.LiftedChartVars → Q.ExtendedFractionField),
    Q.IsLiftedParameters N m xf xg tf tg al' yf yg fl gl xt xtt ttF yt atF newF →
  ∀ (C' : RationalChart D), C'.IsOfRationalType → ExtendsChart P.chart C' →
  ∀ (κ' : IntermediateField k E) (ι : C'.R →ₐ[k] SliceCompletionWithVariable Q.sliceChart) (yv : Q.LiftedChartVars → C'.R)
    (tE : Fin Q.sliceChart.d → C'.R), Q.IsLiftedChart newF ttF κ' C'.R ι yv tE → C'.κ = κ' →
    Set.range (chartVariables C') = Set.range (fun v => ((yv v : C'.R) : E)) →
    Set.range (chartBoundary C') = Set.range (fun b : Fin Q.sliceChart.r ⊕ Fin D.numBoundary =>
      ((yv (Sum.elim (fun i => .inl i) (fun i => .inr (.inl i)) b) : C'.R) : E)) →
    (∀ (z : E) (h : z ∈ C'.R) (h' : z ∈ C'.R), C'.toAmbient ⟨z, h⟩ = Q.extendedPoint (ι ⟨z, h'⟩)) →
  ∀ ext : Derivation k C'.R C'.R → Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart), (∀ X a, ext X (ι a) = ι (X a)) →
  ∀ dU : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart), Q.IsSliceVariableDerivative dU →
    Submodule.span (SliceCompletionWithVariable Q.sliceChart) (ext '' (logFoliationOn D.K D.F C'.R C'.boundary : Set (Derivation k C'.R C'.R))) =
      Submodule.span (SliceCompletionWithVariable Q.sliceChart) {dU} ⊔ Submodule.span (SliceCompletionWithVariable Q.sliceChart)
        {T : Derivation k (SliceCompletionWithVariable Q.sliceChart) (SliceCompletionWithVariable Q.sliceChart) | ∃ th ∈ logFoliationOn (P.sliceField Q.sliceMap) (P.sliceFoliation Q.sliceMap) Q.sliceChart.R Q.sliceChart.boundary,
          (∀ z, T (sliceToCompletionHom Q z) = sliceToCompletionHom Q (th z)) ∧ T (X none) = 0}

variable {k Ω}

theorem liftedChartExtensionSpanFreeStronglyGood_of_identification (hId : LiftedChartExtensionSpanEq k Ω) : LiftedChartExtensionSpanFreeStronglyGood k Ω := by
  intro n ρ E _ _ D P Q hQ xf xg tf tg al' yf yg fl gl hL
  obtain ⟨D0, hId'⟩ := hId n ρ E D P Q hQ xf xg tf tg al' yf yg fl gl hL
  refine ⟨D0, fun N m hm hmN xt xtt ttF yt atF newF hNP C' hrat hext κ' ι yv tE hNC hκ hvars hbdy heps ext hext' => ?_⟩
  obtain ⟨dU, hdU⟩ := exists_dU Q
  rw [hId' N m hm hmN xt xtt ttF yt atF newF hNP C' hrat hext κ' ι yv tE hNC hκ hvars hbdy heps ext hext' dU hdU]
  obtain ⟨hF, -, hSG⟩ := free_span_adjoinedVarDerivation_sup_sliceExtensions hQ dU hdU
  exact ⟨hF, hSG⟩

theorem liftedChartIsFreeStronglyGood_of_identification (h11 : LiftedParametersExist k Ω) (hId : LiftedChartExtensionSpanEq k Ω) : LiftedChartIsFreeStronglyGood k Ω :=
  liftedChartIsFreeStronglyGood_of_extensionSpanGG h11 (liftedChartExtensionSpanFreeStronglyGood_of_identification hId)

end Foliation.AllRanks.Local.Slicing
