import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.EtaleMonomialNeighborhoodConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalDataRegular
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.MaxNormMonomialConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.NormalizedBlowupPullback
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.IdealSheafAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.SncFromLocalData
section
open IsLocalRing
universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.regular_local_of_local_data {k K : Type u} [CommRing k] [Field K] [Algebra k K] (R : Subalgebra k K) (g : R)
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasEtaleMonomialNeighborhood R g) : ∃ (_ : IsLocalRing R) (_ : IsRegularLocalRing R) (s : ℕ) (x : Fin s → R) (α : Fin s → ℕ),
      _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters x ∧ (∀ l, 1 ≤ α l) ∧ Ideal.span {g} = Ideal.span {∏ l, x l ^ α l} := by
  obtain ⟨i1, i2, i3, i4, B, L, C, i5, i6, i7, i8, i9, i10, i11, i12, i13, i14, i15, i16, i17, i18, i19, i20, i21,
    VC, q, iq, s, x', α', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := hD
  clear i14
  have hT := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.local_data_regular.{u}
  unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularMonomialDescendsFromUniquePrime at hT
  obtain ⟨hreg, x0, hx0, -, hsp⟩ := @hT R B K L C _ _ i1 i2 i3 i5 i6 i7 i8 i9 _ _ i4 i10 i11 i12 i13 _ i15 i16 i17
    i18 i19 i20 i21 VC q iq s x' α' g h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
  exact ⟨i1, hreg, s, x0, α', hx0, h8, hsp⟩

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.snc_of_local_data {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
    (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial k) (X : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.PointSpace k K) (π : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheaf k K) (R : Subalgebra k K) (g : K) (hg : g ∈ R)
    (hX : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalVariety X) (hR : R ∈ X) (hπ : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsCoherentIdeal X π) (hpR : π R = _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R {g}) (hnu : ¬ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R g)
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HasEtaleMonomialNeighborhood R ⟨g, hg⟩) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsSncAt π R := by
  obtain ⟨i1, hreg, s, x0, α', hx0, h8, hsp⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.regular_local_of_local_data R ⟨g, hg⟩ hD
  have h1' : (1 : K) ∉ π R := by rw [hpR]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.one_not_mem_span_of_not_unit hg hnu
  refine ((hS K X π R hX hR hπ h1').2 ⟨i1, hreg, s, x0, α', hx0, h8, ?_⟩).1
  rw [hpR]
  exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.spanIn_eq_of_span_eq ⟨g, hg⟩ _ hsp

end

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tilt_untilt_snc_chart_of_transfers (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (Λ kb : Type u) [CommRing Λ] [CommRing kb] [Algebra Λ (WittVector p O)]
    [Algebra kb O] (hUp : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltMonomialNeighborhoodOfUntiltSnc V Λ kb) (hDown : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltMonomialNeighborhoodOfTiltSnc V Λ kb) (hSL : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial Λ)
    (hSk : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial kb) (hBL : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (hBk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms kb) (hVL : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties Λ) (hVk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.VarietyProperties kb) (hIL : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties Λ)
    (hIk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IdealSheafProperties kb) (hNL : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties Λ) (hNk : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizedBlowupProperties kb) : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters V Λ kb := by
  intro hAC K Kb _ _ _ _ _ _ jj F Fb red D T Tb hι hιb hft hCR hRX hCRb hRbX hred hRC hπR hπRb _ _ hMP P τP R Rb
    hCorr hUC hTC
  have hW := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.normalized_blowup_is_variety hBL hVL hNL hCR hMP.1 hMP.2.2.1
  have hWb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.normalized_blowup_is_variety hBk hVk hNk hCRb hMP.2.1 hMP.2.2.2.1
  have eR := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.pullback_eq_on_normalized_blowup hBL hIL F.var F.idl hRX hπR hUC.1
  have eRb := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.pullback_eq_on_normalized_blowup hBk hIk Fb.var Fb.idl hRbX hπRb hTC.1
  constructor
  · intro hsnc
    obtain ⟨hπ, hD⟩ := hUp hAC K Kb jj F Fb red D T Tb hι hιb hft hCR hRX hCRb hRbX hred hRC hπR hπRb hMP P τP R Rb
      hCorr hUC hTC ⟨hsnc, _, eR⟩
    obtain ⟨w, hO, hc⟩ := hTC.2
    obtain ⟨_, τ, _, hτ, _⟩ := hCorr
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.snc_of_local_data hSk _ _ Rb _ hπ hWb hTC.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.pullback_is_ideal_sheaf hVk hIk Fb.var Fb.idl hRbX hWb) eRb
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.tilt_boundary_not_unit V D τP τ hτ hO hc hπ) hD
  · intro hsnc
    obtain ⟨hπ, hD⟩ := hDown hAC K Kb jj F Fb red D T Tb hι hιb hft hCR hRX hCRb hRbX hred hRC hπR hπRb hMP P τP R
      Rb hCorr hUC hTC ⟨hsnc, _, eRb⟩
    obtain ⟨w, hO, hc⟩ := hUC.2
    exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.snc_of_local_data hSL _ _ R _ hπ hW hUC.1 (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.pullback_is_ideal_sheaf hVL hIL F.var F.idl hRX hW) eR
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.untilt_boundary_not_unit V D P τP hCorr hO hc hπ) hD

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncIffTiltSncAtCorrespondingCenters.SncFromLocalData
