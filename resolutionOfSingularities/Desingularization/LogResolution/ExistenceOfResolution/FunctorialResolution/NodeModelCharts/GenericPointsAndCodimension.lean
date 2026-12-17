import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.NonZeroDivisors
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceRings
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.PieceSubschemes
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.YCoordinate
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.CoordinateMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.PieceMaps
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.GenericPointsAndCodimension
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

section
section

variable (p : ℕ) [Fact p.Prime] {X : Scheme.{u}} {m : ℕ} (U : Fin m → X.affineOpens) {R : ℕ}
  (φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.UnramifiedLifting.NodeRing.{u} p R →+* (∀ i, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i).1))) (d : Fin R)
  (hd : φ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl d))) = 0)
  (hdomL : ∀ i, IsDomain (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i).1)))

include hdomL in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceGenericPoint (i : Fin m) : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i).1))) :=
  haveI := hdomL i
  ⟨⊥, Ideal.isPrime_bot⟩

include hdomL in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartGenericPoint (i : Fin m) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.factorMap φ i (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceGenericPoint p U hdomL i)

include hd in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.germ_ycoord_mem_maximalIdeal (i : Fin m) (w : Spec (CommRingCat.of (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IntPrimeLocalization p Γ(X, (U i).1)))) :
    (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.germ ⊤ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.factorMap φ i w) trivial (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.coordinate p R d) ∈
      IsLocalRing.maximalIdeal ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.stalk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.factorMap φ i w)) := by
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  intro hu
  have h1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.factorMap φ i w ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.coordinate p R d) :=
    (Scheme.mem_basicOpen_top _ _ _).2 hu
  have h2 : w ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.factorMap φ i ⁻¹ᵁ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).basicOpen (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.coordinate p R d) := h1
  have h0 : ((Pi.evalRingHom _ i).comp φ) (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl d))) = 0 := by
    simp [hd]
  rw [Scheme.preimage_basicOpen_top, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.factorMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel_coordinate, h0, map_zero,
    Scheme.basicOpen_zero] at h2
  exact h2

include hd hdomL in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.exists_krullDim_stalk_chartGenericPoint (i : Fin m) : ∃ n : ℕ, 1 ≤ n ∧
    ringKrullDim ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.stalk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartGenericPoint p U φ hdomL i)) = n :=
  _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.exists_one_le_krullDim_stalk_of_germ_mem p R d _ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.germ_ycoord_mem_maximalIdeal p U φ d hd i _)

include hd hdomL in
noncomputable def _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceCodim (i : Fin m) : ℕ := Classical.choose (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.exists_krullDim_stalk_chartGenericPoint p U φ d hd hdomL i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.one_le_pieceCodim_and_krullDim_eq (i : Fin m) : 1 ≤ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceCodim p U φ d hd hdomL i ∧
    ringKrullDim ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.affineSpaceProdNode.{u} p R).presheaf.stalk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartGenericPoint p U φ hdomL i)) = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceCodim p U φ d hd hdomL i :=
  Classical.choose_spec (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.exists_krullDim_stalk_chartGenericPoint p U φ d hd hdomL i)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion_chartPiece (S : Finset (Fin m)) (i : S) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion p U S i ≫ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap φ S = _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.factorMap φ i.1 := by
  rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.pieceMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.factorMap, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.ProductCharts.specMapToModel, ← Spec.map_comp]; rfl

variable (e : Fin m → Fin R)
  (he : ∀ i, φ (Ideal.Quotient.mk _ (MvPolynomial.X (Sum.inl (e i)))) = Pi.single i 1) (S : Finset (Fin m))
  (hφ : Function.Surjective φ)

include hφ in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.krullDim_stalk_eq_of_minimal_in_support (c : ℕ) (hS : ∀ i ∈ S, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceCodim p U φ d hd hdomL i = c) (x : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).toScheme)
    (hx : x ∈ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φ e he S).support : Set _))
    (hmin : ∀ y ∈ ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φ e he S).support : Set _), y ⤳ x → y = x) :
    ringKrullDim ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).toScheme.presheaf.stalk x) = c := by
  have hcl := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.isClosedImmersion_pieceToChartOpen p U φ e he S hφ
  have hsupp : ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceIdealSheaf p U φ e he S).support : Set _) = Set.range (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen p U φ e he S) := by
    rw [Scheme.Hom.support_ker, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen p U φ e he S).isClosedEmbedding.isClosed_range.closure_eq]
  rw [hsupp] at hx hmin
  obtain ⟨y, rfl⟩ := hx
  obtain ⟨i, w, rfl⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.exists_mem_range_pieceInclusion p U S y
  have hsp : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceGenericPoint p U hdomL i.1 ⤳ w := (PrimeSpectrum.le_iff_specializes _ w).1 bot_le
  have hsp' : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen p U φ e he S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion p U S i (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceGenericPoint p U hdomL i.1)) ⤳
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen p U φ e he S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion p U S i w) :=
    (hsp.map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion p U S i).continuous).map (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen p U φ e he S).continuous
  rw [← hmin _ ⟨_, rfl⟩ hsp']
  have hι : (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen p U φ e he S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion p U S i (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceGenericPoint p U hdomL i.1))) =
      _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartGenericPoint p U φ hdomL i.1 := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen_comp_ι, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion_chartPiece]; rfl
  have hiso : IsIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι.stalkMap
      (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceToChartOpen p U φ e he S (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceInclusion p U S i (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.pieceGenericPoint p U hdomL i.1)))) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp inferInstance).2 _
  rw [← ringKrullDim_eq_of_ringEquiv
    (asIso ((_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.chartOpen p e S).ι.stalkMap _)).commRingCatIsoToRingEquiv]
  rw [hι, (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.one_le_pieceCodim_and_krullDim_eq p U φ d hd hdomL i.1).2, hS i.1 i.2]

end
end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.NodeModelCharts.GenericPointsAndCodimension
