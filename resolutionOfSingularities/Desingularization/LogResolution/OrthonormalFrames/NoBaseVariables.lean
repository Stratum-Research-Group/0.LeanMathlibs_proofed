import Desingularization.LogResolution.OrthonormalFrames.FrobeniusRoot
import Desingularization.LogResolution.ContractionFlows.FiberSystemOfTangentModel
import Desingularization.LogResolution.IsometricExtensions.FiberSystem
import Desingularization.LogResolution.UniformizationStates.NormComparisonWindow
import Desingularization.LogResolution.UniformizationStates.ValuedPBasisFrames
import Desingularization.LogResolution.PurelyInseparableApproximation.TaylorCenterData
import Desingularization.LogResolution.OrthonormalFrames.PFiniteValuedFrame
import Desingularization.LogResolution.OrthonormalFrames.CardLtResidueField
import Desingularization.LogResolution.ContractionFlows.RelativePBasisSeparability
open MvPowerSeries

universe u

namespace Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.ArtinSchreierFlows.FiberSystem

variable {k : Type u} [Field k] {p : ℕ}

def withNoBaseVars {K P : Type u} [Field K] [Algebra k K] [NormedField P] [Algebra k P] {ι : K →ₐ[k] P} {n j : ℕ}
    {t : Fin n → K} (S : TangentModelData p ι t j) : TangentModelData p ι t 0 where
  M := S.M
  a := S.a
  pow_mem := S.pow_mem
  base_mem := fun m => absurd m.2 (Nat.not_lt_zero _)
  Φ := S.Φ
  vc := S.vc
  base := fun m => absurd m.2 (Nat.not_lt_zero _)

lemma baseSubfield_zero {K : Type u} [Field K] [Algebra k K] {n : ℕ} (t : Fin n → K) : DeckTransformations.baseSubfield k t 0 = ⊥ := by
  unfold DeckTransformations.baseSubfield
  have hempty : t '' {m : Fin n | (m : ℕ) < 0} = ∅ := by
    ext x
    simp
  rw [hempty, IntermediateField.adjoin_empty]

theorem exists_fiberSystem_of_tangentModelData_zero (hSep : ArtinSchreierFlows.IntermediateFieldHasRelativePBasis k p) (hVC : VirtualCoordinatesIsFiberSystem k p) (hFiberExtendsInsep : ArtinSchreierFlows.RadicialExtensionFibration k p) {K P : Type u} [Field K]
    [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P] (η : K →ₐ[k] P)
    (hfin : HasFinitePBasis K) (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η)) (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P) {n : ℕ} (t : Fin n → K)
    (ht : IsSeparatingBasis k t) (S : TangentModelData p η t 0) :
    ∃ (Ψ₀ : S.M →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - 0) P) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - 0) P) (c : Fin (n - 0) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - 0) P),
      (∀ h I, coeff I (Ψ₀ h) = coeff (Finsupp.mapDomain (verticalIndexEquiv n 0) I) (restrictToFiber (j := 0) (S.Φ h))) ∧
      IsFiberSystem (DeckTransformations.baseSubfield k t 0) (fun l => t (verticalIndexEquiv n 0 l).1) η Ψ ∧ ArtinSchreierFlows.IsRadicialSubst p c ∧
      (∀ h, Ψ (S.M.val h) = subst c (Ψ₀ h)) ∧
      ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - 0) P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ∃ (r : ℕ) (a : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - 0) P) (h : Fin r → K),
        (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a s)) ∧ g = ∑ s, subst c (a s) * Ψ (h s) := by
  obtain ⟨-, yV, hrel0, hrel⟩ := hSep K n 0 S.a t S.M S.base_mem ht S.pow_mem
  obtain ⟨Ψv, hΨv, hfibv⟩ := (hVC S.M P n (η.comp S.M.val) S.Φ S.vc
    (Desingularization.LogResolution.FrameConstructions.ResidueFieldCardComp.cardLtResidueField_range_comp η S.M.val hsm)).2 0 _ yV hrel0
    (fun m => S.base m)
  set B := IntermediateField.adjoin k (Set.range fun m : Desingularization.NonarchimedeanAnalysis.FinBelow n 0 => (⟨t m.1, S.base_mem m⟩ : S.M))
  have hmap : B.map S.M.val = DeckTransformations.baseSubfield k t 0 := map_adjoin_eq_baseSubfield t S.M S.base_mem
  set e := verticalIndexEquiv n 0
  have hfib₀ : IsFiberSystem B (yV ∘ e) (η.comp S.M.val) (renameVars e Ψv) := isFiberSystem_renameVars e hfibv
  have hrel₀ : IsRelativePBasis B (yV ∘ e) := ArtinSchreierFlows.BaseChangeConjugation.isRelativePBasis_comp_equiv hrel e
  have hy' : IsRelativePBasis (B.map S.M.val) (fun l => t (e l).1) := by
    rw [hmap]
    exact isRelativePBasis_baseSubfield_of_isSeparatingBasis t ht 0
  obtain ⟨Ψ, c, hΨ, hc, hΨc, hlast⟩ := hFiberExtendsInsep S.M K P S.M.val (n - 0) S.a B (yV ∘ e)
    (fun l => t (e l).1) η (renameVars e Ψv) hP hfin
    (by rw [IntermediateField.fieldRange_val]; exact S.pow_mem) hrel₀ hy' hfib₀ hsm
  exact ⟨renameVars e Ψv, Ψ, c, fun h I => by rw [coeff_renameVars, hΨv], hmap ▸ hΨ, hc, hΨc, hlast⟩

theorem exists_isVirtualCoordinates_extending_seriesMap [Fact p.Prime] [CharP k p] (hSep : ArtinSchreierFlows.IntermediateFieldHasRelativePBasis k p) (hVC : VirtualCoordinatesIsFiberSystem k p) (hFiberExtendsInsep : ArtinSchreierFlows.RadicialExtensionFibration k p) (hFV : FiberSystemBaseChangeAndVolume k p)
    (hD0 : AlgClosedValuedFields.ExistsVirtualCoordinatesPolydisc k p) {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
    [Algebra k P] (v : Valuation K NNReal) (ι : K →ₐ[k] P) {n s : ℕ} (t : Fin n → K)
    (G : GroundField p K v) {e' : ℕ} (hv : ∀ g, ‖ι g‖ = v g) (hfr : ValuedPBasisFrame k p v G t s e') (hP : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P)
    (hsm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range ι)) {j : ℕ} (S : TangentModelData p ι t j) :
    ∃ (ΦL : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (c₀ : Fin n → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P), Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p ι ΦL ∧ ArtinSchreierFlows.IsRadicialSubst p c₀ ∧
      (∀ h : S.M, ΦL h = subst c₀ (S.Φ h)) ∧
      ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g → ∃ (r : ℕ) (a : Fin r → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) (h : Fin r → K),
        (∀ s, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs (a s)) ∧ g = ∑ s, subst c₀ (a s) * ΦL (h s) := by
  obtain ⟨Ψ₀, Ψ, c, hcoef, hfib, hc, hΨc, hlast⟩ :=
    exists_fiberSystem_of_tangentModelData_zero hSep hVC hFiberExtendsInsep ι (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasFinitePBasis hfr) hsm hP t (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hfr) (withNoBaseVars S)
  have hΨ₀ : ∀ h, (Ψ₀ h : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries n P) = S.Φ h := by
    intro h
    ext I
    rw [hcoef]
    show coeff (Finsupp.mapDomain Subtype.val (Finsupp.mapDomain (verticalIndexEquiv n 0) I)) (S.Φ h) = _
    rw [← Finsupp.mapDomain_comp]
    have hid : (Subtype.val ∘ (verticalIndexEquiv n 0)) = (id : Fin n → Fin n) :=
      funext fun l => Fin.ext (by simp [verticalIndexEquiv])
    rw [hid, Finsupp.mapDomain_id]
  obtain ⟨Φ, hΦ⟩ := (hD0 K v (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isPFiniteValued_of_isLargeValuedField hfr hP ι hv) (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.hasBoundedDerivations hfr) n t
    (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hfr) P hP ι hv).1
  have hvc : Desingularization.NonarchimedeanAnalysis.IsVirtualCoordinates p ι Ψ :=
    (hFV K P (n - 0) (DeckTransformations.baseSubfield k t 0) _ ι Ψ hP (isRelativePBasis_baseSubfield_of_isSeparatingBasis t (Desingularization.LogResolution.FrameConstructions.PFiniteValuedField.isSeparatingBasis hfr) 0) hfib hsm).2.2.2
      (baseSubfield_zero t) Φ hΦ
  refine ⟨Ψ, c, hvc, hc, fun h => ?_, hlast⟩
  have h2 := hΨ₀ h
  have h3 := hΨc h
  rw [← h2]
  exact h3

end Desingularization.LogResolution.DeckTransformations.FrobeniusPreimage
