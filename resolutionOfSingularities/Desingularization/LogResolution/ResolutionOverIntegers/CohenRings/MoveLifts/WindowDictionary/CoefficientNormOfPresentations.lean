import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.IdealNormUnderOpenMoves
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.TorusEigenvectors
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationReparametrization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.MixedPresentationExistence
open MvPowerSeries

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

namespace StableNormLeAlongMove

open Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity

universe u

variable {kb K : Type u} [Field kb] [Desingularization.LogResolution.FFiniteCharPos kb] [Field K] [Algebra kb K] {j : ℕ} {F : TorusVarietyWithBoundary kb K j}

theorem toFun_coeff_le_idealNorm_of_isMixedTaylorPresentation (D : MixedChartData F) (c : PresentationChain F F.X) (J : IdealSheaf kb K) (hJ : c.IsStableIdeal F.X J)
    (CC : D.ι → MixedCoordinates K D.r) (hdim : ∀ i, (CC i).m = D.M ∧ (CC i).e = D.E) (hXe : ∀ i, (CC i).X = D.X)
    (hsep : ∀ i, MixedCoordsIsPBasis kb (CC i)) (het : ∀ i, MixedCoordsIsPBasisOfChart (D.A i) (CC i))
    (hcompat : ∀ i l, ∀ R ∈ spec (D.A i) ∩ spec (D.A l), ∀ p : LocalPresentation kb K, IsMixedTaylorPresentation (CC l) D.T p →
      ∀ a, CoeffsCongrMod R D.T (p.τ ((CC i).θ a)) ((CC i).θ a))
    (m : PresentationFamily F.X) (hm : m ∈ c.M)
    (hch : ∀ R, ∀ q ∈ m.presentationsAt R, ∃ i, (∃ R₀ ∈ spec (D.A i), Dominates R R₀) ∧ IsMixedTaylorPresentation (CC i) D.T q)
    (i : D.ι) (q : LocalPresentation kb K) (hq : IsMixedTaylorPresentation (CC i) D.T q) {w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K} {Rw : Subalgebra kb K}
    (hRw : Rw ∈ spec (D.A i)) (hcw : w.HasCenterOn Rw) {g : K} (hgJ : g ∈ J Rw) (d : Fin q.N →₀ ℕ) :
    w.v (coeff d (q.τ g)) ≤ idealNorm F.X J w := by
  have hJX : ∀ R ∈ F.X, J R ⊆ R := TorusGaussNorm.subset_of_isCoherentIdeal F.var hJ.1.1
  have hRwX : Rw ∈ F.X := (D.chart i).2 hRw
  have hB0 := idealNorm_nonneg F.X J w
  have hJB : ∀ f ∈ J Rw, w.v f ≤ idealNorm F.X J w := fun f hf => toFun_le_idealNorm F.X J hJX hRwX hcw hf
  have hgR : g ∈ Rw := hJX Rw hRwX hgJ
  obtain ⟨i', hi'⟩ := m.cover Rw hRwX
  have hpAt : m.p i' ∈ m.presentationsAt Rw := ⟨i', rfl, Rw, hi', le_rfl, subset_rfl⟩
  obtain ⟨i'', ⟨R₀, hR₀, hdom⟩, hp⟩ := hch Rw (m.p i') hpAt
  have e0 : Rw = R₀ := Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras.ValuativePointProperties.eq_of_hasCenter_of_mem F.var hRwX ((D.chart i'').2 hR₀) hcw (hasCenter_of_dominates hcw hdom)
  rw [← e0] at hR₀
  have hU := ringHomToPowerSeriesUniqueOnPBasis kb
  have hEq := mixedPresentationHasCoeffsInChart_of_exists kb hU (existsMixedPresentation kb)
  have hE := (hEq K (D.A i'') (CC i'') D.T (m.p i') (D.chart i'').1 (het i'') (hsep i'') (D.T_mem i'') hp).2 Rw hR₀
  have hXq : ∀ x, q.τ ((CC i'').X x) = MvPowerSeries.C ((CC i'').X x) := by
    obtain ⟨-, -, e, hqX, -⟩ := hq
    intro x
    have := hqX x
    rw [hXe i] at this
    rw [hXe i'']
    exact this
  obtain ⟨c', hc', hsub⟩ := mixedPresentationsReparametrizeOfEqDims_of_uniqueOnPBasis kb hU hEq K (D.A i'') (D.A i) (CC i'') (CC i) D.T (m.p i') q Rw
    (D.chart i'').1 (D.chart i).1 (het i'') (het i) (hsep i'') (hsep i) (D.T_mem i'') (D.T_mem i) D.T_ne hR₀ hRw
    hp hq ((hdim i'').1.trans (hdim i).1.symm) ((hdim i'').2.trans (hdim i).2.symm) hXq
    (hcompat i'' i Rw ⟨hR₀, hRw⟩ q hq)
  rw [hsub g]
  have hst := (hJ.2 m hm) Rw hRwX (m.p i') hpAt g hgJ
  exact (coeff_subst_mem_support_and_toFun_le hcw c' (fun x => (hc'.1 x).1) (fun x => (hc'.1 x).2) ((m.p i').τ g) hB0
    (fun e => ⟨hE g hgR e, toFun_le_of_mem_integralClosure hcw (hJX Rw hRwX) hB0 hJB (hE g hgR e) (hst e)⟩) d).2

theorem toFun_coeff_torusPres_le_idealNorm (D : MixedChartData F) (J : IdealSheaf kb K) (hJX : ∀ R ∈ F.X, J R ⊆ R) {w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint kb K}
    {Rw : Subalgebra kb K} (hRwX : Rw ∈ F.X) (hcw : w.HasCenterOn Rw) {g : K} (hgJ : g ∈ J Rw)
    {l : Fin j → ℤ} (hl : g ∈ F.G.pc l) (d : Fin D.tor.N →₀ ℕ) :
    w.v (coeff d (D.tor.τ g)) ≤ idealNorm F.X J w := by
  obtain ⟨c, hc⟩ := TorusGaussNorm.isTorusEigenvector_of_mem_component F.G D.tor D.isTor hl
  rw [hc, coeff_C_mul, coeff_map, eq_intCast]
  exact (TorusGaussNorm.toFun_mul_intCast_le w g _).trans (toFun_le_idealNorm F.X J hJX hRwX hcw hgJ)

end StableNormLeAlongMove

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
