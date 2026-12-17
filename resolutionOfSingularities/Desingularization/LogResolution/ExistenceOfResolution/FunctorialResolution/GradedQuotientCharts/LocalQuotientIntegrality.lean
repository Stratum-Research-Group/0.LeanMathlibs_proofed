import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.IntegralityConditions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.WeightSpaces
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.HomogeneousComponents
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.JetConstructions
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.LocallyNoetherian
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.BasicChartGrading
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.Defs
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.GradingOnNormalizedBlowup
import Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.StepExistenceAndUniqueness
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.EmbeddedSetupSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatum
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.DescentDatumWithBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.TwoTowerConstruction
import Desingularization.LogResolution.ResolutionOverIntegers.FunctorialResolution.RootedSetups.WindowTower
namespace Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.LocalQuotientIntegrality
open AlgebraicGeometry CategoryTheory

universe u

section

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.exists_unit_of_weight {S : Type u} [CommRing S] (𝒜 : ℤ → AddSubgroup S) (hi : DirectSum.IsInternal 𝒜)
    (hm : SetLike.GradedMonoid 𝒜) {r0 : ℕ} {w : S} (hw : w ∈ 𝒜 (-(r0 : ℤ))) (hwu : IsUnit w) (l : ℤ) :
    ∃ v ∈ 𝒜 (-(r0 : ℤ) * l), IsUnit v := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg l
  · refine ⟨w ^ n, ?_, hwu.pow n⟩
    have hpow := SetLike.pow_mem_graded n hw
    convert hpow using 1
    simp [mul_comm]
  · obtain ⟨u, rfl⟩ := hwu
    have hinv := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradingOnNormalizedBlowup.inv_mem_of_mem_of_mul_eq_one 𝒜 hi hm hw u.mul_inv
    refine ⟨(u⁻¹ : Sˣ) ^ n, ?_, (Units.isUnit _).pow n⟩
    have hpow := SetLike.pow_mem_graded n hinv
    convert hpow using 1
    simp [mul_comm]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.isDomain_basicOpen_mul {Y : Scheme.{u}} (W : Y.affineOpens) {e c : Γ(Y, W.1)} (hdom : IsDomain Γ(Y, Y.basicOpen e))
    {y : Y} (hy : y ∈ Y.basicOpen (e * c)) : IsDomain Γ(Y, Y.basicOpen (e * c)) := by
  have hA : IsAffineOpen (Y.basicOpen e) := W.2.basicOpen e
  let c' : Γ(Y, Y.basicOpen e) := Y.presheaf.map (homOfLE (Y.basicOpen_le e)).op c
  have hEq : Y.basicOpen c' = Y.basicOpen (e * c) := by
    rw [Scheme.basicOpen_res, Scheme.basicOpen_mul]
  rw [← hEq] at hy ⊢
  have hc' : c' ≠ 0 := by
    intro h0
    rw [h0, Scheme.basicOpen_zero] at hy
    exact hy
  let _ := (Y.presheaf.map (homOfLE (Y.basicOpen_le c')).op).hom.toAlgebra
  have hL := hA.isLocalization_basicOpen c'
  exact IsLocalization.isDomain_of_le_nonZeroDivisors (M := Submonoid.powers c') _
    (powers_le_nonZeroDivisors_of_noZeroDivisors hc')

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.local_quotient_integrality_of {p : ℕ} [Fact p.Prime] (hJ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientMapCartier.CenterIdealHomogeneous.{u} p) (hRS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.LogResolutionTower.TwoTowerStrictTransformRegularProperViaJets.{u} p) (hS : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.SigmaHomogeneous.{u} p)
    (hD : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.GradedDomainCover.{u}) (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.NormalizedBlowupFractions.{u}) : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.BasicChartLocallyGraded.{u} p := by
  intro Tr κ δ E X hX qb hqb U P hP h d f hQ hA he s x hx Uy hUy hxUy
  obtain ⟨hQa, hQm⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.preimage_basicOpen_mem_charts hJ hX hqb hQ he s
  let Q : X.FS.affineOpens := ⟨_, hQa⟩
  have hG := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.pullbackGradingCompatible_of_centerIdealHomogeneous hJ Tr κ δ E X hX
  have hX' := hX.2.2.1.1
  obtain ⟨-, hκ, hr0, hexp, hrun, -, -, -, hgY, -, -, -, -⟩ := hX'
  have hσ : _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.IsNormalizedBlowup X.σ X.D.weightIdealProduct := hX.2.2.1.2
  obtain ⟨-, hreg, -⟩ := hRS Tr hX.1 κ X.D.Er X.D.U hκ hr0 hexp hrun
  have := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WindowTowerPullback.isLocallyNoetherian_windowData (X.D.U.T2.level κ.L').2
  haveI : IsLocallyNoetherian X.D.U.Ifff.subscheme :=
    LocallyOfFiniteType.isLocallyNoetherian X.D.U.Ifff.subschemeι
  haveI : IsLocallyNoetherian X.FS := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.QuotientStalkMap.isLocallyNoetherian_of_isNormalizedBlowup hσ
  have hstalk : ∀ y : X.FS, IsDomain (X.FS.presheaf.stalk y) := by
    obtain ⟨-, -, -, -, -, -, hN, -⟩ := hσ
    exact fun y => (hN y).1
  have hr1 : 0 < κ.r0 := by have := hκ.2.1; omega
  obtain ⟨V, hV, U1, -, hxV, hVQ, hU1U, hVU1⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.exists_graded_cover hgY hG.1 (hS Tr κ δ E X hX) hUy hQm x hxUy hx
  obtain ⟨l, i, hi, hxi, hiV⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.HomogeneousIdealSheaves.exists_basicOpen_homogeneous_le (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberGrading X δ) hG.1 hQm hV hVQ x hxV
  obtain ⟨e, he0, hxe, hdom⟩ := hD X.FS hstalk (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberGrading X δ) hG.1 Q hQm x hx
  obtain ⟨-, hQi, hQgm, w, hw, hwu⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.basicChartGraded_of_centerIdealHomogeneous hJ Tr κ δ E X hX qb hqb U P hP h d f hQ hA he s
  obtain ⟨v, hv, hvu⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.exists_unit_of_weight _ hQi hQgm hw hwu l
  haveI : SetLike.GradedMonoid (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ Q.1) := hQgm
  have hi' : i ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ Q.1 l := hi
  have he0' : e ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ Q.1 0 := he0
  have hc : i ^ κ.r0 * v ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ Q.1 0 := by
    have hm := SetLike.GradedMul.mul_mem (SetLike.pow_mem_graded κ.r0 hi') hv
    convert hm using 2
    simp [mul_comm]
  have hb0 : e * (i ^ κ.r0 * v) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ Q.1 0 := by
    have hm := SetLike.GradedMul.mul_mem he0' hc
    simpa using hm
  have hDb : X.FS.basicOpen (e * (i ^ κ.r0 * v)) = X.FS.basicOpen e ⊓ X.FS.basicOpen i := by
    rw [Scheme.basicOpen_mul, Scheme.basicOpen_mul, Scheme.basicOpen_pow _ _ hr1,
      Scheme.basicOpen_of_isUnit _ hvu, inf_eq_left.mpr (X.FS.basicOpen_le i)]
  have hxb : x ∈ X.FS.basicOpen (e * (i ^ κ.r0 * v)) := by rw [hDb]; exact ⟨hxe, hxi⟩
  have hbU : X.FS.basicOpen (e * (i ^ κ.r0 * v)) ≤ X.σ ⁻¹ᵁ Uy.1 := by
    rw [hDb]
    exact fun y hy => X.σ.preimage_mono hU1U (hVU1 (hiV hy.2))
  have hbm : X.FS.affineBasicOpen (e * (i ^ κ.r0 * v)) ∈ (_root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberGrading X δ).St :=
    hG.1.2.2.2.2 Q hQm 0 _ hb0
  have hdom' := _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.isDomain_basicOpen_mul Q hdom hxb
  obtain ⟨hbi, hbgm⟩ := hG.1.2.2.1 _ hbm
  refine ⟨_, hb0, hxb, hbU, _root_.Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.WeightZeroIntegrality.fiberWeight X δ (X.FS.basicOpen (e * (i ^ κ.r0 * v))), hbi, hbgm, hdom', ?_, ?_, ?_⟩
  · intro m a ha
    exact hG.1.2.2.2.1 Q hQm _ hbm (X.FS.basicOpen_le _) m a ha
  · intro m g hg
    exact (hS Tr κ δ E X hX).2 Uy hUy _ hbm hbU m g hg
  · exact hB _ X.FS hreg X.D.weightIdealProduct X.σ hσ Uy _ hbU (hQa.basicOpen _) hdom'

end

end Desingularization.LogResolution.ExistenceOfResolution.FunctorialResolution.GradedQuotientCharts.LocalQuotientIntegrality
