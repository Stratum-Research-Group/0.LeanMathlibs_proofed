import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.WedgeNormBallGrowth
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.SchwarzLemma
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.ChartLiftAndExpansion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.LiftPointProperties
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.FrobeniusMinorNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.DivisorGradings.PointCriterion
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DefiningFormsLowerBounds.PullbackFormIdealLowerBound
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.JacobianMinors.JacobianMinorNorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChartExistence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.DimAddPDegreeOfFiniteNormalization
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiProjectiveLogPrincipalization.RadiusTorsorDescent.JacobianTowerChartEstimates
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.InterpolatingIdeals.ValuationCenterIntegers
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.WedgeNormLowerBound

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction
open Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization (PointOverResidue formIdeal pullbackAlong)

universe u

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem idealNorm_eq_of_boundaryIdeal_eq_spanIn {K : Type u} [Field K] [Algebra Λ K] {j : ℕ} (F : EquivariantBoundaryVariety Λ K j) {w : LocalSeminorm Λ K} {x : Subalgebra Λ K}
    (hx : x ∈ F.X) (hc : w.IsCentredAt x) {g : K} (hg : g ∈ x) (hπ : F.π x = spanIn x {g}) : idealNorm F.X F.π w = w.v g := by
  refine Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.idealNorm_eq_of_le_toFun F.var hx hc (by rw [hπ]; exact Submodule.subset_span rfl) ?_
  intro f hf
  rw [hπ] at hf
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hf
  change w.v ((r : K) * g) ≤ w.v g
  rw [w.mul _ (hc.1 r.2) _ (hc.1 hg)]
  have h1 := (hc.2 _ r.2).1
  have h2 := w.nonneg g
  nlinarith

theorem one_not_mem_boundaryIdeal_of_idealNorm_lt_one (hB : FrobeniusLiftBase Λ p κ red s t φ) {j : ℕ} (H : BundledBoundaryVariety.{u} Λ p t j) {w : LocalSeminorm Λ H.K}
    {x : Subalgebra Λ H.K} (hx : x ∈ H.F.X) (hc : w.IsCentredAt x) (hlt : idealNorm H.F.X H.F.π w < 1) :
    (1 : H.K) ∉ H.F.π x := by
  intro h1
  have hXX : IsOpenSubspace H.F.X H.F.X := ⟨subset_rfl, fun _ hR => (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.varietyProperties Λ hB).pt H.F.var hR⟩
  obtain ⟨hsub, -, T, hT, ⟨g, hgT, -⟩, e⟩ := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.idealSheafProperties Λ hB).at_pt hXX H.F.idl hx
  have hTR : T ⊆ x := fun y hy => hsub (by rw [e]; exact Submodule.subset_span hy)
  have := ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.valuativePointProperties Λ hB).norm H.F.var hx hc hT ⟨g, hgT⟩ hTR e).2 1 h1
  rw [w.one] at this
  linarith

theorem dim_eq_of_mem_spec (hB : FrobeniusLiftBase Λ p κ red s t φ) {j : ℕ} (H : BundledBoundaryVariety.{u} Λ p t j) {N : ℕ}
    (htr : Algebra.trdeg Λ H.K = N) (ch : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.ZariskiChart p H.F.π H.F.X) {x : Subalgebra Λ H.K}
    (hxX : x ∈ H.F.X) (hxA : x ∈ spec ch.A) (hx1 : (1 : H.K) ∉ H.F.π x) : ch.n = e + m + N + 1 := by
  have := hB.charZero
  have hp0 : (p : H.K) ≠ 0 := by
    rw [← map_natCast (algebraMap Λ H.K)]
    exact (map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective Λ H.K)).2
      (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have hrank := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance.ChartDistanceBallPoints.chartDimAddPDegreeEq Λ p κ red e m s t φ hB H.K hp0 H.F.π H.F.X ch x hxA hx1
  have hb0 := FrobeniusLiftBase.BlowupFoundationsOfFrobeniusLift.chartAxioms_of_frobeniusLiftBase Λ hB
  have : IsLocalRing x := hb0.loc_iff.1 (hb0.spec_iff.1 hxA).1
  have hπx := ch.pi x hxA
  have hnu : ∀ c : Λ, algebraMap Λ H.K c ∈ H.F.π x → algebraMap Λ x c ∈ IsLocalRing.maximalIdeal x :=
    fun c hc hu => hx1 (by
      have hu' := (hb0.isU_iff _).2 hu
      rw [hπx] at hc ⊢
      have := Submodule.smul_mem (Submodule.span x {(((∏ i, ch.xA i ^ ch.C.α i : ch.A)) : H.K)})
        (⟨_, hu'.2.2⟩ : x) (SetLike.mem_coe.1 hc)
      rw [Subalgebra.smul_def, smul_eq_mul, show ((algebraMap Λ x c : x) : H.K)⁻¹ * algebraMap Λ H.K c = 1 from
        inv_mul_cancel₀ hu'.2.1] at this
      exact SetLike.mem_coe.2 this)
  have hle : IsLocalRing.maximalIdeal Λ ≤ (IsLocalRing.maximalIdeal x).comap (algebraMap Λ x) := by
    rw [hB.maxl, Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · have hpp := H.F.pπ x hxX
      rw [H.pe] at hpp
      exact hnu _ (by rw [map_natCast]; exact hpp)
    · exact hnu _ (H.boundaryContainsParameters x hxX i)
  have hδ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.dimAddPDegreeEq_of_isChartPoint_over_closedPoint hB H.K x ⟨ch.A, ch.chart, hxA⟩ fun c hc hu =>
    hle hc ((hb0.isU_iff (algebraMap Λ x c)).1 hu)
  have h := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.JacobianCriterion.JacobianDeterminant.dimAddPDegreeEq_unique hrank hδ
  rw [htr, Cardinal.toNat_natCast] at h
  omega

end

section
variable {Λ : Type u} [CommRing Λ] [IsLocalRing Λ] {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] [CharP κ p]
  {red : Λ →+* κ} {e m : ℕ} {s : Fin e → Λ} {t : Fin m → Λ} {φ : Λ →+* Λ}

theorem wedgeNorm_le_one {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O)
    {ξ : WittVector p O} (hξ : IsDistinguished V ξ) {n m : ℕ} (v : Fin m → Fin n → UntiltRing V ξ) : wedgeNorm V ξ v ≤ 1 :=
  Finset.sup_le fun _ _ => UntiltFieldNorm.untiltRingNorm_le_one V ξ (ChartDistanceProperties.untiltNormIsValuation V) hξ _

theorem lt_wedgeNorm_gradientVector (hB : FrobeniusLiftBase Λ p κ red s t φ) (D : Fin (e + m) → Derivation ℤ Λ Λ) (hD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.IsDualToCoordinates s t D)
    {S : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.EmbeddedPointData.{u} Λ p e t} {c : ℕ} {fd : DefiningForms S c}
    {b : Fin (S.N + 1)} {δ₀ : ℝ} (hδ0 : 0 < δ₀) (hδ1 : δ₀ ≤ 1) {w₀ : LocalSeminorm Λ S.K} (hb : IsCentredInChart S w₀ b)
    (hCB : ExistsMinorValuationGtWithNormPLtPow φ D S fd b δ₀ w₀)
    {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] (V : PerfectCompleteValuation p O) {ξ : WittVector p O} (hDist : IsDistinguished V ξ)
    (jΛ : Λ →+* WittVector p O) (bst : Fin (e + m) → O)
    (hj : ∀ i, jΛ (Fin.append s t i) = WittVector.teichmuller p (bst i)) (bs : Fin S.N → O) (q : Fin c → WittVector p O)
    (hval : ∀ G' : MvPolynomial (Fin S.N) Λ, (untiltNorm V ξ (teichmullerEval jΛ bs G') : ℝ) =
      w₀.v (S.e.ρ ⟨Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.evalAffineChart S.s b G', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation.evalAffineChart_mem_chart S hb G'⟩))
    (hq : ∀ k, teichmullerEval jΛ bs (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) = q k * ξ) :
    δ₀ < wedgeNorm V ξ (fun k => gradientVector V ξ (teichmullerEval jΛ bs) D (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) (q k)) := by
  have hCJ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.jacobianMinorNormLe Λ p κ red s t φ
  have hCC := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.frobeniusMinorNormLe Λ p κ red s t φ
  rcases hCB with ⟨hp, sel, y, hy, hv⟩ | ⟨hp, dF, hdF, sel, y, hy, hv, hpv⟩
  · have h1 := hCJ hB D hD O V S.N c jΛ bs ξ (fun k => Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) q sel (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) hDist
    have h2 := hval (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.jacobianMinor D (fun k => Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) sel)
    have hyy : y = ⟨_, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation.evalAffineChart_mem_chart S hb
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.jacobianMinor D (fun k => Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) sel)⟩ := Subtype.ext hy
    rw [← hyy] at h2
    have h3 : (untiltNorm V ξ (teichmullerEval jΛ bs (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.jacobianMinor D (fun k => Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) sel)) : ℝ) ≤
        (wedgeNorm V ξ (fun k => gradientVector V ξ (teichmullerEval jΛ bs) D (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) (q k)) : ℝ) := by
      exact_mod_cast h1
    linarith
  · have hpU : (untiltNorm V ξ (p : WittVector p O) : ℝ) = w₀.v (p : S.K) := by
      have h1 := hval (p : MvPolynomial (Fin S.N) Λ)
      have e1 : teichmullerEval jΛ bs (p : MvPolynomial (Fin S.N) Λ) = (p : WittVector p O) := map_natCast _ p
      have e2 : (⟨Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.evalAffineChart S.s b (p : MvPolynomial (Fin S.N) Λ), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation.evalAffineChart_mem_chart S hb _⟩ : S.e.η) =
          (p : S.e.η) := Subtype.ext (by simp [Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.evalAffineChart])
      rw [e1, e2, map_natCast] at h1
      exact h1
    have h2 := hval (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.frobeniusDerivativeMinor p D (fun k => Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) dF sel)
    have hyy : y = ⟨_, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation.evalAffineChart_mem_chart S hb
        (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.frobeniusDerivativeMinor p D (fun k => Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) dF sel)⟩ := Subtype.ext hy
    rw [← hyy] at h2
    have hlt : untiltNorm V ξ (p : WittVector p O) <
        untiltNorm V ξ (teichmullerEval jΛ bs (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.frobeniusDerivativeMinor p D (fun k => Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) dF sel)) := by
      have : (untiltNorm V ξ (p : WittVector p O) : ℝ) <
          untiltNorm V ξ (teichmullerEval jΛ bs (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.frobeniusDerivativeMinor p D (fun k => Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) dF sel)) := by
        rw [hpU, h2]
        have hδp : δ₀ ^ p ≤ δ₀ := pow_le_of_le_one hδ0.le hδ1 (Nat.Prime.ne_zero Fact.out)
        linarith
      exact_mod_cast this
    have h3 := hCC hB D hD O V S.N c jΛ bst bs ξ (fun k => Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) dF q sel (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) hDist
      hj hdF hq hlt
    have h4 := wedgeNorm_le_one V hDist (fun k => gradientVector V ξ (teichmullerEval jΛ bs) D (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) (q k))
    have h5 : wedgeNorm V ξ (fun k => gradientVector V ξ (teichmullerEval jΛ bs) D (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) (q k)) ^ p ≤
        wedgeNorm V ξ (fun k => gradientVector V ξ (teichmullerEval jΛ bs) D (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) (q k)) :=
      pow_le_of_le_one bot_le h4 (Nat.Prime.ne_zero Fact.out)
    have h6 : (untiltNorm V ξ (teichmullerEval jΛ bs (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PolydiscFrobeniusLift.frobeniusDerivativeMinor p D (fun k => Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) dF sel)) : ℝ) ≤
        wedgeNorm V ξ (fun k => gradientVector V ξ (teichmullerEval jΛ bs) D (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) (q k)) := by
      exact_mod_cast h3.trans h5
    linarith

end

section
variable (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ] [CharP κ p]
  (red : Λ →+* κ) {e m : ℕ} (s : Fin e → Λ) (t : Fin m → Λ) (φ : Λ →+* Λ)

theorem lowerBoundAtUntiltPoint : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.EquivariantResolutionOfWindows.LowerBoundAtUntiltPoint Λ p κ red s t φ := by
  intro hB D hD S c fd XT j hj H ym xm C hSt δ₀ hδ0 hδ1 b a' ha' w₀ hw₀C hb hCB w' hw' wH hwH hOE O _ _ _ V hU P hP
  classical
  have hSchwarzLemmaOnChart := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.schwarzLemmaOnChart Λ p κ red s t φ
  have hLL := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.WittVectorInstances.FrameOrder.UniformCokernelBound.existsChartLiftAndExpansion Λ p κ red s t φ
  have hPointwiseLowerBound := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.pointCriterion_of_isLocalRing Λ p κ red s t φ
  obtain ⟨hπeq, -, ⟨x, hxX, hxc⟩, htr, hch⟩ :=
    Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.liftPointProperties Λ p κ red s t φ hB S c fd XT j H ym xm C hSt w₀ hw₀C w' hw' wH hwH hOE
  have hL : w₀ ∈ S.F.normSphere := hSt.1.1 hw₀C
  have hπw : idealNorm H.F.X H.F.π wH = Real.exp (-1) := hπeq.trans hL.2
  have hx1 : (1 : H.K) ∉ H.F.π x :=
    one_not_mem_boundaryIdeal_of_idealNorm_lt_one hB H hxX hxc (by rw [hπw]; exact Real.exp_lt_one_iff.2 (by norm_num))
  have hyb := hch b hb x hxX hxc
  obtain ⟨ch, hxA, Lt, Yt, Tt, hLt, hYt, -, hK⟩ := ha' x hxX hx1 hyb
  have hPR : P.R = wH.R := hP.1.symm
  have hPv : ∀ f, P.seminorm f = wH.v f := fun f => (hP.2 f).symm
  have huc : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsCenter P x := ⟨hPR ▸ hxc.1, fun f hf => by rw [hPv]; exact hxc.2 f hf⟩
  have hAx : ch.A ≤ x := by obtain ⟨q, -, rfl⟩ := hxA; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.le_localizationAt ch.A q
  have hgx : (((∏ i, ch.xA i ^ ch.C.α i : ch.A)) : H.K) ∈ x := hAx (∏ i, ch.xA i ^ ch.C.α i).2
  have hvg : wH.v (((∏ i, ch.xA i ^ ch.C.α i : ch.A)) : H.K) = Real.exp (-1) := by
    rw [← idealNorm_eq_of_boundaryIdeal_eq_spanIn H.F hxX hxc hgx (ch.pi x hxA), hπw]
  have hIsU : IsUnitIn P.R (((∏ i, ch.xA i ^ ch.C.α i : ch.A)) : H.K) := by
    rw [hPR]; by_contra h
    have := (wH.supp _ (hxc.1 hgx)).2 h
    rw [hvg] at this; exact (Real.exp_pos _).ne' this
  obtain ⟨jl, τ₀, J, hl, hGG, hsp⟩ := hLL hB H.K O V H.F.π H.F.X ch P x hU hxA huc hx1 hIsU
  have hn : ch.n = e + m + S.N + 1 := dim_eq_of_mem_spec hB H hSt.2.1 ch hxX hxA hx1
  choose yY hyY hyA hYι using hYt
  set yv : Fin S.N → ch.A := fun i => ⟨ym.ρ (yY i), hyA i⟩ with hyv
  have hσG : ∀ G' : MvPolynomial (Fin S.N) Λ,
      ((MvPolynomial.aeval yv G' : ch.A) : H.K) = ym.ρ (MvPolynomial.aeval yY G') := by
    intro G'
    rw [← Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound.aeval_algHom_comp_eq (R := Λ) (A := ym.η) (B := H.K) ym.ρ yY G']
    have := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound.aeval_algHom_comp_eq (R := Λ) (A := ch.A) (B := H.K) ch.A.val yv G'
    simp only [Subalgebra.coe_val] at this
    rw [← this]
  have hcoe : ∀ G' : MvPolynomial (Fin S.N) Λ,
      ((MvPolynomial.aeval yY G' : ym.η) : S.KY) = Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.evalAffineChart S.s b G' := by
    intro G'
    have := Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.IdealNormLowerBound.aeval_algHom_comp_eq (R := Λ) (A := ym.η) (B := S.KY) ym.η.val yY G'
    simp only [Subalgebra.coe_val] at this
    rw [← this]; simp only [hyY]; rfl
  have hGk : ∀ k, Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.evalAffineChart S.s b (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) =
      MvPolynomial.aeval S.s (fd.P k) / S.s b ^ fd.d := by
    intro k
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation.eval_dehomogenize_eq_aeval_div S.s b (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation.coordinates_ne_zero S b),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation.aeval_div_eq_div_pow_of_isHomogeneous S.s (S.s b) (fd.hom k)]
  have hsη : ∀ i, S.s i / S.s b ∈ ym.η := fun i => by obtain ⟨y, hy, -⟩ := hyb i; rw [← hy]; exact y.2
  have hv0 : ∀ k : Fin c, k.val < j → MvPolynomial.aeval yv (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) = 0 := by
    intro k hk
    apply Subtype.ext
    rw [hσG, ZeroMemClass.coe_zero]
    refine hSt.2.2.2.2.2.1 k hk _ ?_
    rw [hcoe, hGk]
    exact Submodule.subset_span ⟨b, hsη, rfl⟩
  have hmemx : ∀ G' : MvPolynomial (Fin S.N) Λ, ym.ρ (MvPolynomial.aeval yY G') ∈ wH.R := fun G' => by
    rw [← hσG]; exact hxc.1 (hAx (MvPolynomial.aeval yv G').2)
  have hvw : ∀ G' : MvPolynomial (Fin S.N) Λ, P.seminorm ((MvPolynomial.aeval yv G' : ch.A) : H.K) =
      w₀.v (S.e.ρ ⟨Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.evalAffineChart S.s b G', Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation.evalAffineChart_mem_chart S hb G'⟩) := by
    intro G'
    rw [hPv, hσG]
    exact htr ⟨_, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation.evalAffineChart_mem_chart S hb G'⟩ (MvPolynomial.aeval yY G') (hcoe G') (hmemx G')
  have hX0 : ∀ k, S.e.ρ ⟨Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.evalAffineChart S.s b (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)),
      Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation.evalAffineChart_mem_chart S hb _⟩ = 0 := by
    intro k
    apply fd.onX k
    show Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.evalAffineChart S.s b (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) ∈ formIdeal S.s fd.d (fd.P k) S.e.η
    rw [hGk]
    refine Submodule.subset_span ⟨b, fun i => ?_, rfl⟩
    obtain ⟨R, -, -, hR⟩ := hb; obtain ⟨y, hy, -⟩ := hR i; rw [← hy]; exact y.2
  have hvP : ∀ k, P.seminorm ((MvPolynomial.aeval yv (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) : ch.A) : H.K) = 0 := fun k => by
    rw [hvw, hX0]; exact (w₀.supp 0 (Subalgebra.zero_mem _)).2 (fun h => h.2.1 rfl)
  have hBallGrowth := fun fI => exists_teichmullerEval_ballGrowthGe_wedgeNorm hB D hD hSchwarzLemmaOnChart hPointwiseLowerBound hU H.F.var ch fI P jl τ₀ J hl hGG hsp hIsU hj (by rw [hn])
    Lt Yt Tt yv hLt hYι hK (fun k => Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) hv0 hvP
  have hwedge : ∀ (jT : Λ →+* WittVector p O) (bst : Fin (e + m) → O) (bs : Fin S.N → O) (q : Fin c → WittVector p O),
      IsDistinguished V (MvPowerSeries.constantCoeff (J (ch.C.definingEquation p))) →
      (∀ i, jT (Fin.append s t i) = WittVector.teichmuller p (bst i)) →
      (∀ G' : MvPolynomial (Fin S.N) Λ, (untiltNorm V (MvPowerSeries.constantCoeff (J (ch.C.definingEquation p))) (teichmullerEval jT bs G') : ℝ) =
        P.seminorm ((MvPolynomial.aeval yv G' : ch.A) : H.K)) →
      (∀ k, teichmullerEval jT bs (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) = q k * MvPowerSeries.constantCoeff (J (ch.C.definingEquation p))) →
      δ₀ < wedgeNorm V (MvPowerSeries.constantCoeff (J (ch.C.definingEquation p)))
        (fun k => gradientVector V (MvPowerSeries.constantCoeff (J (ch.C.definingEquation p))) (teichmullerEval jT bs) D (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P k)) (q k)) :=
    fun jT bst bs q hD' hj' hv' hq' =>
      lt_wedgeNorm_gradientVector hB D hD hδ0 hδ1 hb hCB V hD' jT bst hj' bs q (fun G' => (hv' G').trans (hvw G')) hq'
  refine ⟨MvPolynomial.aeval yY (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P ⟨j, hj⟩)), by rw [hcoe, hGk], ?_, ?_⟩
  · intro h0
    obtain ⟨jT, bst, bs, q, hD', hj', hv', hq', hwz, -⟩ := hBallGrowth (fun _ => ∅)
    have h1 : MvPolynomial.aeval yv (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P ⟨j, hj⟩)) = 0 := by
      apply Subtype.ext; rw [hσG, h0, ZeroMemClass.coe_zero]
    have := hwedge jT bst bs q hD' hj' hv' hq'
    rw [hwz h1] at this
    norm_num at this
    linarith
  · intro fI hfI
    obtain ⟨jT, bst, bs, q, hD', hj', hv', hq', -, hEll⟩ := hBallGrowth fI
    have hfA : ∀ R ∈ spec ch.A, fI R =
        spanIn R {((MvPolynomial.aeval yv (Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.dehomogenize b (fd.P ⟨j, hj⟩)) : ch.A) : H.K)} := by
      intro R hR
      have hAR : ch.A ≤ R := by obtain ⟨q, -, rfl⟩ := hR; exact Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.InterpolatingIdeals.CenterValuationDimension.le_localizationAt ch.A q
      rw [hσG]
      refine hfI R (ch.sub hR) (fun i => ?_)
      refine Fin.succAboveCases b ?_ (fun k => ?_) i
      · exact ⟨1, by simp [div_self (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.AffineChartEvaluation.coordinates_ne_zero S b)], by rw [map_one]; exact R.one_mem⟩
      · exact ⟨yY k, hyY k, hAR (hyA k)⟩
    refine ballGrowthGe_mono (hEll _ rfl hfA) ?_
    have hw := hwedge jT bst bs q hD' hj' hv' hq'
    rw [hPv, hvg]
    exact mul_le_mul_of_nonneg_left hw.le (pow_nonneg (Real.exp_pos _).le _)

end

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.PowDivisibleLocus.DivisorConstruction.WedgeNormLowerBound
