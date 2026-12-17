import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.TiltChartPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.DoubleChartMoves.UnitDenominatorsAtCenter.AdjoinInverseExtension
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartPoint

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.GradedChartHypotheses.BaseMoveIdentityPrinciple Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions NNReal
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation IsDistinguished MonicPolynomialsHaveRoots)

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ} {K₀ KV : Type u} [Field K₀] [Algebra Λ K₀] [FaithfulSMul Λ K₀] [Field KV] [Algebra Λ KV]
  [FaithfulSMul Λ KV] [Algebra K₀ KV] [IsScalarTower Λ K₀ KV] {l : ℕ} {FV : EquivariantBoundaryVariety Λ KV l}
  {TD : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltProductData Vp Λ kb red KV t l FV} {ek : IsSurjectiveReductionWithKernel p red t} {F₀ : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.InvertibleBoundaryVariety Λ K₀ 0 p t} {N : ℕ}
  {X' : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.FrameOverBase F₀.toEquivariantBoundaryVariety l KV} {V : PointSpace Λ KV}
  {KY : Type u} [Field KY] [Algebra kb KY]

theorem chartTransition_sub_mem_span_tiltUniformizer [CharP kb p] (hInj : BaseMovesCloseUnique Λ) (hTrans : BaseMovesCloseSymmTrans Λ) (hTr : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LiesUnderOfAgree Vp Λ kb)
    (hX : FV.X = V) (hG : FV.G = X'.F.G) (hπ : FV.π = pullback X'.F.X X'.F.π) (hp : FV.p = p) (hN : 1 ≤ N)
    (hF₀ : F₀.p = p) (hbase : Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.IsBase F₀.toEquivariantBoundaryVariety (some N)) (hloc : ExistsWittBase p red t)
    (hac : MonicPolynomialsHaveRoots Vp) (hstd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.StandingHypotheses p F₀ X' V Vp N)
    (G : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.LinkedChartGeometry TD ek F₀ N X' V KY) (i i' a : Fin G.m)
    (φi : (G.L i).doubleChart.D.Rb →+* O) (φi' : (G.L i').doubleChart.D.Rb →+* O)
    (hag : ∀ (x : (G.L i).doubleChart.D.Rb) (x' : (G.L i').doubleChart.D.Rb), (x : TD.Kb) = x' → φi x = φi' x')
    (hne : φi (G.L i).doubleChart.D.πRb ≠ 0) (hlt : Vp.v (φi (G.L i).doubleChart.D.πRb) < 1)
    (hDL : IsDVRLike Vp φi (G.L i).doubleChart.D.πRb (∑ k, TD.α k)) (hDL' : IsDVRLike Vp φi' (G.L i').doubleChart.D.πRb (∑ k, TD.α k))
    (P : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint Vp Λ KV t) (j : (G.L i).tauData.c.S →+* WittVector p O) (τ : Fin (G.L i).tauData.c.n → O)
    (hP : P ∈ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.untiltTube X'.F V) (hlift : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.IsChartLift (G.L i).tauData.c (AlgHom.id Λ KV) P j τ)
    (hUnd : (G.L i).LiesUnder φi j τ)
    (d : (G.L i).tauData.c.S) (Jn : Matrix (Fin (G.L i').tauData.cB.n) (Fin (G.L i).tauData.cB.n) (G.L i).tauData.c.S) (m : ℕ)
    (hJ : IsBaseTransitionMatrix (G.L i).tauData (G.L i').tauData d Jn m) (hunit : IsUnit (j d))
    (γ : Fin (G.L a).tauData.cB.n → O) (c' : Fin (G.L i').tauData.cB.n) :
    WittVector.constantCoeff (j d) ^ m * (∑ k, φi' (G.r i' a c' k) * γ k) -
      ∑ c, WittVector.constantCoeff (j (Jn c' c)) * (∑ k, φi (G.r i a c k) * γ k) ∈
      Ideal.span {φi (G.L i).doubleChart.D.πRb} := by
  classical
  let hb : TD.AAb := (G.L a).doubleChart.hb
  let x : (G.L i).doubleChart.D.Rb := ⟨hb, tiltChartAlgebra_le_tiltAffineRing (G.L i).doubleChart hb.2⟩
  let x' : (G.L i').doubleChart.D.Rb := ⟨hb, tiltChartAlgebra_le_tiltAffineRing (G.L i').doubleChart hb.2⟩
  have hxx : φi x = φi' x' := hag x x' rfl
  have hπ' : φi (G.L i).doubleChart.D.πRb = φi' (G.L i').doubleChart.D.πRb := hag _ _ (tiltUniformizer_coe_eq G i i')
  have hne' : φi' (G.L i').doubleChart.D.πRb ≠ 0 := hπ' ▸ hne
  have hlt' : Vp.v (φi' (G.L i').doubleChart.D.πRb) < 1 := hπ' ▸ hlt
  have hR := G.rho.2.2 i a φi hne hlt hDL x rfl
  have hR' := G.rho.2.2 i' a φi' hne' hlt' hDL' x' rfl
  by_cases hv : Vp.v (φi x) = 1
  swap
  · have h0 := hR.1 hv
    have h0' := hR'.1 (hxx ▸ hv)
    rw [← hπ'] at h0'
    exact Ideal.sub_mem _
      (Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (h0' c' k)))
      (Ideal.sum_mem _ fun c _ => Ideal.mul_mem_left _ _ (Ideal.sum_mem _ fun k _ => Ideal.mul_mem_right _ _ (h0 c k)))
  have hu_x : IsUnit (φi ⟨(hb : TD.Kb), tiltChartAlgebra_le_tiltAffineRing (G.L i).doubleChart hb.2⟩) := isUnit_of_v_eq_one Vp _ hv
  obtain ⟨φ0, hφ0⟩ := ChartPointExtension.exists_ringHom_adjoinInverse_of_isUnit kb TD.Kb TD.AAb (G.L i).doubleChart.D.Rb (tiltChartAlgebra_le_tiltAffineRing _) hb hb.2 φi (fun _ => hu_x)
  let φa : (G.L a).doubleChart.D.Rb →+* O := φ0.comp (Subalgebra.inclusion (le_of_eq (G.L a).doubleChart.hRb)).toRingHom
  have hagA : ∀ (z : (G.L a).doubleChart.D.Rb) (y : (G.L i).doubleChart.D.Rb), (z : TD.Kb) = y → φa z = φi y := fun z y h =>
    ringHom_apply_eq_of_coe_eq TD.AAb (G.L i).doubleChart.D.Rb (tiltChartAlgebra_le_tiltAffineRing _) (hb : TD.Kb) hb.2 (G.L a).doubleChart.hb_ne φi hu_x φ0 hφ0 _ y h
  have hag_ai : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.AgreeOnTiltChart (G.L a) (G.L i) φa φi := fun y z w hz hw => hagA z w (hz.trans hw.symm)
  have hag_ai' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.AgreeOnTiltChart (G.L a) (G.L i') φa φi' := fun y z w hz hw =>
    (hagA z ⟨y, tiltChartAlgebra_le_tiltAffineRing _ y.2⟩ hz).trans (hag _ _ hw.symm)
  have hag_i'i : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas.ChartGluingConditions.AgreeOnTiltChart (G.L i') (G.L i) φi' φi := fun y z w hz hw => (hag w z (hw.trans hz.symm)).symm
  obtain ⟨ja, τa, hla, hUa⟩ := hTr red t FV TD ek F₀ N X' V hX hG hπ hp hN hF₀ hbase hloc hac hstd (G.L a) (G.L i)
    φa φi hag_ai hne hlt P j τ hP hlift hUnd
  obtain ⟨j2, τ2, hl2, hU2⟩ := hTr red t FV TD ek F₀ N X' V hX hG hπ hp hN hF₀ hbase hloc hac hstd (G.L i') (G.L i)
    φi' φi hag_i'i hne hlt P j τ hP hlift hUnd
  have M1 := hR.2 φa hag_ai P ja τa j τ hP hla hlift hUa hUnd γ
  have M2 := hR'.2 φa hag_ai' P ja τa j2 τ2 hP hla hl2 hUa hU2 γ
  rw [← hxx] at M2
  have hϖ : Vp.v (∏ c, τa c ^ (G.L a).tauData.c.C.α c) = Vp.v (∏ c, τ c ^ (G.L i).tauData.c.C.α c) := by
    rw [← hUa.1, ← hUnd.1, hagA _ _ (tiltUniformizer_coe_eq G a i)]
  have T1 := (hTrans K₀ KV p kb red t F₀ N X' V O Vp hN hF₀ hbase hloc hac hstd _ _ _ _ _ _ (G.L a).tauData (G.L i).tauData
    (G.L i').tauData P ja τa j τ j2 τ2 (fun k => φi x ^ G.M'' * γ k) (fun c => ∑ k, φi (G.r i a c k) * γ k)
    (fun c => ∑ k, φi' (G.r i' a c k) * γ k) hP hla hlift hl2).1 M1
  rw [hϖ] at T1 M2
  have M12 := (hTrans K₀ KV p kb red t F₀ N X' V O Vp hN hF₀ hbase hloc hac hstd _ _ _ _ _ _ (G.L i).tauData (G.L a).tauData
    (G.L i').tauData P j τ ja τa j2 τ2 (fun c => ∑ k, φi (G.r i a c k) * γ k) (fun k => φi x ^ G.M'' * γ k)
    (fun c => ∑ k, φi' (G.r i' a c k) * γ k) hP hlift hla hl2).2 T1 M2
  obtain ⟨ū, hū⟩ := hunit.map (WittVector.constantCoeff (p := p) (R := O))
  let β' : Fin (G.L i').tauData.cB.n → O := fun c' =>
    ((ū⁻¹ : Oˣ) : O) ^ m * ∑ c, WittVector.constantCoeff (j (Jn c' c)) * (∑ k, φi (G.r i a c k) * γ k)
  have hinv : ∀ z : O, (ū : O) ^ m * (((ū⁻¹ : Oˣ) : O) ^ m * z) = z := fun z => by
    rw [← mul_assoc, ← mul_pow, Units.mul_inv, one_pow, one_mul]
  have hc : ∀ c', WittVector.constantCoeff (j d) ^ m * β' c' -
      ∑ c, WittVector.constantCoeff (j (Jn c' c)) * (∑ k, φi (G.r i a c k) * γ k) ∈
      Ideal.span {∏ c, τ c ^ (G.L i).tauData.c.C.α c} := fun c' => by
    simp only [β']; rw [← hū, hinv, sub_self]; exact Ideal.zero_mem _
  have MJ : BaseMovesClose (G.L i).tauData (G.L i').tauData j j2 (fun c => ∑ k, φi (G.r i a c k) * γ k) β'
      (Vp.v (∏ c, τ c ^ (G.L i).tauData.c.C.α c)) :=
    fun jb jb' a1 a2 a3 a4 Q τb j'' τ'' a5 a6 =>
      hJ hac P j τ j2 τ2 hlift hl2 hunit _ β' hc jb jb' a1 a2 a3 a4 Q τb j'' τ'' a5 a6
  have hI := hInj K₀ KV p kb red t F₀ N X' V O Vp hN hF₀ hbase hloc hac hstd _ _ _ _ (G.L i).tauData (G.L i').tauData P j τ j2 τ2
    (fun c => ∑ k, φi (G.r i a c k) * γ k) β' (fun c => ∑ k, φi' (G.r i' a c k) * γ k) hP hlift hl2 MJ M12 c'
  rw [← span_singleton_eq_of_v_eq Vp hUnd.1] at hI
  have e : (ū : O) ^ m * (∑ k, φi' (G.r i' a c' k) * γ k) -
      ∑ c, WittVector.constantCoeff (j (Jn c' c)) * (∑ k, φi (G.r i a c k) * γ k) =
      -((ū : O) ^ m * (β' c' - ∑ k, φi' (G.r i' a c' k) * γ k)) := by
    rw [mul_sub, hinv]; ring
  rw [← hū, e]
  exact neg_mem (Ideal.mul_mem_left _ _ hI)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.ChartCompatibility.TiltChartPoint
