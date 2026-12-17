import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.DistancePreservation
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JacobianChartConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogLiftAndSncTheorems
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.NewtonLiftUntilt
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrincipalBoundaryCenterCondition
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TeichmullerLift.TeichmullerLift
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltChartAndSncConditions
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.TiltEmbedding
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.DoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.FormallyEtaleDoubleCharts
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TeichmullerCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPairsWithGenerators
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointLiftSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.TiltPointOfChartTilt
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.ChartDistUltrametricSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChart
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.LogChartHom
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltBasic
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltChartTheoremsSupplement
import Desingularization.LogResolution.ResolutionOverIntegers.UntiltBalls.UntiltNormTheorems
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.NewtonLift
set_option synthInstance.maxHeartbeats 400000
section
section
open IsLocalRing
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.exists_newtonLift (V : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.PerfectCompleteValuation p O) (hAC : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.MonicPolynomialsHaveRoots V) {Λ K kb Kb : Type u} [CommRing Λ] [Field K]
    [Algebra Λ K] [FaithfulSMul Λ K] [CommRing kb] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
    [Algebra Λ (WittVector p O)] [Algebra kb O] (hTC : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.CenterLeIffTiltCenterLeOfPrincipalBoundary V Λ kb)
    {jj : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K jj) (Fb : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety kb Kb jj) (red : Λ →+* kb) (D : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FormallyEtaleDoubleChart (p := p) Λ K kb Kb)
    (T : Finset K) (Tb : Finset Kb) (P : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τP : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (R : Subalgebra Λ K) (Rb : Subalgebra kb Kb)
    (hset : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsMatchedCenterSetting V F Fb red D T Tb P τP R Rb)
    {S' : Type u} [CommRing S'] (C' : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChart D.n S') (L : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p D.C C')
    (Lb : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.LogChartHom p (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart D.C) (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltChart C')) (A' : Subalgebra kb Kb) (σ' : S' →+* A') (z : Ideal S')
    (δ : Fin D.n → ℕ) (f₀ : Kb) (Del : S') (μ : Fin D.n → ℕ) (hS1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltJacobianChart V D Tb Rb C' L Lb A' σ' z δ f₀ Del μ)
    (P' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.UntiltPoint V Λ K) (τP' : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TiltPoint V kb Kb) (R' : Subalgebra Λ K) (Rb' : Subalgebra kb Kb) (hCU : D.Corresponds V P' τP')
    (hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfUntiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.R) (fun R'' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R'' (T : Set K))) P' R')
    (hT : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsCenterOfTiltPoint (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.normalizedBlowup (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spec D.Rb) (fun R'' => _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R'' (Tb : Set Kb))) τP' Rb') (hRR : R ≤ R') :
    ∃ (j : D.S →+* WittVector p O) (j' : S' →+* WittVector p O) (τ' : Fin D.n → O), D.IsChartLiftOf V P' j ∧
      _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsPointLift V C' j' τ' ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.IsDistinguished V (j' (C'.equation p)) ∧
      Ideal.span {j (D.C.equation p)} = Ideal.span {j' (C'.equation p)} ∧
      (∀ s, j s - j' (L.Φ s) ∈ Ideal.span {j' (C'.equation p)}) ∧
      (∀ m, m ∉ z → _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' m) = 1) ∧
      (∀ l ∈ C'.xs, (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (C'.coord l)) : ℝ) = τP'.seminorm ((σ' (C'.coord l) : A') : Kb)) := by
  classical
  have hN := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  haveI : IsDomain O := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTiltPointOfChartTilt.isDomain V
  obtain ⟨hιbij, hιbbij, -, hCR, hRX, hCRb, hRbX, hred, hRC, hπ, hπb, hMP, hCUP, hUP, hTP⟩ := hset
  obtain ⟨⟨hpack, -⟩, hJac, -, -, hμ0, -, hnorms⟩ := hS1
  obtain ⟨-, -, -, -, hsurj, hker, hσΦ, -, -, hpz, -, -, hNonU, -, -, -, -, -, -, ⟨hAR, -, -, -⟩, -⟩ := hpack
  have hRbRb' : Rb ≤ Rb' := (hTC hAC K Kb jj F Fb red D T Tb hCR hRX hCRb hRbX hred hRC hπ hπb hMP P' P τP' τP R' R
    Rb' Rb hCU hCUP hU hUP hT hTP).1 hRR
  obtain ⟨-, w', hOver, hcent⟩ := hT
  have hA'R : A' ≤ τP'.R := fun x hx => hOver.1 ▸ hcent.1 (hRbRb' (hAR hx))
  have hv : ∀ x ∈ A', τP'.seminorm x ≤ 1 := fun x hx => by
    rw [← hOver.2]; exact (hcent.2 x (hRbRb' (hAR hx))).1
  set e := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.tiltEmbedding V τP' A' hA'R hv with he
  set σ₁ : S' →+* O := e.comp σ' with hσ₁
  have hσv : ∀ s, τP'.seminorm ((σ' s : A') : Kb) = (V.v (σ₁ s) : ℝ) := fun s => _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.v_tiltEmbedding V τP' A' hA'R hv (σ' s)
  obtain ⟨j, τ, hjP, hτP, hcorr⟩ := hCU
  obtain ⟨hτR, -, hτtilt, hτη⟩ := hτP
  have hjP0 := hjP
  have hτeq : σ₁.comp L.Φ = τ := by
    ext s
    obtain ⟨x, hx⟩ := hιbbij.2 (Ideal.Quotient.mk _ s)
    have h1 := hσΦ s x hx
    apply _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsChartFormOfTiltPoint.inj
    rw [RingHom.comp_apply, hσ₁, RingHom.comp_apply, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.algebraMap_tiltEmbedding, ← hτη x s hx.symm]
    congr 1
    exact Subtype.ext h1
  have hxal : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ = _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' σ₁ * σ₁ L.wπ := by
    rw [← hτeq]
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
    have := congrArg σ₁ L.hπ
    simp only [map_prod, map_pow, map_mul, RingHom.comp_apply] at this ⊢
    exact this
  have hwπ : V.v (σ₁ L.wπ) = 1 := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.v_eq_one_of_isUnit V (L.wπ_unit.map σ₁)
  have hvx : V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer C' σ₁) = V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) := by rw [hxal, map_mul, hwπ, mul_one]
  have htilt : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsTiltPoint V C' σ₁ := by
    refine ⟨fun h0 => hτtilt.1 (by rw [hxal, h0, zero_mul]), by rw [hvx]; exact hτtilt.2⟩
  have hc0 : ∀ l ∈ C'.xs, σ₁ (C'.coord l) ≠ 0 := by
    intro l hl h0
    apply htilt.1
    unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer
    exact Finset.prod_eq_zero (Finset.mem_univ l) (by rw [h0, zero_pow (Nat.one_le_iff_ne_zero.1 (C'.α_pos l hl))])
  obtain ⟨j₁, hT1, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.exists_unique_teichmuller_lift (p := p) (O := O) D.n S' C' σ₁
  obtain ⟨hL1, hD1⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.teichmuller_lift_isPointLift V D.n S' C' σ₁ j₁ htilt hT1
  have hc1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V C' j₁ σ₁ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.corresponds_of_isTeichmullerLift V hAC htilt hT1
  have hc1Φ : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.Corresponds V D.C (j₁.comp L.Φ) τ := by
    rw [← hτeq]; exact _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.correspondencePullsBackAlongLogLift V D.n D.n D.S S' hAC D.C C' L j₁ _ σ₁ hL1 hD1 hc1
  obtain ⟨τa, hLa⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.exists_isPointLift_comp V L hL1
  have hDa := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V D.n D.S D.C _ τa hLa
  obtain ⟨hjR, -, ⟨τb, hLb⟩, hDb, hspj, hηj⟩ := hjP
  obtain ⟨hiff, hmax⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.correspondencePreservesDist V D.S hAC D.C (j₁.comp L.Φ) j τa τb τ τ hLa hLb hDa hDb hc1Φ hcorr
  obtain ⟨hsc, hdv1⟩ := hiff.2 ⟨fun s => by simp, by rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.tiltChartDist_self]; norm_num⟩
  have hdvle : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V D.C (j₁.comp L.Φ) j ≤ V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) := by
    have := hmax hsc hdv1
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.tiltChartDist_self, max_eq_right zero_le'] at this
    exact le_of_max_le_left this.le
  obtain ⟨hDelμ, hαμ⟩ := hnorms C' (Or.inl rfl) j₁ _ hL1 hD1
  have hteq : ∀ l, j₁ (C'.coord l) - WittVector.teichmuller p (σ₁ (C'.coord l)) ∈ Ideal.span {j₁ (C'.equation p)} :=
    fun l => by
      rw [hT1.2 l, sub_self]; exact Ideal.zero_mem _
  have hmono := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ChartDistance.untiltNorm_apply_prod_pow_coord V hD1 hteq
  have hα1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₁ (C'.equation p)) (j₁ (∏ l, C'.coord l ^ C'.α l)) = V.v (_root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer D.C τ) := by
    rw [hmono, ← hvx]; unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.tiltUniformizer; simp [map_prod, map_pow]
  have hDelpos : 0 < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₁ (C'.equation p)) (j₁ Del) := by
    rw [hDelμ, hmono]
    refine pos_iff_ne_zero.2 (fun h0 => ?_)
    have h0' := V.eq_zero _ h0
    simp only [map_prod, map_pow] at h0'
    obtain ⟨l, -, hl⟩ := Finset.prod_eq_zero_iff.1 h0'
    by_cases hlx : l ∈ C'.xs
    · exact hc0 l hlx (pow_eq_zero_iff'.1 hl).1
    · rw [hμ0 l hlx, pow_zero] at hl; exact one_ne_zero hl
  have hdist : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V D.C (j₁.comp L.Φ) j : ℝ) < (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₁ (C'.equation p)) (j₁ Del) : ℝ) ^ 2 := by
    have : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V D.C (j₁.comp L.Φ) j < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₁ (C'.equation p)) (j₁ Del) ^ 2 := by
      rw [hDelμ]; exact hdvle.trans_lt (hα1 ▸ hαμ)
    exact_mod_cast this
  have hDel := hJac D.C C' L (Or.inl ⟨rfl, rfl, HEq.rfl⟩)
  obtain ⟨j', τ', hL', hsp', hcg', hsc', hdv'⟩ :=
    _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.existsNewtonLiftUntilt V D.n D.S S' hAC D.C C' L Del hDel j₁ _ hL1 hD1 j τb hLb hDb hsc hdist
  have hD' := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.equationAtLiftIsDistinguished V D.n S' C' j' τ' hL'
  refine ⟨j, j', τ', hjP0, hL', hD', hsp'.symm, fun s => ?_, fun m hm => ?_, fun l hl => ?_⟩
  · rw [hsp']
    have := Ideal.neg_mem_iff (I := Ideal.span {j (D.C.equation p)}) |>.2 (hcg' s)
    rwa [neg_sub] at this
  · have hU : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb ((σ' m : A') : Kb) := by
      by_contra hnu
      obtain ⟨s, hs, hse⟩ := (hNonU (σ' m)).1 ⟨hAR (σ' m).2, hnu⟩
      have hk : m - s ∈ RingHom.ker σ' := by rw [RingHom.mem_ker, map_sub, hse, sub_self]
      rw [hker] at hk
      have hp : Ideal.span {(p : S')} ≤ z := Ideal.span_le.2 (Set.singleton_subset_iff.2 hpz)
      exact hm (by simpa using z.add_mem (hp hk) hs)
    have hU' : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn Rb' ((σ' m : A') : Kb) := ⟨hRbRb' hU.1, hU.2.1, hRbRb' hU.2.2⟩
    have hw1 : w'.v ((σ' m : A') : Kb) = 1 :=
      le_antisymm (hcent.2 _ hU'.1).1 (not_lt.1 fun h => ((hcent.2 _ hU'.1).2.1 h) hU')
    have hσm : V.v (σ₁ m) = 1 := by
      have := hσv m
      rw [← hOver.2, hw1] at this
      exact_mod_cast this.symm
    refine _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.untiltNorm_eq_one_of_v_constantCoeff V hD' (j' m) ?_
    have hcc1 : WittVector.constantCoeff (j₁ m) = σ₁ m := by
      rw [← hT1.1]; rfl
    have hsplit : WittVector.constantCoeff (j' m) =
        σ₁ m + WittVector.constantCoeff (j' m - j₁ m) := by
      rw [map_sub, hcc1]; ring
    rw [hsplit, Valuation.map_add_eq_of_lt_left _ (by rw [hσm]; exact hsc' m), hσm]
  · have hu1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₁ (C'.equation p)) (j₁ Del) ≤ 1 := (hN _ hD1).2.2.2.2.2.1 _
    have hdvlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C' j₁ j' < 1 := by
      have h1 : (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.chartDist V C' j₁ j' : ℝ) * (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₁ (C'.equation p)) (j₁ Del) : ℝ) <
          (_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₁ (C'.equation p)) (j₁ Del) : ℝ) * 1 := by
        calc _ ≤ _ := hdv'
          _ < _ := hdist
          _ ≤ _ := by rw [sq]; exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu1) (by positivity)
      have hpos : (0 : ℝ) < _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j₁ (C'.equation p)) (j₁ Del) := by exact_mod_cast hDelpos
      rw [mul_comm] at h1
      exact_mod_cast lt_of_mul_lt_mul_left h1 hpos.le
    have hvpos : 0 < V.v (σ₁ (C'.coord l)) := pos_iff_ne_zero.2 (fun h => hc0 l hl (V.eq_zero _ h))
    have hterm := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_coord_sub_le_chartDist_mul V hN hD' hL1 l
    have hnu : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius V C' (fun i => σ₁ (C'.coord i)) l = V.v (σ₁ (C'.coord l)) := by
      unfold _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.coordRadius; rw [if_pos hl]
    rw [hnu] at hterm
    have hj1 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j₁ (C'.coord l)) = V.v (σ₁ (C'.coord l)) := by
      rw [hT1.2 l]; exact (hN _ hD').1 _
    have hlt : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j' (C'.coord l) - j₁ (C'.coord l)) <
        _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltNorm V (j' (C'.equation p)) (j₁ (C'.coord l)) := by
      rw [hj1]
      calc _ ≤ _ := hterm
        _ < 1 * V.v (σ₁ (C'.coord l)) := mul_lt_mul_of_pos_right hdvlt hvpos
        _ = _ := one_mul _
    rw [_root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceUltrametric.untiltNorm_eq_of_sub_lt V hN hD' _ _ hlt, hj1, hσv]

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.UntiltSncDataOfTiltJacobianChart.NewtonLift
