import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairWithReduction
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart  Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : PerfectCompleteValuation p O) {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
  {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
  {m : ℕ} {t : Fin m → Λ} {jj : ℕ} (T : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.TiltPairWithChartBasis V Λ K kb Kb t jj)
  {red₀ : Λ →+* kb} {e₀ : ℕ} {s₀ : Fin e₀ → Λ} {φ : Λ →+* Λ}

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_chart_tilt_pow_eq_iSup_of_pow_eq_idealNorm (hBd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s₀ t φ) (hAC : MonicPolynomialsHaveRoots V) (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb)
    (hOf : SeminormPointLiftsToUntiltPoint Λ t kb p) (hLU : ExistsChartLiftOfUntiltPoint V Λ K kb Kb hBd)
    (hEveryPointCorrespondsToTilt : ∀ (n : ℕ) (S : Type u) [CommRing S], EveryPointCorrespondsToTilt V n S) (hTPt : ExistsTiltPointOfChartPoint V Λ K kb Kb)
    (hTeichmullerLiftIsChartLift : ∀ (n : ℕ) (S : Type u) [CommRing S], TeichmullerLiftIsChartLift V n S)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], CorrespondenceIffNearTeichmullerLift V n S)
    (hTL : ∀ (n : ℕ) (S : Type u) [CommRing S], ExistsUniqueTeichmullerLift (p := p) (O := O) n S) (hUL : ExistsUntiltPointOfLiftOfBoundaryParameters V Λ K kb Kb hBd)
    (hBΛ : ChartAxioms Λ) (hVΛ : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ) (hBk : ChartAxioms kb) (hPk : ValuativePointProperties kb)
    (hExt : IdealNormGeneratedOnChart Λ) (hTC : RationalIdealNormTransferInChart V Λ K kb Kb hBd) {O' : PointSpace Λ K} {Ob : PointSpace kb Kb}
    (hOC : T.OpensCorrespond O' Ob) (G : UntiltPoint V Λ K t → ℝ) (Gb : TiltPoint V kb Kb → ℝ) (M : ℕ)
    (hGb : ∀ P τP, T.Corresponds P τP → Gb τP = G P) (hPi : ∀ P r, T.IsUniformizerNorm P r → r ^ M ≤ G P ∧ G P ≤ 1)
    (hBall : ∀ P Q r, T.IsUniformizerNorm P r → T.InClosedBall P Q r → G Q = G P)
    {d : ℕ} {J : IdealSheaf Λ K} (hd : 0 < d) (hJi : IsCoherentIdeal O' J) (hJc : IsCosupportedIn O' J (pullback T.F.X T.F.π))
    (hJ : ∀ (P : UntiltPoint V Λ K t) (w : LocalSeminorm Λ K), P.LiesOver w → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F O' → G P ^ d = idealNorm O' J w)
    {Rb : Subalgebra kb Kb} (hRb : Rb ∈ Ob) (hb : (1 : Kb) ∉ pullback T.Fb.X T.Fb.π Rb) :
    ∃ D ∈ T.ch, Rb ∈ spec D.Rb ∧ spec D.Rb ⊆ Ob ∧ ∃ (d' : ℕ) (Tb : Finset Kb), 0 < d' ∧ (∀ f ∈ Tb, f ∈ D.Rb) ∧
      IsCosupportedIn (spec D.Rb) (fun R' => spanIn R' (Tb : Set Kb)) (pullback T.Fb.X T.Fb.π) ∧
      ∀ τP τ, D.IsChartForm V τP τ → Gb τP ^ d' = ⨆ f ∈ Tb, τP.seminorm f := by
  classical
  obtain ⟨D, hD, hRbD, hsub⟩ := T.basisb Rb (hOC.2.1.1 hRb) hb Ob hOC.2.1 hRb
  have hU := boundaryTube_subset_of_tilt_spec_subset V T hBd hAC hF1 hOf hLU hEveryPointCorrespondsToTilt hTPt hBΛ hVΛ hIΛ hPk hOC hD hsub
  obtain ⟨Tset, hTsub, hTeq⟩ := hExt K jj T.F O' D.R J hOC.1 (T.chR D hD).1 (T.chR D hD).2.1 hJi hJc hU
  let T0 : Finset D.R := Tset.subtype (· ∈ D.R)
  have hT0 : T0.map (Function.Embedding.subtype _) = Tset := by
    rw [Finset.subtype_map]; exact Finset.filter_true_of_mem hTsub
  have hform : ∀ (P : UntiltPoint V Λ K t) j, D.IsChartLift V P j → G P ^ d = ⨆ f ∈ T0, P.seminorm (f : K) := by
    intro P j hj
    obtain ⟨P', w, hj', hov, hw⟩ := exists_mem_boundaryTube_of_isChartLift V T hBΛ hVΛ hIΛ hPΛ hD hj
    have hGG : G P' = G P := hBall P P' _ ⟨D, hD, j, hj, rfl⟩
      ⟨D, hD, j, j, hj, hj', isNear_self V D.C j, by rw [chartDistance_self, NNReal.coe_zero]; exact NNReal.coe_nonneg _⟩
    rw [← hGG, hJ P' w hov (hU hw), hTeq w hw, ← hT0, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_finset_map _ _ _ (fun b => w.nonneg b)]
    refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_congr _ _ _ (fun f _ => ?_)
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ι f)
    show w.v (f : K) = P.seminorm (f : K)
    rw [hov.2, seminorm_affineRing_eq_untiltNorm_of_isChartLift V D P' j hj' f s hs, seminorm_affineRing_eq_untiltNorm_of_isChartLift V D P j hj f s hs]
  obtain ⟨d', Tb0, hd', hTb0⟩ := (hTC hAC T.red D G Gb M T.red_onto (T.compat D hD)
    (fun P τP h => hGb P τP ⟨D, hD, h⟩) (fun P j h => hPi P _ ⟨D, hD, j, h, rfl⟩)
    (fun P P' j j' h h' hs hdv => (hBall P P' _ ⟨D, hD, j, h, rfl⟩
      ⟨D, hD, j, j', h, h', hs, by exact_mod_cast hdv⟩).symm)).1 ⟨d, T0, hd, hform⟩
  refine ⟨D, hD, hRbD, hsub, d', insert (((D.πRb : D.Rb) : Kb) ^ (M * d')) (Tb0.map (Function.Embedding.subtype _)),
    hd', ?_, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact pow_mem (D.πRb).2 _
    · obtain ⟨g, -, rfl⟩ := Finset.mem_map.1 hf; exact g.2
  · intro R hR f hf
    rw [(T.chRb D hD).2.2 R hR] at hf
    have hf' : f ∈ Submodule.span R {((D.πRb : D.Rb) : Kb)} := hf
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf'
    have hπR : ((D.πRb : D.Rb) : Kb) ∈ R := (hBk.spec_iff.1 hR).2.1 (D.πRb).2
    refine ⟨?_, M * d', ?_⟩
    · rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem c.2 hπR
    · apply Submodule.subset_span
      have h1 : ((D.πRb : D.Rb) : Kb) ^ (M * d') ∈
          Submodule.span R ((insert (((D.πRb : D.Rb) : Kb) ^ (M * d')) (Tb0.map (Function.Embedding.subtype _)) :
            Finset Kb) : Set Kb) :=
        Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
      have h2 := Submodule.smul_mem _ (c ^ (M * d')) h1
      rw [Subalgebra.smul_def, smul_eq_mul] at h2
      rw [Subalgebra.smul_def, smul_eq_mul, mul_pow]
      simpa [spanIn] using h2
  · intro τP τ hτ
    have hnn : ∀ b, 0 ≤ τP.seminorm b := tiltPoint_seminorm_nonneg V τP
    have hkey : τP.seminorm (((D.πRb : D.Rb) : Kb) ^ (M * d')) = (V.v (boundaryMonomialAt D.C τ) : ℝ) ^ (M * d') := by
      have := seminorm_tiltAffineRing_eq_of_isChartForm V D τP τ hτ (D.πRb ^ (M * d')) ((∏ i, D.C.coord i ^ D.C.α i) ^ (M * d'))
        (by rw [map_pow, map_pow, D.hπb]; rfl)
      rw [map_pow, map_pow] at this
      have hx : τ (∏ i, D.C.coord i ^ D.C.α i) = boundaryMonomialAt D.C τ := by simp [boundaryMonomialAt, map_prod, map_pow]
      rw [hx] at this
      push_cast at this
      exact this
    have hpow : τP.seminorm (((D.πRb : D.Rb) : Kb) ^ (M * d')) ≤ ⨆ f ∈ Tb0.map (Function.Embedding.subtype _), τP.seminorm f := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_finset_map _ _ _ hnn]
      change _ ≤ ⨆ f ∈ Tb0, τP.seminorm (f : Kb)
      rw [← hTb0 τP τ hτ, hkey, pow_mul]
      exact pow_le_pow_left₀ (by positivity) (boundaryMonomial_pow_le_and_pos_of_isChartForm V T hBd hAC hTL hTeichmullerLiftIsChartLift hCB hUL G Gb M hGb hPi hD hτ).1 d'
    rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_insert_eq_of_le _ _ hnn _ hpow, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_finset_map _ _ _ hnn]
    exact hTb0 τP τ hτ

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_chart_pow_eq_iSup_of_tilt_pow_eq_idealNorm (hBd : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s₀ t φ) (hAC : MonicPolynomialsHaveRoots V) (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb)
    (hTP : ExistsTiltPointOfTubePoint V kb) (hChartFormOfTilt : ExistsChartFormOfTiltPoint V Λ K kb Kb)
    (hTL : ∀ (n : ℕ) (S : Type u) [CommRing S], ExistsUniqueTeichmullerLift (p := p) (O := O) n S)
    (hTeichmullerLiftIsChartLift : ∀ (n : ℕ) (S : Type u) [CommRing S], TeichmullerLiftIsChartLift V n S)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], CorrespondenceIffNearTeichmullerLift V n S) (hUL : ExistsUntiltPointOfLiftOfBoundaryParameters V Λ K kb Kb hBd)
    (hBΛ : ChartAxioms Λ) (hPΛ : ValuativePointProperties Λ) (hBk : ChartAxioms kb) (hVk : VarietyProperties kb) (hIk : IdealSheafProperties kb) (hPk : ValuativePointProperties kb)
    (hExtb : IdealNormGeneratedOnChart kb) (hTC : RationalIdealNormTransferInChart V Λ K kb Kb hBd) {O' : PointSpace Λ K} {Ob : PointSpace kb Kb}
    (hOC : T.OpensCorrespond O' Ob) (G : UntiltPoint V Λ K t → ℝ) (Gb : TiltPoint V kb Kb → ℝ) (M : ℕ)
    (hGb : ∀ P τP, T.Corresponds P τP → Gb τP = G P) (hPi : ∀ P r, T.IsUniformizerNorm P r → r ^ M ≤ G P ∧ G P ≤ 1)
    (hBall : ∀ P Q r, T.IsUniformizerNorm P r → T.InClosedBall P Q r → G Q = G P)
    {db : ℕ} {Jb : IdealSheaf kb Kb} (hdb : 0 < db) (hJi : IsCoherentIdeal Ob Jb) (hJc : IsCosupportedIn Ob Jb (pullback T.Fb.X T.Fb.π))
    (hJ : ∀ (τP : TiltPoint V kb Kb) (w : LocalSeminorm kb Kb), τP.LiesOver w → w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.Fb Ob → Gb τP ^ db = idealNorm Ob Jb w)
    {R : Subalgebra Λ K} (hR : R ∈ O') (hb : (1 : K) ∉ pullback T.F.X T.F.π R) :
    ∃ D ∈ T.ch, R ∈ spec D.R ∧ spec D.R ⊆ O' ∧ ∃ (d : ℕ) (T' : Finset K), 0 < d ∧ (∀ f ∈ T', f ∈ D.R) ∧
      IsCosupportedIn (spec D.R) (fun R' => spanIn R' (T' : Set K)) (pullback T.F.X T.F.π) ∧
      ∀ P j, D.IsChartLift V P j → G P ^ d = ⨆ f ∈ T', P.seminorm f := by
  classical
  obtain ⟨D, hD, hRD, hsub⟩ := T.basis R (hOC.1.1 hR) hb O' hOC.1 hR
  have hTs := tiltBoundaryTube_subset_of_spec_subset V T hBd hAC hF1 hTP hChartFormOfTilt hTL hTeichmullerLiftIsChartLift hCB hUL hBk hVk hIk hPΛ hOC hD hsub
  obtain ⟨Tset, hTsub, hTeq⟩ := hExtb Kb jj T.Fb Ob D.Rb Jb hOC.2.1 (T.chRb D hD).1 (T.chRb D hD).2.1 hJi hJc hTs
  let T0 : Finset D.Rb := Tset.subtype (· ∈ D.Rb)
  have hT0 : T0.map (Function.Embedding.subtype _) = Tset := by
    rw [Finset.subtype_map]; exact Finset.filter_true_of_mem hTsub
  have hform : ∀ (τP : TiltPoint V kb Kb) τ, D.IsChartForm V τP τ → Gb τP ^ db = ⨆ f ∈ T0, τP.seminorm (f : Kb) := by
    intro τP τ hτ
    obtain ⟨τP', w, hτ', hov, hw⟩ := exists_mem_boundaryTube_of_isChartForm V T hBk hVk hIk hPk hD hτ
    obtain ⟨P, j, hj, hcorr, -⟩ := exists_isChartLift_corresponds_of_isChartForm V hAC hBd hTL hTeichmullerLiftIsChartLift hCB hUL D τP τ hτ
    have hGG : Gb τP' = Gb τP := by
      rw [hGb P τP' ⟨D, hD, j, τ, hj, hτ', hcorr⟩, hGb P τP ⟨D, hD, j, τ, hj, hτ, hcorr⟩]
    rw [← hGG, hJ τP' w hov (hTs hw), hTeq w hw, ← hT0, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_finset_map _ _ _ (fun b => w.nonneg b)]
    refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_congr _ _ _ (fun f _ => ?_)
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb f)
    show w.v (f : Kb) = τP.seminorm (f : Kb)
    rw [hov.2, seminorm_tiltAffineRing_eq_of_isChartForm V D τP' τ hτ' f s hs, seminorm_tiltAffineRing_eq_of_isChartForm V D τP τ hτ f s hs]
  obtain ⟨d, T1, hd, hT1⟩ := (hTC hAC T.red D G Gb M T.red_onto (T.compat D hD)
    (fun P τP h => hGb P τP ⟨D, hD, h⟩) (fun P j h => hPi P _ ⟨D, hD, j, h, rfl⟩)
    (fun P P' j j' h h' hs hdv => (hBall P P' _ ⟨D, hD, j, h, rfl⟩
      ⟨D, hD, j, j', h, h', hs, by exact_mod_cast hdv⟩).symm)).2 ⟨db, T0, hdb, hform⟩
  refine ⟨D, hD, hRD, hsub, d, insert (((D.πR : D.R) : K) ^ (M * d)) (T1.map (Function.Embedding.subtype _)),
    hd, ?_, ?_, ?_⟩
  · intro f hf
    rcases Finset.mem_insert.1 hf with rfl | hf
    · exact pow_mem (D.πR).2 _
    · obtain ⟨g, -, rfl⟩ := Finset.mem_map.1 hf; exact g.2
  · intro R' hR' f hf
    rw [(T.chR D hD).2.2 R' hR'] at hf
    have hf' : f ∈ Submodule.span R' {((D.πR : D.R) : K)} := hf
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hf'
    have hπR : ((D.πR : D.R) : K) ∈ R' := (hBΛ.spec_iff.1 hR').2.1 (D.πR).2
    refine ⟨?_, M * d, ?_⟩
    · rw [Subalgebra.smul_def, smul_eq_mul]; exact R'.mul_mem c.2 hπR
    · apply Submodule.subset_span
      have h1 : ((D.πR : D.R) : K) ^ (M * d) ∈
          Submodule.span R' ((insert (((D.πR : D.R) : K) ^ (M * d)) (T1.map (Function.Embedding.subtype _)) :
            Finset K) : Set K) :=
        Submodule.subset_span (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
      have h2 := Submodule.smul_mem _ (c ^ (M * d)) h1
      rw [Subalgebra.smul_def, smul_eq_mul] at h2
      rw [Subalgebra.smul_def, smul_eq_mul, mul_pow]
      simpa [spanIn] using h2
  · intro P j hj
    have hnn : ∀ b, 0 ≤ P.seminorm b := untiltPoint_seminorm_nonneg V P
    have hdist : IsDistinguished V (j (D.C.definingEquation p)) := hj.2.2.1
    have hkey : P.seminorm (((D.πR : D.R) : K) ^ (M * d)) = P.seminorm ((D.πR : D.R) : K) ^ (M * d) := by
      have := seminorm_affineRing_eq_untiltNorm_of_isChartLift V D P j hj (D.πR ^ (M * d)) ((∏ i, D.C.coord i ^ D.C.α i) ^ (M * d))
        (by rw [map_pow, map_pow, D.hπ]; rfl)
      rw [map_pow, untiltNorm_pow_wittVector V hdist] at this
      push_cast at this
      rw [this, (seminorm_uniformizer_of_isChartLift V D P j hj).1]
    have hpow : P.seminorm (((D.πR : D.R) : K) ^ (M * d)) ≤ ⨆ f ∈ T1.map (Function.Embedding.subtype _), P.seminorm f := by
      rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_finset_map _ _ _ hnn]
      change _ ≤ ⨆ f ∈ T1, P.seminorm (f : K)
      rw [← hT1 P j hj, hkey, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg (hnn _) _) (uniformizer_pow_le_and_pos_of_isChartLift V T G M hPi hD hj).1 d
    rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_insert_eq_of_le _ _ hnn _ hpow, Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.biSup_finset_map _ _ _ hnn]
    exact hT1 P j hj

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer
