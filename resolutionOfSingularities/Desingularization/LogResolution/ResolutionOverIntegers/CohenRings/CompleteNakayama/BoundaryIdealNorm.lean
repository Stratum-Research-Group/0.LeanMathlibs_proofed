import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.CenteredPointCorrespondence
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.BoundaryTube
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CenteredSeminormOnNormalizedBlowup
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CosupportedIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.SeminormCenteredWithBoundaryNorm
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : PerfectCompleteValuation p O) {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
  {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
  {m : ℕ} {t : Fin m → Λ} {jj : ℕ} (T : TiltPairWithChartBasis V Λ K kb Kb t jj)

theorem boundaryIdeal_eq_span_uniformizer (hIΛ : IdealSheafProperties Λ) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) {R₀ : Subalgebra Λ K}
    (hR₀ : R₀ ∈ spec D.R) : T.F.π R₀ = spanIn R₀ {((D.πR : D.R) : K)} := by
  obtain ⟨-, hAX, hg⟩ := T.chR D hD
  rw [← hIΛ.pull_self T.F.var T.F.idl (hAX hR₀)]
  exact hg R₀ hR₀

theorem tiltBoundaryIdeal_eq_span_tiltUniformizer (hIk : IdealSheafProperties kb) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) {R₀ : Subalgebra kb Kb}
    (hR₀ : R₀ ∈ spec D.Rb) : T.Fb.π R₀ = spanIn R₀ {((D.πRb : D.Rb) : Kb)} := by
  obtain ⟨-, hAX, hg⟩ := T.chRb D hD
  rw [← hIk.pull_self T.Fb.var T.Fb.idl (hAX hR₀)]
  exact hg R₀ hR₀

theorem idealNorm_boundaryIdeal_eq_uniformizer (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) {w : LocalSeminorm Λ K}
    {R₀ : Subalgebra Λ K} (hR₀ : R₀ ∈ spec D.R) (c : w.IsCentredAt R₀) :
    idealNorm T.F.X T.F.π w = w.v ((D.πR : D.R) : K) := by
  obtain ⟨⟨g, hg', he⟩, -⟩ := hPΛ.norm T.F.var ((T.chR D hD).2.1 hR₀) c (Set.finite_singleton _)
    (Set.singleton_nonempty _) (Set.singleton_subset_iff.2 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀ (D.πR).2))
    (boundaryIdeal_eq_span_uniformizer V T hIΛ hD hR₀)
  rw [Set.mem_singleton_iff.1 hg'] at he
  exact he

theorem idealNorm_tiltBoundaryIdeal_eq_tiltUniformizer (hIk : IdealSheafProperties kb) (hPk : ValuativePointProperties kb) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) {w : LocalSeminorm kb Kb}
    {R₀ : Subalgebra kb Kb} (hR₀ : R₀ ∈ spec D.Rb) (c : w.IsCentredAt R₀) :
    idealNorm T.Fb.X T.Fb.π w = w.v ((D.πRb : D.Rb) : Kb) := by
  obtain ⟨⟨g, hg', he⟩, -⟩ := hPk.norm T.Fb.var ((T.chRb D hD).2.1 hR₀) c (Set.finite_singleton _)
    (Set.singleton_nonempty _) (Set.singleton_subset_iff.2 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀ (D.πRb).2))
    (tiltBoundaryIdeal_eq_span_tiltUniformizer V T hIk hD hR₀)
  rw [Set.mem_singleton_iff.1 hg'] at he
  exact he

theorem one_notMem_pullback_of_uniformizer_lt_one (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) {w : LocalSeminorm Λ K}
    {R R₀ : Subalgebra Λ K} (hc : w.IsCentredAt R) (hR₀ : R₀ ∈ spec D.R) (c₀ : w.IsCentredAt R₀) (hle : R₀ ≤ R)
    (hlt : w.v ((D.πR : D.R) : K) < 1) : (1 : K) ∉ pullback T.F.X T.F.π R := by
  refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.one_not_mem_pullback_of_toFun_le hPΛ T.F.var T.F.π hc ((T.chR D hD).2.1 hR₀) c₀ (w.nonneg _) hlt
    (fun f hf => ?_)
  rw [boundaryIdeal_eq_span_uniformizer V T hIΛ hD hR₀] at hf
  have := toFun_le_of_mem_span c₀ (Set.singleton_subset_iff.2 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀ (D.πR).2))
    (w.nonneg ((D.πR : D.R) : K)) (fun f hf => (Set.mem_singleton_iff.1 hf) ▸ le_rfl) f hf
  exact ⟨hle this.1, this.2⟩

theorem one_notMem_pullback_of_tiltUniformizer_lt_one (hIk : IdealSheafProperties kb) (hPk : ValuativePointProperties kb) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) {w : LocalSeminorm kb Kb}
    {R R₀ : Subalgebra kb Kb} (hc : w.IsCentredAt R) (hR₀ : R₀ ∈ spec D.Rb) (c₀ : w.IsCentredAt R₀) (hle : R₀ ≤ R)
    (hlt : w.v ((D.πRb : D.Rb) : Kb) < 1) : (1 : Kb) ∉ pullback T.Fb.X T.Fb.π R := by
  refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.one_not_mem_pullback_of_toFun_le hPk T.Fb.var T.Fb.π hc ((T.chRb D hD).2.1 hR₀) c₀ (w.nonneg _) hlt
    (fun f hf => ?_)
  rw [tiltBoundaryIdeal_eq_span_tiltUniformizer V T hIk hD hR₀] at hf
  have := toFun_le_of_mem_span c₀ (Set.singleton_subset_iff.2 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀ (D.πRb).2))
    (w.nonneg ((D.πRb : D.Rb) : Kb)) (fun f hf => (Set.mem_singleton_iff.1 hf) ▸ le_rfl) f hf
  exact ⟨hle this.1, this.2⟩

theorem idealNorm_pos_of_uniformizer_pos (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ) {O' : PointSpace Λ K} {J : IdealSheaf Λ K} (hWO : IsNormalVariety O')
    (hO : IsOpenSubspace O' T.F.X) (hJi : IsCoherentIdeal O' J) (hcos : IsCosupportedIn O' J (pullback T.F.X T.F.π))
    {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) {w : LocalSeminorm Λ K} {R₀ : Subalgebra Λ K} (hR₀ : R₀ ∈ spec D.R)
    (hR₀O : R₀ ∈ O') (c₀ : w.IsCentredAt R₀) (hpos : 0 < w.v ((D.πR : D.R) : K)) : 0 < idealNorm O' J w := by
  have hopen : IsOpenSubspace O' O' := ⟨subset_rfl, hO.2⟩
  obtain ⟨n, hn⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_pow_mem_of_isCosupportedIn hIΛ hopen hJi hcos hR₀O (g := ((D.πR : D.R) : K))
    (by rw [(T.chR D hD).2.2 R₀ hR₀]; exact Submodule.subset_span (Set.mem_singleton _))
  refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.idealNorm_pos_of_mem hPΛ hIΛ hWO hopen hJi hR₀O c₀ hn ?_
  rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.toFun_pow_of_mem w (c₀.1 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀ (D.πR).2)) n]
  exact pow_pos hpos n

theorem idealNorm_pos_of_tiltUniformizer_pos (hIk : IdealSheafProperties kb) (hPk : ValuativePointProperties kb) {Ob : PointSpace kb Kb} {Jb : IdealSheaf kb Kb} (hWOb : IsNormalVariety Ob)
    (hOb : IsOpenSubspace Ob T.Fb.X) (hJbi : IsCoherentIdeal Ob Jb) (hcosb : IsCosupportedIn Ob Jb (pullback T.Fb.X T.Fb.π))
    {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) {w : LocalSeminorm kb Kb} {R₀ : Subalgebra kb Kb} (hR₀ : R₀ ∈ spec D.Rb)
    (hR₀O : R₀ ∈ Ob) (c₀ : w.IsCentredAt R₀) (hpos : 0 < w.v ((D.πRb : D.Rb) : Kb)) : 0 < idealNorm Ob Jb w := by
  have hopen : IsOpenSubspace Ob Ob := ⟨subset_rfl, hOb.2⟩
  obtain ⟨n, hn⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_pow_mem_of_isCosupportedIn hIk hopen hJbi hcosb hR₀O (g := ((D.πRb : D.Rb) : Kb))
    (by rw [(T.chRb D hD).2.2 R₀ hR₀]; exact Submodule.subset_span (Set.mem_singleton _))
  refine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.idealNorm_pos_of_mem hPk hIk hWOb hopen hJbi hR₀O c₀ hn ?_
  rw [Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.toFun_pow_of_mem w (c₀.1 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀ (D.πRb).2)) n]
  exact pow_pos hpos n

theorem exists_corresponds_of_mem_boundary {red₀ : Λ →+* kb} {e : ℕ} {s₀ : Fin e → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s₀ t φ)
    (hAC : MonicPolynomialsHaveRoots V) (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb) (hOf : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.SeminormPointLiftsToUntiltPoint Λ t kb p)
    (hEveryPointCorrespondsToTilt : ∀ (n : ℕ) (S : Type u) [CommRing S], EveryPointCorrespondsToTilt V n S) (hTPt : ExistsTiltPointOfChartPoint V Λ K kb Kb)
    (hNCb : NormalizedBlowupValuativeCriterion kb) (hPA : ExistsSeminormCentredWithBoundaryNorm Λ)
    (hBΛ : ChartAxioms Λ) (hVΛ : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ) (hNΛ : NormalizedBlowupProperties Λ)
    (hVk : VarietyProperties kb) (hIk : IdealSheafProperties kb) (hPk : ValuativePointProperties kb)
    {O' : PointSpace Λ K} {Ob : PointSpace kb Kb} {J : IdealSheaf Λ K} {Jb : IdealSheaf kb Kb} (hM : T.IsMatchedIdealPair O' Ob J Jb)
    {R : Subalgebra Λ K} (hRn : R ∈ normalizedBlowup O' J) (hR1 : (1 : K) ∉ pullback T.F.X T.F.π R) :
    ∃ (P : UntiltPoint V Λ K t) (τP : TiltPoint V kb Kb) (Rb : Subalgebra kb Kb),
      (Rb ∈ normalizedBlowup Ob Jb ∧ (1 : Kb) ∉ pullback T.Fb.X T.Fb.π Rb) ∧
      T.Corresponds P τP ∧ IsCenterOfUntiltPointIn (normalizedBlowup O' J) P R ∧ IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τP Rb := by
  obtain ⟨⟨hO, hOb, hOC⟩, hJi, -, hJbi, hcosb, -⟩ := hM
  obtain ⟨R₀, hR₀, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRn
  have hWO : IsNormalVariety O' := hVΛ.openVar K O' T.F.X T.F.var hO ⟨R₀, hR₀⟩
  have hb₀ : (1 : K) ∉ pullback T.F.X T.F.π R₀ := by
    intro h
    apply hR1
    rw [hIΛ.pull_self T.F.var T.F.idl (hO.1 hR₀)] at h
    exact Submodule.subset_span ⟨R₀, hO.1 hR₀, hd, h⟩
  obtain ⟨D, hD, hR₀D, -⟩ := T.basis R₀ (hO.1 hR₀) hb₀ O' hO hR₀
  obtain ⟨w, hwR, hwc, hw0, hw1⟩ := hPA K jj T.F (normalizedBlowup O' J) R (hNΛ.var hWO hJi).1 hRn ⟨R₀, hO.1 hR₀, hd⟩ hR1
  have c₀ : w.IsCentredAt R₀ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hwc hd
  rw [idealNorm_boundaryIdeal_eq_uniformizer V T hIΛ hPΛ hD hR₀D c₀] at hw0 hw1
  have hDR : D.R ≤ R₀ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀D
  have hwt : w ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.F (spec D.R) :=
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.mem_boundaryTube_of_v_lt_one hBΛ hVΛ hIΛ hPΛ T.F D.R _ (T.chR D hD).2.1 (T.chR D hD).2.2 (D.πR).2 w
      (by rw [hwR]; exact hBΛ.top (T.chR D hD).1.2.1) (fun f hf => (c₀.2 f (hDR hf)).1) hw0 hw1
  obtain ⟨P, hPw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_untiltPoint_liesOver_of_mem_boundaryTube V T hB hAC hF1 hOf hBΛ hVΛ hIΛ hD hwt
  obtain ⟨j, hj⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartLift_of_mem_boundaryTube V T hB hAC (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartLiftOfUntiltPoint_of_frobeniusLiftBase V Λ K kb Kb hB)
    hBΛ hVΛ hIΛ hD hwt hPw
  obtain ⟨τP, τ, hτ, hcorr⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartForm_corresponds_of_isChartLift V hAC hEveryPointCorrespondsToTilt hTPt D P j hj
  have hCD : D.Corresponds V P τP := ⟨j, τ, hj, hτ, hcorr⟩
  obtain ⟨wb, hτw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_liesOver_of_seminorm_le_one V τP (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_algebraMap_le_one_of_isChartForm V D τP τ hτ)
  obtain ⟨Rb₀, hRb₀D, cb₀⟩ := exists_isCentredAt_of_isChartForm V hPk hτ hτw
  have hRb₀O : Rb₀ ∈ Ob := (hOC P τP R₀ Rb₀ ⟨D, hD, hCD⟩ ⟨hO.1 hR₀, w, hPw, c₀⟩
    ⟨(T.chRb D hD).2.1 hRb₀D, wb, hτw, cb₀⟩).1 hR₀
  have hWOb : IsNormalVariety Ob := hVk.openVar Kb Ob T.Fb.X T.Fb.var hOb ⟨Rb₀, hRb₀O⟩
  have htp : IsTiltPoint V D.C τ := hτ.2.1
  have hvb0 : 0 < wb.v ((D.πRb : D.Rb) : Kb) := by
    rw [hτw.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltUniformizer_of_isChartForm V D τP τ hτ]
    exact_mod_cast (pos_iff_ne_zero.2 (fun h0 => htp.1 (V.eq_zero _ h0)))
  have hvb1 : wb.v ((D.πRb : D.Rb) : Kb) < 1 := by
    rw [hτw.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltUniformizer_of_isChartForm V D τP τ hτ]
    exact_mod_cast htp.2
  obtain ⟨Rb, hRbn, hcb⟩ := hNCb Kb Ob Jb wb hWOb hJbi ⟨Rb₀, hRb₀O, cb₀⟩
    (idealNorm_pos_of_tiltUniformizer_pos V T hIk hPk hWOb hOb hJbi hcosb hD hRb₀D hRb₀O cb₀ hvb0)
  obtain ⟨Rb₁, hRb₁, hdb⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRbn
  have e : Rb₁ = Rb₀ :=
    hPk.cen_uniq T.Fb.var (hOb.1 hRb₁) (hOb.1 hRb₀O) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hcb hdb) cb₀
  rw [e] at hdb
  exact ⟨P, τP, Rb, ⟨hRbn, one_notMem_pullback_of_tiltUniformizer_lt_one V T hIk hPk hD hcb hRb₀D cb₀ hdb.1 hvb1⟩, ⟨D, hD, hCD⟩,
    ⟨hRn, w, hPw, hwc⟩, ⟨hRbn, wb, hτw, hcb⟩⟩

theorem exists_corresponds_of_mem_tilt_boundary {red₀ : Λ →+* kb} {e : ℕ} {s₀ : Fin e → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s₀ t φ)
    (hAC : MonicPolynomialsHaveRoots V) (hF1 : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.BoundedSeminormsArePullbacks V kb) (hTP : ExistsTiltPointOfTubePoint V kb)
    (hTL : ∀ (n : ℕ) (S : Type u) [CommRing S], ExistsUniqueTeichmullerLift (p := p) (O := O) n S)
    (hTeichmullerLiftIsChartLift : ∀ (n : ℕ) (S : Type u) [CommRing S], TeichmullerLiftIsChartLift V n S)
    (hCB : ∀ (n : ℕ) (S : Type u) [CommRing S], CorrespondenceIffNearTeichmullerLift V n S) (hUL : ExistsUntiltPointOfLiftOfBoundaryParameters V Λ K kb Kb hB)
    (hNormBlowupValCriterion : NormalizedBlowupValuativeCriterion Λ) (hPAb : ExistsSeminormCentredWithBoundaryNorm kb)
    (hVΛ : VarietyProperties Λ) (hIΛ : IdealSheafProperties Λ) (hPΛ : ValuativePointProperties Λ)
    (hBk : ChartAxioms kb) (hVk : VarietyProperties kb) (hIk : IdealSheafProperties kb) (hPk : ValuativePointProperties kb) (hNk : NormalizedBlowupProperties kb)
    {O' : PointSpace Λ K} {Ob : PointSpace kb Kb} {J : IdealSheaf Λ K} {Jb : IdealSheaf kb Kb} (hM : T.IsMatchedIdealPair O' Ob J Jb)
    {Rb : Subalgebra kb Kb} (hRbn : Rb ∈ normalizedBlowup Ob Jb) (hRb1 : (1 : Kb) ∉ pullback T.Fb.X T.Fb.π Rb) :
    ∃ (P : UntiltPoint V Λ K t) (τP : TiltPoint V kb Kb) (R : Subalgebra Λ K),
      (R ∈ normalizedBlowup O' J ∧ (1 : K) ∉ pullback T.F.X T.F.π R) ∧
      T.Corresponds P τP ∧ IsCenterOfUntiltPointIn (normalizedBlowup O' J) P R ∧ IsCenterOfTiltPointIn (normalizedBlowup Ob Jb) τP Rb := by
  obtain ⟨⟨hO, hOb, hOC⟩, hJi, hcos, hJbi, -, -⟩ := hM
  obtain ⟨Rb₀, hRb₀, hdb⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRbn
  have hWOb : IsNormalVariety Ob := hVk.openVar Kb Ob T.Fb.X T.Fb.var hOb ⟨Rb₀, hRb₀⟩
  have hb₀ : (1 : Kb) ∉ pullback T.Fb.X T.Fb.π Rb₀ := by
    intro h
    apply hRb1
    rw [hIk.pull_self T.Fb.var T.Fb.idl (hOb.1 hRb₀)] at h
    exact Submodule.subset_span ⟨Rb₀, hOb.1 hRb₀, hdb, h⟩
  obtain ⟨D, hD, hRb₀D, -⟩ := T.basisb Rb₀ (hOb.1 hRb₀) hb₀ Ob hOb hRb₀
  obtain ⟨wb, hwR, hwc, hw0, hw1⟩ :=
    hPAb Kb jj T.Fb (normalizedBlowup Ob Jb) Rb (hNk.var hWOb hJbi).1 hRbn ⟨Rb₀, hOb.1 hRb₀, hdb⟩ hRb1
  have cb₀ : wb.IsCentredAt Rb₀ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hwc hdb
  rw [idealNorm_tiltBoundaryIdeal_eq_tiltUniformizer V T hIk hPk hD hRb₀D cb₀] at hw0 hw1
  have hDR : D.Rb ≤ Rb₀ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hRb₀D
  have hwt : wb ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube T.Fb (spec D.Rb) :=
    Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.mem_boundaryTube_of_v_lt_one hBk hVk hIk hPk T.Fb D.Rb _ (T.chRb D hD).2.1 (T.chRb D hD).2.2 (D.πRb).2 wb
      (by rw [hwR]; exact hBk.top (T.chRb D hD).1.2.1) (fun f hf => (cb₀.2 f (hDR hf)).1) hw0 hw1
  have hwtube : wb ∈ T.Fb.tube T.Fb.X := by
    obtain ⟨h1, h2, R', ⟨hR', -⟩, hc'⟩ := hwt
    exact ⟨h1, h2, R', (T.chRb D hD).2.1 hR', hc'⟩
  obtain ⟨τP, hτw⟩ := hTP hAC hF1 Kb jj T.Fb wb hwtube
    (fun a ha => Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.localSeminorm_algebraMap_eq_one_of_ne_zero wb a ha)
  obtain ⟨τ, hτ⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartForm_of_mem_boundaryTube V T hBk hVk hIk (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartFormOfTiltPoint V Λ K kb Kb)
    hD hwt hτw
  obtain ⟨P, j, hj, hcorr, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.exists_isChartLift_corresponds_of_isChartForm V hAC hB hTL hTeichmullerLiftIsChartLift hCB hUL D τP τ hτ
  have hCD : D.Corresponds V P τP := ⟨j, τ, hj, hτ, hcorr⟩
  obtain ⟨w, hPw⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.untiltPointHasSeminorm Λ t K p O V (Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V) P
  obtain ⟨R₀, hR₀D, c₀⟩ := exists_isCentredAt_of_isChartLift V hPΛ hj hPw
  have hR₀O : R₀ ∈ O' := (hOC P τP R₀ Rb₀ ⟨D, hD, hCD⟩ ⟨(T.chR D hD).2.1 hR₀D, w, hPw, c₀⟩
    ⟨hOb.1 hRb₀, wb, hτw, cb₀⟩).2 hRb₀
  have hWO : IsNormalVariety O' := hVΛ.openVar K O' T.F.X T.F.var hO ⟨R₀, hR₀O⟩
  have hpi := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_uniformizer_of_isChartLift V D P j hj
  have hv0 : 0 < w.v ((D.πR : D.R) : K) := by
    rw [hPw.2, hpi.1]
    exact hpi.2.1
  have hv1 : w.v ((D.πR : D.R) : K) < 1 := by
    rw [hPw.2, hpi.1]
    exact hpi.2.2
  obtain ⟨R, hRn, hc⟩ := hNormBlowupValCriterion K O' J w hWO hJi ⟨R₀, hR₀O, c₀⟩
    (idealNorm_pos_of_uniformizer_pos V T hIΛ hPΛ hWO hO hJi hcos hD hR₀D hR₀O c₀ hv0)
  obtain ⟨R₁, hR₁, hd⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.exists_dominates_of_mem_normalizedBlowup hRn
  have e : R₁ = R₀ :=
    hPΛ.cen_uniq T.F.var (hO.1 hR₁) (hO.1 hR₀O) (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncTransferOfCoherentCharts.isCentredAt_of_dominates hc hd) c₀
  rw [e] at hd
  exact ⟨P, τP, R, ⟨hRn, one_notMem_pullback_of_uniformizer_lt_one V T hIΛ hPΛ hD hc hR₀D c₀ hd.1 hv1⟩, ⟨D, hD, hCD⟩,
    ⟨hRn, w, hPw, hc⟩, ⟨hRbn, wb, hτw, hwc⟩⟩

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent
