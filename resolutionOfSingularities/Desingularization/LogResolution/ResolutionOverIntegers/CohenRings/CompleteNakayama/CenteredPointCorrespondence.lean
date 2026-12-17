import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.TiltPairChartBasis
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.CompleteNakayama.TiltingSncComparison
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.FractionNormOnTilt
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftSeminorm
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfUntiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.ChartLiftOfTiltPoint
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CentredSeminorms.CenteredCorrespondence
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence NNReal
universe u
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]

section
variable (V : PerfectCompleteValuation p O) {Λ kb : Type u} [CommRing Λ] [IsLocalRing Λ] [Field kb] [CharP kb p]
  {K Kb : Type u} [Field K] [Algebra Λ K] [FaithfulSMul Λ K] [Field Kb] [Algebra kb Kb] [FaithfulSMul kb Kb]
  {m : ℕ} {t : Fin m → Λ} {jj : ℕ} (T : TiltPairWithChartBasis V Λ K kb Kb t jj)

theorem exists_isCentredAt_of_isChartLift (hP : ValuativePointProperties Λ) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} {P : UntiltPoint V Λ K t} {j : D.S →+* WittVector p O}
    (h : D.IsChartLift V P j) {w : LocalSeminorm Λ K} (hw : P.LiesOver w) : ∃ R₀ ∈ spec D.R, w.IsCentredAt R₀ := by
  have ⟨hR, _⟩ := h
  have hsub : D.R ≤ w.R := fun x hx => by rw [hw.1]; exact hR ⟨x, hx⟩
  refine hP.cen_ex hsub (fun f hf => ?_)
  rw [hw.2]; exact Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_affineRing_le_one_of_isChartLift V D P j h ⟨f, hf⟩

theorem exists_isCentredAt_of_isChartForm (hP : ValuativePointProperties kb) {D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} {τP : TiltPoint V kb Kb} {τ : D.S →+* O}
    (h : D.IsChartForm V τP τ) {w : LocalSeminorm kb Kb} (hw : τP.LiesOver w) : ∃ R₀ ∈ spec D.Rb, w.IsCentredAt R₀ := by
  have ⟨hR, _⟩ := h
  have hsub : D.Rb ≤ w.R := fun x hx => by rw [hw.1]; exact hR ⟨x, hx⟩
  refine hP.cen_ex hsub (fun f hf => ?_)
  obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (D.ιb ⟨f, hf⟩)
  rw [hw.2, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltAffineRing_eq_of_isChartForm V D τP τ h ⟨f, hf⟩ s hs]
  exact_mod_cast V.le_one _

theorem toFun_uniformizer_eq_of_isCentredAt {D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) (hD' : D' ∈ T.ch) {w : LocalSeminorm Λ K}
    {R₀ : Subalgebra Λ K} (hR : R₀ ∈ spec D.R) (hR' : R₀ ∈ spec D'.R) (hc : w.IsCentredAt R₀) :
    w.v ((D.πR : D.R) : K) = w.v ((D'.πR : D'.R) : K) := by
  obtain ⟨-, -, hg⟩ := T.chR D hD
  obtain ⟨-, -, hg'⟩ := T.chR D' hD'
  exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.toFun_eq_of_spanIn_eq hc (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR (D.πR).2)
    (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR' (D'.πR).2) ((hg R₀ hR).symm.trans (hg' R₀ hR'))

theorem toFun_tiltUniformizer_eq_of_isCentredAt {D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) (hD' : D' ∈ T.ch) {w : LocalSeminorm kb Kb}
    {R₀ : Subalgebra kb Kb} (hR : R₀ ∈ spec D.Rb) (hR' : R₀ ∈ spec D'.Rb) (hc : w.IsCentredAt R₀) :
    w.v ((D.πRb : D.Rb) : Kb) = w.v ((D'.πRb : D'.Rb) : Kb) := by
  obtain ⟨-, -, hg⟩ := T.chRb D hD
  obtain ⟨-, -, hg'⟩ := T.chRb D' hD'
  exact Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.BoundaryHomeomorphOfCoherentCharts.toFun_eq_of_spanIn_eq hc (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR (D.πRb).2)
    (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR' (D'.πRb).2) ((hg R₀ hR).symm.trans (hg' R₀ hR'))

theorem exists_isChartLift_of_isCentredAt {red₀ : Λ →+* kb} {e : ℕ} {s₀ : Fin e → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s₀ t φ)
    (hAC : MonicPolynomialsHaveRoots V) (hP : ValuativePointProperties Λ) {D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb}
    (hD : D ∈ T.ch) (hD' : D' ∈ T.ch) {P : UntiltPoint V Λ K t} {j' : D'.S →+* WittVector p O} (h' : D'.IsChartLift V P j')
    {w : LocalSeminorm Λ K} (hw : P.LiesOver w) {R₀ : Subalgebra Λ K} (hR₀ : R₀ ∈ spec D.R) (hc : w.IsCentredAt R₀) :
    ∃ j, D.IsChartLift V P j := by
  obtain ⟨R₁, hR₁, hc₁⟩ := exists_isCentredAt_of_isChartLift V hP h' hw
  obtain ⟨-, hAX, -⟩ := T.chR D hD
  obtain ⟨-, hAX', -⟩ := T.chR D' hD'
  have e : R₁ = R₀ := hP.cen_uniq T.F.var (hAX' hR₁) (hAX hR₀) hc₁ hc
  rw [e] at hR₁
  have hpi := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_uniformizer_of_isChartLift V D' P j' h'
  have heq := toFun_uniformizer_eq_of_isCentredAt V T hD hD' hR₀ hR₁ hc
  have hsub : ∀ x : D.R, (x : K) ∈ P.R := fun x => by
    rw [← hw.1]; exact hc.1 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀ x.2)
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartLiftOfUntiltPoint_of_frobeniusLiftBase V Λ K kb Kb hB hAC T.red D P (T.compat D hD) hsub (fun x => ?_) ?_ ?_
  · rw [← hw.2]; exact (hc.2 _ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀ x.2)).1
  · rw [← hw.2, heq, hw.2, hpi.1]; exact hpi.2.1
  · rw [← hw.2, heq, hw.2, hpi.1]; exact hpi.2.2

theorem exists_isChartForm_of_isChartForm_of_isCentredAt (hP : ValuativePointProperties kb) {D D' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb} (hD : D ∈ T.ch) (hD' : D' ∈ T.ch)
    {τP : TiltPoint V kb Kb} {τ' : D'.S →+* O} (h' : D'.IsChartForm V τP τ') {w : LocalSeminorm kb Kb} (hw : τP.LiesOver w)
    {R₀ : Subalgebra kb Kb} (hR₀ : R₀ ∈ spec D.Rb) (hc : w.IsCentredAt R₀) : ∃ τ, D.IsChartForm V τP τ := by
  obtain ⟨R₁, hR₁, hc₁⟩ := exists_isCentredAt_of_isChartForm V hP h' hw
  obtain ⟨-, hAX, -⟩ := T.chRb D hD
  obtain ⟨-, hAX', -⟩ := T.chRb D' hD'
  have e : R₁ = R₀ := hP.cen_uniq T.Fb.var (hAX' hR₁) (hAX hR₀) hc₁ hc
  rw [e] at hR₁
  have ⟨_, htp, _⟩ := h'
  have heq := toFun_tiltUniformizer_eq_of_isCentredAt V T hD hD' hR₀ hR₁ hc
  have hsub : ∀ x : D.Rb, (x : Kb) ∈ τP.R := fun x => by
    rw [← hw.1]; exact hc.1 (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀ x.2)
  have hpi := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormFunctionTransfer.seminorm_tiltUniformizer_of_isChartForm V D' τP τ' h'
  refine Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.existsChartFormOfTiltPoint V Λ K kb Kb T.red D τP (T.compat D hD) hsub (fun x => ?_) ?_ ?_
  · rw [← hw.2]; exact (hc.2 _ (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.FractionFieldNormTransfer.le_of_mem_spec hR₀ x.2)).1
  · rw [← hw.2, heq, hw.2, hpi]; exact_mod_cast (pos_iff_ne_zero.2 (fun h0 => htp.1 (V.eq_zero _ h0)))
  · rw [← hw.2, heq, hw.2, hpi]; exact_mod_cast htp.2

theorem corresponds_of_isCentredAt_untilt {red₀ : Λ →+* kb} {e : ℕ} {s₀ : Fin e → Λ} {φ : Λ →+* Λ} (hB : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.FrobeniusLiftBase Λ p kb red₀ s₀ t φ)
    (hCoh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.IsCoherentTiltPair T) (hAC : MonicPolynomialsHaveRoots V) (hP : ValuativePointProperties Λ) {D D'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb}
    (hD : D ∈ T.ch) (hD'' : D'' ∈ T.ch) {P : UntiltPoint V Λ K t} {τP : TiltPoint V kb Kb} (hcor : D''.Corresponds V P τP)
    {w : LocalSeminorm Λ K} (hw : P.LiesOver w) {R₀ : Subalgebra Λ K} (hR₀ : R₀ ∈ spec D.R) (hc : w.IsCentredAt R₀) :
    D.Corresponds V P τP := by
  have ⟨_, _, hj'', _, _⟩ := hcor
  have hj := exists_isChartLift_of_isCentredAt V T hB hAC hP hD hD'' hj'' hw hR₀ hc
  exact T.indep D'' hD'' D hD P τP hcor hj ((hCoh.1 D hD D'' hD'' P τP hcor).1 hj)

theorem corresponds_of_isCentredAt_tilt (hCoh : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.JacobianPolydiscComparison.IsCoherentTiltPair T) (hP : ValuativePointProperties kb) {D D'' : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.DoubleChart p Λ K kb Kb}
    (hD : D ∈ T.ch) (hD'' : D'' ∈ T.ch) {P : UntiltPoint V Λ K t} {τP : TiltPoint V kb Kb} (hcor : D''.Corresponds V P τP)
    {w : LocalSeminorm kb Kb} (hw : τP.LiesOver w) {R₀ : Subalgebra kb Kb} (hR₀ : R₀ ∈ spec D.Rb) (hc : w.IsCentredAt R₀) :
    D.Corresponds V P τP := by
  have ⟨_, _, _, hτ'', _⟩ := hcor
  have ht := exists_isChartForm_of_isChartForm_of_isCentredAt V T hP hD hD'' hτ'' hw hR₀ hc
  exact T.indep D'' hD'' D hD P τP hcor ((hCoh.1 D hD D'' hD'' P τP hcor).2 ht) ht

end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.BoundaryHomeomorphismCoherent
