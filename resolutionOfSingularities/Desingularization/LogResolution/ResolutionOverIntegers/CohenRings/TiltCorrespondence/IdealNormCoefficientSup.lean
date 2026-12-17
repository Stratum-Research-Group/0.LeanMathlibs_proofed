import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.LiftedPointEvaluation
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.IdealNormPowers
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.UntiltPoints
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfCoords
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AwayUnits
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.IdealNormAsSupremumOfCoeffValues
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WittClassAbsoluteValue
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.EvalContinuityOfCoeffsBounded
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsIdealOfLocalRootsOfMaxNorm Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct (adjoinCoords isUnitIn_of_mem_spec_away toFun_pow_mul_eq_of_isUnitIn CoeffsBounded coeffsBounded_of_eval_add_le untiltFieldAbsoluteValue isNonarchimedean_untiltFieldAbsoluteValue exists_untiltFieldAbsoluteValue_eq mvPolynomialEvalCoords mvPolynomialEvalCoords_mem_adjoinCoords coord_mem_adjoinCoords adjoinCoords_le_away)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ Kh] {mm : ℕ} {tt : Fin mm → Λ}

theorem idealNorm_eq_sup_coeff_toFun {V : PerfectCompleteValuation p O} (hB : ChartAxioms Λ) (hPt : ValuativePointProperties Λ) (hC : UntiltFieldIsValued V) (hN : UntiltNormIsValuation V)
    (hTo : UntiltPointHasSeminorm Λ tt) {jj' : ℕ} (Fh : EquivariantBoundaryVariety Λ Kh jj') (J : IdealSheaf Λ Kh) (Oh : PointSpace Λ Kh)
    (P : UntiltPoint V Λ K tt) [IsDomain (UntiltRing V P.ξ)] (w : LocalSeminorm Λ K) (hPw : P.LiesOver w)
    (A : Subalgebra Λ K) (hA : A ≤ P.R) (hloc : ∀ x ∈ P.R, ∃ a ∈ A, ∃ b ∈ A, IsUnitIn P.R b ∧ x = a / b)
    (hA1 : ∀ a ∈ A, w.v a ≤ 1) {n : ℕ} (z : Fin n → Kh) (hz : AlgebraicIndependent K z)
    {D : Kh} (hD : D ∈ adjoinCoords A z) (hD0 : D ≠ 0) (hBX : spec (away (adjoinCoords A z) D) ⊆ Fh.X)
    (S : Set Kh) (hSfin : S.Finite) (hSne : S.Nonempty) (hSAway : S ⊆ away (adjoinCoords A z) D)
    (hJS : ∀ R' ∈ spec (away (adjoinCoords A z) D), J R' = spanIn R' S)
    (g : Kh → MvPolynomial (Fin n) A) (k : Kh → ℕ) (hg : ∀ s ∈ S, mvPolynomialEvalCoords A z (g s) = D ^ k s * s)
    (hyp : ∀ (Ph Ph' : UntiltPoint V Λ Kh tt) (R' : Subalgebra Λ Kh) (w1 w' : LocalSeminorm Λ Kh), IsImageUntiltPoint P Ph → IsImageUntiltPoint P Ph' →
      R' ∈ Fh.X → HasSameGeometricCenter Ph Ph' R' → Ph.LiesOver w1 → Ph'.LiesOver w' → w1 ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube Fh Oh →
      idealNorm Fh.X J w1 = idealNorm Fh.X J w')
    (d : IsDistinguished V P.ξ) (RR : Subalgebra Λ Kh) (η' : RR →+* UntiltField V P.ξ)
    (kk : ∀ x : RR, η' x = 0 ↔ ¬ IsUnitIn RR (x : Kh))
    (ka : ∀ i, untiltFieldNorm V P.ξ (η' (algebraMap Λ RR (tt i))) < 1) (kb : ∀ c : Λ, untiltFieldNorm V P.ξ (η' (algebraMap Λ RR c)) ≤ 1)
    (hq : IsImageUntiltPoint P (⟨P.ξ, d, RR, η', kk, ka, kb⟩ : UntiltPoint V Λ Kh tt)) (wh : LocalSeminorm Λ Kh)
    (hPhw : (⟨P.ξ, d, RR, η', kk, ka, kb⟩ : UntiltPoint V Λ Kh tt).LiesOver wh) (hwh : wh ∈ Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.boundaryTube Fh Oh)
    {R' : Subalgebra Λ Kh} (hR' : R' ∈ spec (away (adjoinCoords A z) D)) (hc : wh.IsCentredAt R') :
    (∀ s ∈ S, ∀ β, w.v (((g s).coeff β : A) : K) ≤ idealNorm Fh.X J wh) ∧
      ∀ M : ℝ, (∀ s ∈ S, ∀ β, w.v (((g s).coeff β : A) : K) ≤ M) → idealNorm Fh.X J wh ≤ M := by
  set Ph : UntiltPoint V Λ Kh tt := ⟨P.ξ, d, RR, η', kk, ka, kb⟩ with hPh
  set vv := untiltFieldAbsoluteValue V hC P.dist
  have hna := isNonarchimedean_untiltFieldAbsoluteValue V hC P.dist
  have hle : away (adjoinCoords A z) D ≤ R' := ((hB.spec_iff (A := away (adjoinCoords A z) D) (R := R')).mp hR').2.1
  have hLR' : adjoinCoords A z ≤ R' := (adjoinCoords_le_away A z D).trans hle
  have hR'RR : R' ≤ RR := by have := hc.1; rw [hPhw.1] at this; exact this
  have hL : adjoinCoords A z ≤ RR := hLR'.trans hR'RR
  have hSR : S ⊆ R' := fun s hs => hle (hSAway hs)
  have hDu : IsUnitIn R' D := isUnitIn_of_mem_spec_away hB hD hD0 hR'
  have hvh : ∀ f (hf : f ∈ RR), wh.v f = vv (η' ⟨f, hf⟩) := by
    intro f hf; rw [hPhw.2 f]; unfold UntiltPoint.seminorm; rw [dif_pos hf]; rfl
  have hη : ∀ (a : A) (ha : algebraMap K Kh a ∈ RR), η' ⟨_, ha⟩ = P.η ⟨a, hA a.2⟩ := by
    intro a ha
    obtain ⟨h, -, hag⟩ := hq
    exact hag a (hA a.2) ha
  have hcen : ∀ f (hf : f ∈ R'), vv (η' ⟨f, hR'RR hf⟩) ≤ 1 ∧ (vv (η' ⟨f, hR'RR hf⟩) < 1 ↔ ¬ IsUnitIn R' f) := by
    intro f hf; rw [← hvh]; exact hc.2 f hf
  have hvA : ∀ a : A, vv (untiltHomRestrict P A hA a) = w.v a := by
    intro a; rw [hPw.2 a]; unfold UntiltPoint.seminorm; rw [dif_pos (hA a.2)]; rfl
  have hA1' : ∀ a : A, vv (untiltHomRestrict P A hA a) ≤ 1 := fun a => by rw [hvA]; exact hA1 a a.2
  set t : Fin n → UntiltField V P.ξ := fun i => η' ⟨z i, hL (coord_mem_adjoinCoords A z i)⟩ with ht
  have ht1 : ∀ i, vv (t i) ≤ 1 := fun i => (hcen (z i) (hLR' (coord_mem_adjoinCoords A z i))).1
  have hval : ∀ s ∈ S, wh.v s = vv (MvPolynomial.eval t (MvPolynomial.map (untiltHomRestrict P A hA) (g s))) := by
    intro s hs
    have h1 := toFun_pow_mul_eq_of_isUnitIn hc hDu (hSR hs) (k s)
    rw [← hg s hs, hvh _ (hL (mvPolynomialEvalCoords_mem_adjoinCoords A z _)), apply_mvPolynomialEvalCoords_of_eq_on_base P A hA z RR η' hL hη, ← MvPolynomial.eval_map] at h1
    exact h1.symm
  obtain ⟨⟨g0, hg0S, hg0⟩, hJle⟩ := hPt.norm Fh.var (hBX hR') hc hSfin hSne hSR (hJS R' hR')
  refine ⟨?_, ?_⟩
  · intro s hs β
    have hE0 : 0 ≤ idealNorm Fh.X J wh := by rw [hg0]; exact wh.nonneg _
    have hCB : CoeffsBounded vv (idealNorm Fh.X J wh) (MvPolynomial.map (untiltHomRestrict P A hA) (g s)) := by
      apply coeffsBounded_of_eval_add_le hna (exists_untiltFieldAbsoluteValue_eq V hC P.dist hN) _ hE0 t ht1
      intro m hm
      set t' : Fin n → UntiltField V P.ξ := fun i => t i + m i
      have hq' := isImageUntiltPoint_liftedUntiltPoint P A hA z hz hloc t'
      obtain ⟨w', hw'⟩ := hTo Kh p O V hC (liftedUntiltPoint P A hA z hz t')
      have hmv := untiltFieldNorm_liftedPointEval_shift hC P A hA z hz hB hD hD0 hA1' RR η' hL hη hR' hR'RR hcen m hm
      have hv' : ∀ f (hf : f ∈ liftedPointSupport P A hA z hz t'), w'.v f = vv (liftedPointHom P A hA z hz t' ⟨f, hf⟩) := by
        intro f hf; rw [hw'.2 f]; unfold UntiltPoint.seminorm; rw [dif_pos (show f ∈ (liftedUntiltPoint P A hA z hz t').R from hf)]; rfl
      have hcen' : w'.IsCentredAt R' := by
        refine ⟨fun f hf => ?_, fun f hf => ?_⟩
        · rw [hw'.1]; exact (hmv f hf).1
        · obtain ⟨hfm, h1, h2, -⟩ := hmv f hf
          rw [hv' f hfm]
          exact ⟨h1, h2.trans (hcen f hf).2⟩
      have hsame : HasSameGeometricCenter Ph (liftedUntiltPoint P A hA z hz t') R' := by
        refine ⟨⟨hR'RR, fun f hf => ?_⟩, ⟨fun f hf => (hmv f hf).1, fun f hf => ?_⟩, ?_⟩
        · have := hcen f hf
          unfold UntiltPoint.seminorm; rw [dif_pos (hR'RR hf)]; exact this
        · obtain ⟨hfm, h1, h2, -⟩ := hmv f hf
          unfold UntiltPoint.seminorm; rw [dif_pos (show f ∈ (liftedUntiltPoint P A hA z hz t').R from hfm)]
          exact ⟨h1, h2.trans (hcen f hf).2⟩
        · intro f hP hQ hf a ha
          obtain ⟨hfm, -, -, h3⟩ := hmv f hf
          have e : (algebraMap (UntiltRing V (liftedUntiltPoint P A hA z hz t').ξ) (UntiltField V (liftedUntiltPoint P A hA z hz t').ξ)
              (Ideal.Quotient.mk _ a) : UntiltField V P.ξ) = η' ⟨f, hR'RR hf⟩ := ha
          show (untiltFieldNorm V P.ξ (liftedPointHom P A hA z hz t' ⟨f, hQ⟩ - _) : ℝ) < 1
          rw [e]; exact h3
      have hE := hyp Ph (liftedUntiltPoint P A hA z hz t') R' wh w' hq hq' (hBX hR') hsame hPhw hw' hwh
      have hsJ : s ∈ J R' := by rw [hJS R' hR']; exact Submodule.subset_span hs
      have hle' := (hPt.norm Fh.var (hBX hR') hcen' hSfin hSne hSR (hJS R' hR')).2 s hsJ
      have hvs : w'.v s = vv (MvPolynomial.eval t' (MvPolynomial.map (untiltHomRestrict P A hA) (g s))) := by
        have h1 := toFun_pow_mul_eq_of_isUnitIn hcen' hDu (hSR hs) (k s)
        have hmem : mvPolynomialEvalCoords A z (g s) ∈ liftedPointSupport P A hA z hz t' := le_localizationAt _ _ (mvPolynomialEvalCoords_mem_adjoinCoords A z _)
        rw [← hg s hs, hv' _ hmem, liftedPointEval_mvPolynomialEvalCoords] at h1
        exact h1.symm
      rw [hE, ← hvs]; exact hle'
    have := hCB β
    rw [MvPolynomial.coeff_map, hvA] at this
    exact this
  · intro M hM
    rw [hg0, hval g0 hg0S]
    apply mvPolynomial_eval_le_of_coeff_le hna _ _ _ t ht1
    · exact (w.nonneg _).trans (hM g0 hg0S 0)
    · intro β; rw [MvPolynomial.coeff_map, hvA]; exact hM g0 hg0S β

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
