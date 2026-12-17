import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.TiltCorrespondence.MvPolynomialEvalCoords
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartLiftBalls
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.UntiltPointOfCoords
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.EvalContinuityOfCoeffsBounded
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.CoordsLocalization
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.WittClassAbsoluteValue
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.AwayUnits
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.GaussNormRoots Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltPointOfChartLift Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IdealNormDescentAlongLocalProduct (adjoinCoords eval_add_sub_eval_lt_one_of_coeffsBounded div_sub_div_lt_one_of_isNonarchimedean eq_one_of_sub_lt_one lt_one_iff_of_sub_lt_one CoeffsBounded untiltFieldAbsoluteValue isNonarchimedean_untiltFieldAbsoluteValue mvPolynomialEvalCoords mvPolynomialEvalCoords_mem_adjoinCoords coord_mem_adjoinCoords adjoinCoords_le_away exists_mvPolynomialEvalCoords_mul_eq_of_mem_spec_away)
universe u

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Λ K Kh : Type u} [CommRing Λ] [Field K] [Field Kh] [Algebra Λ K] [Algebra Λ Kh] [Algebra K Kh]
  [IsScalarTower Λ K Kh] [FaithfulSMul Λ Kh] {mm : ℕ} {tt : Fin mm → Λ}

variable {V : PerfectCompleteValuation p O} (hC : UntiltFieldIsValued V) (P : UntiltPoint V Λ K tt) (A : Subalgebra Λ K) (hA : A ≤ P.R) {n : ℕ}
  (z : Fin n → Kh) (hz : AlgebraicIndependent K z) [IsDomain (UntiltRing V P.ξ)]

noncomputable abbrev liftedPointSupport (t : Fin n → UntiltField V P.ξ) : Subalgebra Λ Kh :=
  localizationAt (adjoinCoords A z) (RingHom.ker (evalCoordsHom P A hA z hz t))

noncomputable abbrev liftedPointHom (t : Fin n → UntiltField V P.ξ) : liftedPointSupport P A hA z hz t →+* UntiltField V P.ξ :=
  localizationKerLift V (adjoinCoords A z) P.ξ (evalCoordsHom P A hA z hz t)

theorem liftedPointEval_mvPolynomialEvalCoords (t : Fin n → UntiltField V P.ξ) (mp : MvPolynomial (Fin n) A) (h : mvPolynomialEvalCoords A z mp ∈ liftedPointSupport P A hA z hz t) :
    liftedPointHom P A hA z hz t ⟨mvPolynomialEvalCoords A z mp, h⟩ = MvPolynomial.eval t (MvPolynomial.map (untiltHomRestrict P A hA) mp) := by
  rw [MvPolynomial.eval_map, ← evalCoordsHom_mvPolynomialEvalCoords P A hA z hz t mp]
  exact localizationKerLift_coe V (adjoinCoords A z) P.ξ (evalCoordsHom P A hA z hz t) ⟨mvPolynomialEvalCoords A z mp, mvPolynomialEvalCoords_mem_adjoinCoords A z mp⟩

theorem untiltFieldNorm_liftedPointEval_shift (hB : ChartAxioms Λ) {D : Kh} (hD : D ∈ adjoinCoords A z) (hD0 : D ≠ 0)
    (hA1 : ∀ a : A, untiltFieldAbsoluteValue V hC P.dist (untiltHomRestrict P A hA a) ≤ 1)
    (RR : Subalgebra Λ Kh) (η' : RR →+* UntiltField V P.ξ) (hL : adjoinCoords A z ≤ RR)
    (hη : ∀ (a : A) (ha : algebraMap K Kh a ∈ RR), η' ⟨_, ha⟩ = P.η ⟨a, hA a.2⟩)
    {R' : Subalgebra Λ Kh} (hR' : R' ∈ spec (away (adjoinCoords A z) D)) (hR'R : R' ≤ RR)
    (hcen : ∀ f (hf : f ∈ R'), untiltFieldAbsoluteValue V hC P.dist (η' ⟨f, hR'R hf⟩) ≤ 1 ∧
      (untiltFieldAbsoluteValue V hC P.dist (η' ⟨f, hR'R hf⟩) < 1 ↔ ¬ IsUnitIn R' f))
    (m : Fin n → UntiltField V P.ξ) (hm : ∀ i, untiltFieldAbsoluteValue V hC P.dist (m i) < 1) :
    ∀ f (hf : f ∈ R'), ∃ hfm : f ∈ liftedPointSupport P A hA z hz
        (fun i => η' ⟨z i, hL (coord_mem_adjoinCoords A z i)⟩ + m i),
      untiltFieldAbsoluteValue V hC P.dist (liftedPointHom P A hA z hz (fun i => η' ⟨z i, hL (coord_mem_adjoinCoords A z i)⟩ + m i) ⟨f, hfm⟩) ≤ 1 ∧
      (untiltFieldAbsoluteValue V hC P.dist (liftedPointHom P A hA z hz (fun i => η' ⟨z i, hL (coord_mem_adjoinCoords A z i)⟩ + m i) ⟨f, hfm⟩) < 1 ↔
        untiltFieldAbsoluteValue V hC P.dist (η' ⟨f, hR'R hf⟩) < 1) ∧
      untiltFieldAbsoluteValue V hC P.dist (liftedPointHom P A hA z hz (fun i => η' ⟨z i, hL (coord_mem_adjoinCoords A z i)⟩ + m i) ⟨f, hfm⟩ -
        η' ⟨f, hR'R hf⟩) < 1 := by
  intro f hf
  set t : Fin n → UntiltField V P.ξ := fun i => η' ⟨z i, hL (coord_mem_adjoinCoords A z i)⟩ with ht
  set vv := untiltFieldAbsoluteValue V hC P.dist
  have hna := isNonarchimedean_untiltFieldAbsoluteValue V hC P.dist
  obtain ⟨mb, mc, hbc, hcu⟩ := exists_mvPolynomialEvalCoords_mul_eq_of_mem_spec_away hB A z hD hD0 hR' hf
  have hLR : ∀ x ∈ adjoinCoords A z, x ∈ R' := fun x hx =>
    ((hB.spec_iff (A := away (adjoinCoords A z) D) (R := R')).mp hR').2.1 (adjoinCoords_le_away A z D hx)
  have ht1 : ∀ i, vv (t i) ≤ 1 := fun i => (hcen (z i) (hLR _ (coord_mem_adjoinCoords A z i))).1
  have hCB : ∀ mp : MvPolynomial (Fin n) A, CoeffsBounded vv 1 (MvPolynomial.map (untiltHomRestrict P A hA) mp) := by
    intro mp β; rw [MvPolynomial.coeff_map]; exact hA1 _
  have eT : ∀ mp, η' ⟨mvPolynomialEvalCoords A z mp, hL (mvPolynomialEvalCoords_mem_adjoinCoords A z mp)⟩ = MvPolynomial.eval t (MvPolynomial.map (untiltHomRestrict P A hA) mp) := by
    intro mp; rw [MvPolynomial.eval_map]; exact apply_mvPolynomialEvalCoords_of_eq_on_base P A hA z RR η' hL hη mp
  have eM : ∀ mp (h : mvPolynomialEvalCoords A z mp ∈ liftedPointSupport P A hA z hz (fun i => t i + m i)),
      liftedPointHom P A hA z hz (fun i => t i + m i) ⟨mvPolynomialEvalCoords A z mp, h⟩ =
      MvPolynomial.eval (fun i => t i + m i) (MvPolynomial.map (untiltHomRestrict P A hA) mp) :=
    fun mp h => liftedPointEval_mvPolynomialEvalCoords P A hA z hz _ mp h
  have hmove : ∀ mp, vv (MvPolynomial.eval (fun i => t i + m i) (MvPolynomial.map (untiltHomRestrict P A hA) mp) -
      MvPolynomial.eval t (MvPolynomial.map (untiltHomRestrict P A hA) mp)) < 1 :=
    fun mp => eval_add_sub_eval_lt_one_of_coeffsBounded hna _ (hCB mp) t m ht1 hm
  have hc1 : vv (η' ⟨mvPolynomialEvalCoords A z mc, hL (mvPolynomialEvalCoords_mem_adjoinCoords A z mc)⟩) = 1 := by
    have h := hcen _ (hLR _ (mvPolynomialEvalCoords_mem_adjoinCoords A z mc))
    exact le_antisymm h.1 (not_lt.mp fun hlt => (h.2.mp hlt) hcu)
  rw [eT] at hc1
  have hcm1 := eq_one_of_sub_lt_one hna hc1 (hmove mc)
  have hcm0 : MvPolynomial.eval (fun i => t i + m i) (MvPolynomial.map (untiltHomRestrict P A hA) mc) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hcm1; exact zero_ne_one hcm1
  have hc0 : mvPolynomialEvalCoords A z mc ≠ 0 := hcu.2.1
  have hfeq : f = mvPolynomialEvalCoords A z mb * (mvPolynomialEvalCoords A z mc)⁻¹ := by rw [hbc]; field_simp
  have hnq : (⟨mvPolynomialEvalCoords A z mc, mvPolynomialEvalCoords_mem_adjoinCoords A z mc⟩ : adjoinCoords A z) ∉
      RingHom.ker (evalCoordsHom P A hA z hz (fun i => t i + m i) : adjoinCoords A z →+* UntiltField V P.ξ) := by
    rw [RingHom.mem_ker]
    show evalCoordsHom P A hA z hz _ _ ≠ 0
    rw [evalCoordsHom_mvPolynomialEvalCoords, ← MvPolynomial.eval_map]; exact hcm0
  have hfm : f ∈ liftedPointSupport P A hA z hz (fun i => t i + m i) := by
    rw [hfeq]
    exact Subalgebra.mul_mem _ (le_localizationAt _ _ (mvPolynomialEvalCoords_mem_adjoinCoords A z mb)) (inv_mem_localizationAt _ _ hnq)
  refine ⟨hfm, ?_⟩
  have hbR : mvPolynomialEvalCoords A z mb ∈ liftedPointSupport P A hA z hz (fun i => t i + m i) := le_localizationAt _ _ (mvPolynomialEvalCoords_mem_adjoinCoords A z mb)
  have hcR : mvPolynomialEvalCoords A z mc ∈ liftedPointSupport P A hA z hz (fun i => t i + m i) := le_localizationAt _ _ (mvPolynomialEvalCoords_mem_adjoinCoords A z mc)
  have hmulm : (⟨f, hfm⟩ : liftedPointSupport P A hA z hz (fun i => t i + m i)) * ⟨mvPolynomialEvalCoords A z mc, hcR⟩ = ⟨mvPolynomialEvalCoords A z mb, hbR⟩ := Subtype.ext (by
    simp only [MulMemClass.mk_mul_mk]; exact hbc.symm)
  have hmul' : (⟨f, hR'R hf⟩ : RR) * ⟨mvPolynomialEvalCoords A z mc, hL (mvPolynomialEvalCoords_mem_adjoinCoords A z mc)⟩ = ⟨mvPolynomialEvalCoords A z mb, hL (mvPolynomialEvalCoords_mem_adjoinCoords A z mb)⟩ :=
    Subtype.ext (by simp only [MulMemClass.mk_mul_mk]; exact hbc.symm)
  have h1 := congrArg (liftedPointHom P A hA z hz (fun i => t i + m i)) hmulm
  have h2 := congrArg η' hmul'
  rw [map_mul, eM, eM] at h1
  rw [map_mul, eT, eT] at h2
  have hc0' : MvPolynomial.eval t (MvPolynomial.map (untiltHomRestrict P A hA) mc) ≠ 0 := by
    intro h0; rw [h0, map_zero] at hc1; exact zero_ne_one hc1
  have hfm' : liftedPointHom P A hA z hz (fun i => t i + m i) ⟨f, hfm⟩ = MvPolynomial.eval (fun i => t i + m i) (MvPolynomial.map (untiltHomRestrict P A hA) mb) /
      MvPolynomial.eval (fun i => t i + m i) (MvPolynomial.map (untiltHomRestrict P A hA) mc) := by
    rw [eq_div_iff hcm0]; exact h1
  have hf' : η' ⟨f, hR'R hf⟩ = MvPolynomial.eval t (MvPolynomial.map (untiltHomRestrict P A hA) mb) /
      MvPolynomial.eval t (MvPolynomial.map (untiltHomRestrict P A hA) mc) := by
    rw [eq_div_iff hc0']; exact h2
  have hb1 : vv (MvPolynomial.eval t (MvPolynomial.map (untiltHomRestrict P A hA) mb)) ≤ 1 :=
    mvPolynomial_eval_le_of_coeff_le hna _ zero_le_one (hCB mb) t ht1
  have hbm1 : vv (MvPolynomial.eval (fun i => t i + m i) (MvPolynomial.map (untiltHomRestrict P A hA) mb)) ≤ 1 := by
    apply mvPolynomial_eval_le_of_coeff_le hna _ zero_le_one (hCB mb)
    intro i; exact (hna _ _).trans (max_le (ht1 i) (hm i).le)
  rw [hfm', hf', map_div₀, map_div₀, hcm1, hc1, div_one, div_one]
  exact ⟨hbm1, lt_one_iff_of_sub_lt_one hna hbm1 hb1 (hmove mb), div_sub_div_lt_one_of_isNonarchimedean hna hb1 hc1 hcm1 (hmove mb) (hmove mc)⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.NormDescentAlongLocallyProductMap
