import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.ThetaCoordinateEvaluation
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.ValuationCharts.ImmediateExtensions
noncomputable section
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
namespace StandardEtaleLaw
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {D : ℕ}

theorem exists_formalFlow_of_standard_etale_form (τ : K →ₐ[k] PowerSeries K) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f)
    (cap : ℝ≥0) (hcap0 : 0 < cap) (hcap1 : cap < 1)
    (Sg : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω) (hSaff : ∃ B : Subalgebra (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) Ω, IsAffineModel (normValuation Ω) K B ∧ (Sg : Set Ω) = localizationAtCenter (normValuation Ω) B)
    (tt : Fin D → K) (x0 θ : K) (r : ℕ) (bd : Fin r → Fin D) (hbd : Function.Injective bd)
    (hbd_lt : ∀ i, ‖((tt (bd i) : K) : Ω)‖ < 1)
    (ϖ : k) (hϖ0 : ϖ ≠ 0) (hϖ : ‖algebraMap k Ω ϖ‖ < 1)
    (hprod : x0 * ∏ i, tt (bd i) = algebraMap k K ϖ) (hx0lt : ‖((x0 : K) : Ω)‖ < 1)
    (G : Polynomial (MvPolynomial (Option (Fin D)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))) (hmon : G.Monic)
    (hroot : (G.map (MvPolynomial.aeval fun o : Option (Fin D) => o.elim ((x0 : K) : Ω) fun i => ((tt i : K) : Ω)).toRingHom).eval
      ((θ : K) : Ω) = 0)
    (hunit : ‖(Polynomial.derivative (G.map (MvPolynomial.aeval fun o : Option (Fin D) =>
      o.elim ((x0 : K) : Ω) fun i => ((tt i : K) : Ω)).toRingHom)).eval ((θ : K) : Ω)‖ = 1)
    (hSg : Sg = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))
      (insert ((θ : K) : Ω) (insert ((x0 : K) : Ω) (Set.range fun i => ((tt i : K) : Ω))))))
    (hτt : ∀ i, τ (tt i) ∈ coeffsInSubalgebra Sg) (hτx0 : τ x0 ∈ coeffsInSubalgebra Sg) (hpoly : ∀ i, ∃ d, ∀ e, d < e → seriesCoeff τ e (tt i) = 0)
    (hax0 : ∀ i e, seriesCoeff τ e (tt (bd i)) / ((tt (bd i) : K) : Ω) ∈ Sg)
    (c : K) (hc1 : ‖(c : Ω)‖ ≤ 1) (hcfix : τ c = PowerSeries.C c) (hlaw : ∀ i, SatisfiesLawAt τ c (tt i))
    (hlaw0 : SatisfiesLawAt τ c x0) :
    ∃ A : FormalFlow K, A.cap = cap ∧ A.τ = τ ∧ A.Sg = Sg ∧ A.x0 = x0 ∧ A.ϖ = ϖ ∧
      ∃ e : Fin r ≃ Fin A.r, ∀ i, A.tt (A.bd (e i)) = tt (bd i) := by
  set vK : Fin (D + 1) → K := Fin.cons x0 tt with hvK
  set ttΩ : Fin D → Ω := fun i => ((tt i : K) : Ω) with httΩ0
  set vΩ : Fin (D + 1) → Ω := fun j => ((vK j : K) : Ω) with hvΩ0
  have hvΩc : vΩ = Fin.cons ((x0 : K) : Ω) ttΩ := by
    funext j; refine Fin.cases ?_ (fun i => ?_) j <;> simp [vΩ, vK, ttΩ]
  have hrange : Set.range vΩ = insert ((x0 : K) : Ω) (Set.range ttΩ) := by rw [hvΩc, Fin.range_cons]
  set G' : Polynomial (MvPolynomial (Fin (D + 1)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) :=
    G.map (MvPolynomial.rename (finSuccEquiv D).symm).toRingHom with hG'
  clear_value G'
  have hcomp : (fun o : Option (Fin D) => o.elim ((x0 : K) : Ω) ttΩ) = vΩ ∘ (finSuccEquiv D).symm := by
    funext o; cases o <;> simp [vΩ, vK, ttΩ]
  have hren : ∀ P : Polynomial (MvPolynomial (Option (Fin D)) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))),
      (P.map (MvPolynomial.rename (finSuccEquiv D).symm).toRingHom).map (MvPolynomial.aeval vΩ).toRingHom =
        P.map (MvPolynomial.aeval fun o : Option (Fin D) => o.elim ((x0 : K) : Ω) ttΩ).toRingHom := by
    intro P; rw [Polynomial.map_map]; congr 1
    refine RingHom.ext fun q => ?_
    simp only [RingHom.coe_comp, Function.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, MvPolynomial.aeval_rename]
    rw [hcomp]
  have hroot' : (G'.map (MvPolynomial.aeval vΩ).toRingHom).eval ((θ : K) : Ω) = 0 := by rw [hG', hren]; exact hroot
  have hunit' : ‖(Polynomial.derivative (G'.map (MvPolynomial.aeval vΩ).toRingHom)).eval ((θ : K) : Ω)‖ = 1 := by
    rw [hG', hren]; exact hunit
  have hSg' : Sg = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert ((θ : K) : Ω) (Set.range vΩ))) := by
    rw [hrange]; exact hSg
  have hτv : ∀ j, τ (vK j) ∈ coeffsInSubalgebra Sg := fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [vK] using hτx0
    · simpa [vK] using hτt i
  have hlawv : ∀ j, SatisfiesLawAt τ c (vK j) := fun j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · simpa [vK] using hlaw0
    · simpa [vK] using hlaw i
  set Y := Algebra.adjoin (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (insert ((θ : K) : Ω) (Set.range vΩ)) with hY
  set wΩ : Option (Fin (D + 1)) → Ω := fun o => o.elim (θ : Ω) vΩ with hwΩ
  let evO : MvPolynomial (Option (Fin (D + 1))) (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) →ₐ[Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)] K :=
    MvPolynomial.aeval fun o : Option (Fin (D + 1)) => o.elim θ vK
  have hcoe : ∀ p, ((evO p : K) : Ω) = MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) wΩ p := fun p => by
    have h := MvPolynomial.comp_aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) (f := fun o : Option (Fin (D + 1)) => o.elim θ vK)
      (K.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)))
    have h2 : (fun o : Option (Fin (D + 1)) => (K.val.restrictScalars (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω))) (o.elim θ vK)) = wΩ := by
      funext o; cases o <;> rfl
    rw [h2] at h
    exact AlgHom.congr_fun h p
  have hev : ∀ p, evalThetaCoords k vK θ (MvPolynomial.map (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) k) p) = evO p := fun p =>
    MvPolynomial.aeval_map_algebraMap k _ p
  have hYr : ∀ y ∈ Y, ∃ p, y = ((evO p : K) : Ω) := by
    intro y hy
    have hle : Y ≤ (MvPolynomial.aeval (R := Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) wΩ).range := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact ⟨MvPolynomial.X none, by simp [wΩ]⟩
      · exact ⟨MvPolynomial.X (some i), by simp [wΩ]⟩
    obtain ⟨p, hp⟩ := hle hy
    exact ⟨p, by rw [hcoe]; exact hp.symm⟩
  have hYK : (Y : Set Ω) ⊆ K := by
    intro y hy; obtain ⟨p, rfl⟩ := hYr y hy; exact (evO p).2
  have hθY : ((θ : K) : Ω) ∈ Y := Algebra.subset_adjoin (Set.mem_insert _ _)
  have hvY : ∀ j, vΩ j ∈ Y := fun j => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have hrootK : (evalCoeffs G' vK).eval θ = 0 := by
    apply Subtype.ext; rw [evalCoeffs, coe_eval_map_aeval]; exact hroot'
  have hderK : (((Polynomial.derivative (evalCoeffs G' vK)).eval θ : K) : Ω) =
      (Polynomial.derivative (G'.map (MvPolynomial.aeval vΩ).toRingHom)).eval ((θ : K) : Ω) := by
    rw [evalCoeffs, Polynomial.derivative_map, coe_eval_map_aeval, Polynomial.derivative_map]
  have hder0 : (Polynomial.derivative (evalCoeffs G' vK)).eval θ ≠ 0 := by
    intro h
    have h' := congrArg (fun x : K => ‖(x : Ω)‖) h
    rw [hderK, hunit'] at h'; simp at h'
  have hdY : (Polynomial.derivative (G'.map (MvPolynomial.aeval vΩ).toRingHom)).eval ((θ : K) : Ω) ∈ Y := by
    rw [Polynomial.derivative_map]; exact eval_map_aeval_mem_adjoin vΩ _ _
  have hderU : (((Polynomial.derivative (evalCoeffs G' vK)).eval θ : K) : Ω)⁻¹ ∈ localizationAtCenterSubalgebra (normValuation Ω) Y := by
    rw [hderK]; exact Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.LawPowerSeriesCoefficients.inv_mem_centerSubalgebra hdY (normValuation_eq_one_iff.2 hunit')
  have hτtU : ∀ j, τ (vK j) ∈ coeffsInSubalgebra (localizationAtCenterSubalgebra (normValuation Ω) Y) := fun j => hSg' ▸ hτv j
  have hθg : τ θ ∈ coeffsInSubalgebra (localizationAtCenterSubalgebra (normValuation Ω) Y) := apply_root_mem_coeffsInSubalgebra _ τ hτ0 vK θ G' hτtU (LawPowerSeriesCoefficients.le_centerSubalgebra Y hθY) hrootK hder0 hderU
  have hYco : ∀ y : K, (y : Ω) ∈ Y → ∀ e, seriesCoeff τ e y ∈ localizationAtCenterSubalgebra (normValuation Ω) Y := by
    intro y hy e
    obtain ⟨p, hp⟩ := hYr _ hy
    have hyp : y = evO p := Subtype.ext hp
    have := apply_aeval_mem_coeffsInSubalgebra (localizationAtCenterSubalgebra (normValuation Ω) Y) τ (fun o : Option (Fin (D + 1)) => o.elim θ vK)
      (by rintro (_ | i); exacts [hθg, hτtU i]) p
    rw [hyp]; exact this e
  have hSgco : ∀ (f : K) e, (f : Ω) ∈ Sg → seriesCoeff τ e f ∈ Sg := by
    intro f e hf; rw [hSg'] at hf ⊢; exact seriesCoeff_mem_centerSubalgebra τ hτ0 Y hYK hYco f hf e
  obtain ⟨B, hB, hBS⟩ := id hSaff
  have hBU : ∀ g ∈ B, g ∈ localizationAtCenterSubalgebra (normValuation Ω) Y := by
    intro g hg; rw [← hSg']; show g ∈ (Sg : Set Ω); rw [hBS]; exact ⟨g, hg, 1, one_mem _, by simp, by simp⟩
  have hUfrac : ∀ z ∈ localizationAtCenterSubalgebra (normValuation Ω) Y, ∃ p q, ((evalThetaCoords k vK θ q : K) : Ω) ≠ 0 ∧
      z = ((evalThetaCoords k vK θ p : K) : Ω) / ((evalThetaCoords k vK θ q : K) : Ω) := by
    rintro z ⟨a, ha, b, hb, hb1, rfl⟩
    obtain ⟨p, rfl⟩ := hYr a ha
    obtain ⟨q, rfl⟩ := hYr b hb
    refine ⟨MvPolynomial.map (algebraMap _ k) p, MvPolynomial.map (algebraMap _ k) q, ?_, by rw [hev, hev]⟩
    rw [hev]; intro h0; rw [h0, map_zero] at hb1; exact zero_ne_one hb1
  have hfrac : ∀ x : K, ∃ p q, evalThetaCoords k vK θ q ≠ 0 ∧ x = evalThetaCoords k vK θ p / evalThetaCoords k vK θ q := by
    intro x
    obtain ⟨g, hg, h, hh, hx⟩ := (hB.2.2 (x : Ω)).1 x.2
    obtain ⟨p1, q1, hq1, rfl⟩ := hUfrac g (hBU g hg)
    obtain ⟨p2, q2, hq2, rfl⟩ := hUfrac h (hBU h hh)
    by_cases hp2 : ((evalThetaCoords k vK θ p2 : K) : Ω) = 0
    · refine ⟨0, 1, by simp, ?_⟩
      apply Subtype.ext; rw [hx, hp2]; simp
    · refine ⟨p1 * q2, q1 * p2, ?_, ?_⟩
      · intro h0; apply mul_ne_zero hq1 hp2
        have := congrArg (fun z : K => (z : Ω)) h0; simpa using this
      · apply Subtype.ext; rw [hx]; simp only [map_mul, IntermediateField.coe_div, IntermediateField.coe_mul]
        field_simp
  set Gk : Polynomial (MvPolynomial (Fin (D + 1)) k) := G'.map (MvPolynomial.map (algebraMap (Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization.groundValuationRing k (normValuation Ω)) k)) with hGk
  have hmapk : Gk.map (MvPolynomial.aeval (R := k) vΩ).toRingHom = G'.map (MvPolynomial.aeval vΩ).toRingHom := by
    rw [hGk, Polynomial.map_map]
    congr 1
    exact RingHom.ext fun p => MvPolynomial.aeval_map_algebraMap k vΩ p
  have hsepθ := isSeparable_of_derivative_eval_ne_zero vΩ ((θ : K) : Ω) Gk (by rw [hGk, hG']; exact (hmon.map _).map _) (by rw [hmapk]; exact hroot')
    (by rw [hmapk]; intro h; rw [h] at hunit'; simp at hunit')
  have hsepv : ∀ f : K, IsSeparable (IntermediateField.adjoin k (Set.range vΩ)) (f : Ω) := by
    intro f
    obtain ⟨g, hg, h, hh, hx⟩ := (hB.2.2 (f : Ω)).1 f.2
    refine isSeparable_of_mem_fractionField vΩ _ hsepθ ?_
    rw [hx]
    exact div_mem (localizationAtCenter_subset_fractionField Y ((mem_centerSubalgebra_iff _ _).1 (hBU g hg)))
      (localizationAtCenter_subset_fractionField Y ((mem_centerSubalgebra_iff _ _).1 (hBU h hh)))
  have hx0F : ((x0 : K) : Ω) ∈ IntermediateField.adjoin k (Set.range ttΩ) := by
    have hP : ((∏ i, tt (bd i) : K) : Ω) ≠ 0 := by
      intro h0
      have := congrArg (fun z : K => (z : Ω)) hprod
      simp only [IntermediateField.coe_mul] at this
      rw [h0, mul_zero] at this
      have h' : (algebraMap k Ω) ϖ = 0 := by
        rw [show (algebraMap k Ω) ϖ = ((algebraMap k K ϖ : K) : Ω) from rfl]; exact this.symm
      exact hϖ0 ((map_eq_zero_iff _ (algebraMap k Ω).injective).1 h')
    have hx : ((x0 : K) : Ω) = algebraMap k Ω ϖ / ((∏ i, tt (bd i) : K) : Ω) := by
      rw [eq_div_iff hP, ← IntermediateField.coe_mul, hprod]; rfl
    rw [hx]
    refine div_mem (IntermediateField.algebraMap_mem _ _) ?_
    rw [IntermediateField.coe_prod]
    exact prod_mem fun i _ => IntermediateField.subset_adjoin _ _ ⟨bd i, rfl⟩
  have hF : IntermediateField.adjoin k (Set.range vΩ) = IntermediateField.adjoin k (Set.range ttΩ) := by
    rw [hrange]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact hx0F
      · exact IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    · exact IntermediateField.adjoin.mono _ _ _ (Set.subset_insert _ _)
  have hsep : ∀ f : K, IsSeparable (IntermediateField.adjoin k (Set.range ttΩ)) (f : Ω) := by
    intro f; rw [← hF]; exact hsepv f
  have hrootKk : (evalCoeffs Gk vK).eval θ = 0 := by rw [hGk, evalCoeffs_map_algebraMap]; exact hrootK
  have hder0k : (Polynomial.derivative (evalCoeffs Gk vK)).eval θ ≠ 0 := by rw [hGk, evalCoeffs_map_algebraMap]; exact hder0
  have hmemS : ∀ y ∈ insert ((θ : K) : Ω) (insert ((x0 : K) : Ω) (Set.range ttΩ)), y ∈ Sg := by
    intro y hy; rw [hSg]; exact LawPowerSeriesCoefficients.le_centerSubalgebra _ (Algebra.subset_adjoin hy)
  refine ⟨{
    τ := τ
    τ0 := hτ0
    cap := cap
    cap_pos := hcap0
    cap_lt := hcap1
    Sg := Sg
    Sg_aff := hSaff
    Sg_co := hSgco
    D := D
    tt := tt
    tt_mem := fun i => hmemS _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
    sepAlg := hsep
    r := r
    bd := bd
    bd_inj := hbd
    bd_lt := hbd_lt
    ϖ := ϖ
    ϖ_ne := hϖ0
    ϖ_lt := hϖ
    x0 := x0
    x0_mem := hmemS _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
    x0_lt := hx0lt
    prod_eq := hprod
    ax0 := hax0
    θ := θ
    G := G
    G_monic := hmon
    G_root := hroot
    G_unit := hunit
    Sg_std := by rw [hSg]; rfl
    poly := hpoly
    lawc := c
    law_le := hc1
    toPowerSeries_lawConstant := hcfix
    law := fun f e₁ e₂ => satisfiesLawAt_of_satisfiesLawAt_coords τ hτ0 vK θ Gk hrootKk hder0k hfrac c hlawv f e₁ e₂ },
    rfl, rfl, rfl, rfl, rfl, Equiv.refl _, fun i => rfl⟩

end StandardEtaleLaw
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
