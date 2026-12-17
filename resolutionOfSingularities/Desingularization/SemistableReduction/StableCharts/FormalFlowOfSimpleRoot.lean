import Desingularization.SemistableReduction.StableCharts.PrimitiveCoordinateAdjoin
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
namespace CompositionLaw
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows.LawPowerSeries
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {D : ℕ}

theorem exists_formalFlow_of_simpleRoot (τ : K →ₐ[k] PowerSeries K) (hτ0 : ∀ f, PowerSeries.constantCoeff (τ f) = f)
    (cap : ℝ≥0) (hcap0 : 0 < cap) (hcap1 : cap < 1)
    (Sg : Subalgebra k Ω) (hSaff : ∃ B : Subalgebra k Ω, IsAffineModel (normValuation Ω) K B ∧ (Sg : Set Ω) = localizationSetAtCenter (normValuation Ω) B)
    (tt : Fin D → K) (θ : K) (G : Polynomial (MvPolynomial (Fin D) k)) (hmon : G.Monic)
    (hroot : (G.map (MvPolynomial.aeval fun i => ((tt i : K) : Ω)).toRingHom).eval ((θ : K) : Ω) = 0)
    (hunit : ‖(Polynomial.derivative (G.map (MvPolynomial.aeval fun i => ((tt i : K) : Ω)).toRingHom)).eval ((θ : K) : Ω)‖ = 1)
    (hSg : Sg = localizationAtCenterSubalgebra (normValuation Ω) (Algebra.adjoin k (insert ((θ : K) : Ω) (Set.range fun i => ((tt i : K) : Ω)))))
    (hτt : ∀ i, τ (tt i) ∈ powerSeriesCoeffsIn Sg) (hpoly : ∀ i, ∃ d, ∀ e, d < e → powerSeriesCoeff τ e (tt i) = 0)
    (c : K) (hc1 : ‖(c : Ω)‖ ≤ 1) (hcfix : τ c = PowerSeries.C c) (hlaw : ∀ i, CompositionLawAt τ c (tt i)) :
    ∃ A : FormalFlow K, A.cap = cap ∧ A.τ = τ := by
  set ttΩ : Fin D → Ω := fun i => ((tt i : K) : Ω) with httΩ
  set Y := Algebra.adjoin k (insert ((θ : K) : Ω) (Set.range ttΩ)) with hY
  set vΩ : Option (Fin D) → Ω := fun o => o.elim (θ : Ω) ttΩ with hvΩ
  have hYr : ∀ y ∈ Y, ∃ p, y = ((evalPrimitiveCoordinates k tt θ p : K) : Ω) := by
    intro y hy
    have hle : Y ≤ (MvPolynomial.aeval (R := k) vΩ).range := by
      refine Algebra.adjoin_le ?_
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact ⟨MvPolynomial.X none, by simp [vΩ]⟩
      · exact ⟨MvPolynomial.X (some i), by simp [vΩ]⟩
    obtain ⟨p, hp⟩ := hle hy
    exact ⟨p, by rw [coe_evalPrimitiveCoordinates]; exact hp.symm⟩
  have hYK : (Y : Set Ω) ⊆ K := by
    intro y hy; obtain ⟨p, rfl⟩ := hYr y hy; exact (evalPrimitiveCoordinates k tt θ p).2
  have hθY : ((θ : K) : Ω) ∈ Y := Algebra.subset_adjoin (Set.mem_insert _ _)
  have httY : ∀ i, ttΩ i ∈ Y := fun i => Algebra.subset_adjoin (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  have hrootK : (mapAevalCoordinates G tt).eval θ = 0 := by
    apply Subtype.ext; rw [mapAevalCoordinates, coe_eval_map_aeval]; exact hroot
  have hderK : (((Polynomial.derivative (mapAevalCoordinates G tt)).eval θ : K) : Ω) =
      (Polynomial.derivative (G.map (MvPolynomial.aeval ttΩ).toRingHom)).eval ((θ : K) : Ω) := by
    rw [mapAevalCoordinates, Polynomial.derivative_map, coe_eval_map_aeval, Polynomial.derivative_map]
  have hder0 : (Polynomial.derivative (mapAevalCoordinates G tt)).eval θ ≠ 0 := by
    intro h
    have h' := congrArg (fun x : K => ‖(x : Ω)‖) h
    rw [hderK, hunit] at h'; simp at h'
  have hdY : (Polynomial.derivative (G.map (MvPolynomial.aeval ttΩ).toRingHom)).eval ((θ : K) : Ω) ∈ Y := by
    rw [Polynomial.derivative_map]; exact eval_map_aeval_mem_adjoin ttΩ _ _
  have hderU : (((Polynomial.derivative (mapAevalCoordinates G tt)).eval θ : K) : Ω)⁻¹ ∈ localizationAtCenterSubalgebra (normValuation Ω) Y := by
    rw [hderK]; exact inv_mem_centerSubalgebra_of_normValuation_eq_one hdY (normValuation_eq_one_iff.2 hunit)
  have hτtU : ∀ i, τ (tt i) ∈ powerSeriesCoeffsIn (localizationAtCenterSubalgebra (normValuation Ω) Y) := fun i => hSg ▸ hτt i
  have hθg : τ θ ∈ powerSeriesCoeffsIn (localizationAtCenterSubalgebra (normValuation Ω) Y) :=
    apply_root_mem_powerSeriesCoeffsIn _ τ hτ0 tt θ G hτtU (LawPowerSeries.le_centerSubalgebra Y hθY) hrootK hder0 hderU
  have hYco : ∀ y : K, (y : Ω) ∈ Y → ∀ e, powerSeriesCoeff τ e y ∈ localizationAtCenterSubalgebra (normValuation Ω) Y := by
    intro y hy e
    obtain ⟨p, hp⟩ := hYr _ hy
    have hyp : y = evalPrimitiveCoordinates k tt θ p := Subtype.ext hp
    have := map_aeval_mem_powerSeriesCoeffsIn (localizationAtCenterSubalgebra (normValuation Ω) Y) τ (fun o : Option (Fin D) => o.elim θ tt)
      (by rintro (_ | i); exacts [hθg, hτtU i]) p
    rw [hyp]; exact this e
  have hSgco : ∀ (f : K) e, (f : Ω) ∈ Sg → powerSeriesCoeff τ e f ∈ Sg := by
    intro f e hf; rw [hSg] at hf ⊢; exact powerSeriesCoeff_mem_centerSubalgebra τ hτ0 Y hYK hYco f hf e
  obtain ⟨B, hB, hBS⟩ := hSaff
  have hBU : ∀ g ∈ B, g ∈ localizationAtCenterSubalgebra (normValuation Ω) Y := by
    intro g hg; rw [← hSg]; show g ∈ (Sg : Set Ω); rw [hBS]
    exact ⟨g, hg, 1, one_mem _, by simp, by simp⟩
  have hUfrac : ∀ z ∈ localizationAtCenterSubalgebra (normValuation Ω) Y, ∃ p q, ((evalPrimitiveCoordinates k tt θ q : K) : Ω) ≠ 0 ∧
      z = ((evalPrimitiveCoordinates k tt θ p : K) : Ω) / ((evalPrimitiveCoordinates k tt θ q : K) : Ω) := by
    rintro z ⟨a, ha, b, hb, hb1, rfl⟩
    obtain ⟨p, rfl⟩ := hYr a ha
    obtain ⟨q, rfl⟩ := hYr b hb
    refine ⟨p, q, ?_, rfl⟩
    intro h0; rw [h0, map_zero] at hb1; exact zero_ne_one hb1
  have hfrac : ∀ x : K, ∃ p q, evalPrimitiveCoordinates k tt θ q ≠ 0 ∧ x = evalPrimitiveCoordinates k tt θ p / evalPrimitiveCoordinates k tt θ q := by
    intro x
    obtain ⟨g, hg, h, hh, hx⟩ := (hB.2.2 (x : Ω)).1 x.2
    obtain ⟨p1, q1, hq1, rfl⟩ := hUfrac g (hBU g hg)
    obtain ⟨p2, q2, hq2, rfl⟩ := hUfrac h (hBU h hh)
    by_cases hp2 : ((evalPrimitiveCoordinates k tt θ p2 : K) : Ω) = 0
    · refine ⟨0, 1, by simp, ?_⟩
      apply Subtype.ext; rw [hx, hp2]; simp
    · refine ⟨p1 * q2, q1 * p2, ?_, ?_⟩
      · intro h0; apply mul_ne_zero hq1 hp2
        have := congrArg (fun z : K => (z : Ω)) h0; simpa using this
      · apply Subtype.ext; rw [hx]
        simp only [map_mul, IntermediateField.coe_div, IntermediateField.coe_mul]
        field_simp
  have hsepθ := isSeparable_of_derivative_ne_zero ttΩ ((θ : K) : Ω) G hmon hroot
    (by intro h; rw [h] at hunit; simp at hunit)
  have hsep : ∀ f : K, IsSeparable (IntermediateField.adjoin k (Set.range ttΩ)) (f : Ω) := by
    intro f
    obtain ⟨g, hg, h, hh, hx⟩ := (hB.2.2 (f : Ω)).1 f.2
    refine isSeparable_of_mem_fractionField_adjoin ttΩ _ hsepθ ?_
    rw [hx]
    exact div_mem (localizationAtCenter_subset_fractionField Y ((mem_centerSubalgebra_iff _ _).1 (hBU g hg)))
      (localizationAtCenter_subset_fractionField Y ((mem_centerSubalgebra_iff _ _).1 (hBU h hh)))
  refine ⟨{
    τ := τ
    τ0 := hτ0
    cap := cap
    cap_pos := hcap0
    cap_lt := hcap1
    Sg := Sg
    Sg_aff := ⟨B, hB, hBS⟩
    Sg_co := hSgco
    D := D
    tt := tt
    tt_mem := fun i => by rw [hSg]; exact LawPowerSeries.le_centerSubalgebra Y (httY i)
    sepAlg := hsep
    θ := θ
    G := G
    G_monic := hmon
    G_root := hroot
    G_unit := hunit
    Sg_std := by rw [hSg]; rfl
    poly := hpoly
    lawc := c
    law_le := hc1
    toPowerSeries_lawConst := hcfix
    law := fun f e₁ e₂ => compositionLawAt_of_coords τ hτ0 tt θ G hrootK hder0 hfrac c hlaw f e₁ e₂ }, rfl, rfl⟩

end CompositionLaw
end Desingularization.SemistableReduction.FormalFlows
