import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.ChartExtension
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.WittChartLifts
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity

namespace ChartLiftAtCenter

variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']
variable {p : ℕ} [hp : Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {V : PerfectCompleteValuation p O} {m : ℕ} {t : Fin m → Λ} {π : IdealSheaf Λ K} {U : PointSpace Λ K}

theorem exists_ringHom_untiltRing_extends_eval (c : ZariskiChart p π U) (ι : K →ₐ[Λ] K') (P : UntiltPoint V Λ K' t)
    (hA : ∀ a ∈ c.A, ι a ∈ P.R ∧ P.seminorm (ι a) ≤ 1)
    (hlt : P.seminorm (ι ((∏ i, c.xA i ^ c.C.α i : c.A) : K)) < 1) :
    ∃ η : c.S →+* UntiltRing V P.ξ, η (c.C.definingEquation p) = 0 ∧ ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a →
      ∃ h : ι (a : K) ∈ P.R, algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (η s) = P.η ⟨_, h⟩ := by
  have hN := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V
  have hξ := P.dist
  let ι₀ : c.A →+* P.R :=
    (ι.toRingHom.comp c.A.val.toRingHom).codRestrict P.R (fun a => (hA a a.2).1)
  let f₀ : c.A →+* UntiltField V P.ξ := P.η.comp ι₀
  have hf₀ : ∀ x : c.A, f₀ x = P.η ⟨ι (x : K), (hA x x.2).1⟩ := fun x => rfl
  have hnC : ∀ x : c.A, P.seminorm (ι (x : K)) = (untiltFieldNorm V P.ξ (f₀ x) : ℝ) := by
    intro x
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm, dif_pos (hA x x.2).1, hf₀]
  have hrange : ∀ x, f₀ x ∈ (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)).range := by
    intro x
    have h1 := (hA x x.2).2
    rw [hnC] at h1
    obtain ⟨y, hy⟩ := (UntiltFieldNorm.untiltFieldNorm_le_one_iff V P.ξ hN hξ (f₀ x)).1 (by exact_mod_cast h1)
    exact ⟨y, hy⟩
  have hinj : Function.Injective (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)) := IsFractionRing.injective _ _
  obtain ⟨η', hη'⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.PrecompleteLifting.exists_ringHom_comp_eq_of_forall_mem_range _ hinj f₀ hrange
  have h1 : untiltRingNorm V P.ξ (η' (∏ i, c.xA i ^ c.C.α i)) < 1 := by
    have := hlt
    rw [hnC, ← hη', UntiltFieldNorm.untiltFieldNorm_algebraMap V P.ξ hN hξ] at this
    exact_mod_cast this
  have := AdicCompleteQuotientLift.isAdicComplete_span_of_norm_lt_one V hξ _ h1
  obtain ⟨ψ, hψ⟩ := AdicCompleteQuotientLift.exists_quotient_lift_of_isAdicComplete c _ η' rfl
  refine ⟨ψ.comp (Ideal.Quotient.mk _), ?_, fun a s hs => ⟨(hA a a.2).1, ?_⟩⟩
  · show ψ (Ideal.Quotient.mk _ (c.C.definingEquation p)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero]
  · show algebraMap _ _ (ψ (Ideal.Quotient.mk _ s)) = _
    rw [hs, hψ, hη']
    rfl

theorem exists_lift_coord_eq_definingEquation_mem_span (c : ZariskiChart p π U) (ι : K →ₐ[Λ] K') (P : UntiltPoint V Λ K' t)
    (hA : ∀ a ∈ c.A, ι a ∈ P.R ∧ P.seminorm (ι a) ≤ 1)
    (hlt : P.seminorm (ι ((∏ i, c.xA i ^ c.C.α i : c.A) : K)) < 1) (y : Fin c.n → WittVector p O)
    (hy : ∀ l, ∃ h : ι ((c.xA l : c.A) : K) ∈ P.R,
      algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (y l)) = P.η ⟨_, h⟩) :
    ∃ j : c.S →+* WittVector p O, (∀ l, j (c.C.coord l) = y l) ∧ j (c.C.definingEquation p) ∈ Ideal.span {P.ξ} ∧
      ∀ (a : c.A) (s : c.S), Ideal.Quotient.mk _ s = c.fch.ι a →
        ∃ h : ι (a : K) ∈ P.R, algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (j s)) = P.η ⟨_, h⟩ := by
  obtain ⟨η, hFF, hη⟩ := exists_ringHom_untiltRing_extends_eval c ι P hA hlt
  have hinj : Function.Injective (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)) := IsFractionRing.injective _ _
  have hηt : ∀ l, Ideal.Quotient.mk (Ideal.span {P.ξ}) (y l) = η (c.C.coord l) := by
    intro l
    obtain ⟨h1, e1⟩ := hη (c.xA l) (c.C.coord l) (c.hx l).symm
    obtain ⟨h2, e2⟩ := hy l
    exact hinj (e2.trans e1.symm)
  obtain ⟨a0, w0, ha0, -, hξeq⟩ := id P.dist
  obtain ⟨ϖ₀, hϖ₀0, hϖ₀1, hda, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.exists_common_divisor_valuation_lt_one V a0 a0 ha0 ha0
  have hξJ := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.mem_span_p_teichmuller_of_eq_add_mul hξeq hda
  have hI0 : Ideal.span ({WittVector.teichmuller p (0 : O), P.ξ} : Set (WittVector p O)) ≤
      Ideal.span ({(p : WittVector p O), WittVector.teichmuller p ϖ₀} : Set (WittVector p O)) := by
    rw [Ideal.span_le]
    rintro x (rfl | rfl)
    · rw [WittVector.teichmuller_zero]; exact Submodule.zero_mem _
    · exact hξJ
  have T0 := FormallyEtaleTargets.formalEtaleTarget_wittVector V P.dist ϖ₀ 0 hϖ₀0 hϖ₀1 hI0
  rw [FormallyEtaleTargets.span_teichmuller_zero_pair_eq] at T0
  have hb0 := PBasisExpansionLifting.formallyEtaleAdicLifting.{u, u} p hp.out c.S c.n (fun i => c.C.τ (MvPolynomial.X i)) c.C.fpair _ _ T0.1 T0.2.1
    T0.2.2.1 _ T0.2.2.2.1 T0.2.2.2.2
  obtain ⟨j, hj⟩ := hb0.2 ⟨(η, y), hηt⟩
  have hj1 : (Ideal.Quotient.mk (Ideal.span {P.ξ})).comp j = η := congrArg (fun q => q.1.1) hj
  have hjt : ∀ i, j (c.C.coord i) = y i := fun i => congrArg (fun q => q.1.2 i) hj
  have hjη : ∀ s, Ideal.Quotient.mk (Ideal.span {P.ξ}) (j s) = η s := fun s => RingHom.congr_fun hj1 s
  refine ⟨j, hjt, ?_, fun a s hs => ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, hjη, hFF]
  · obtain ⟨h, e⟩ := hη a s hs
    exact ⟨h, by rw [hjη]; exact e⟩

theorem exists_isChartLift_coord_eq_span_eq (c : ZariskiChart p π U) (ι : K →ₐ[Λ] K') (P : UntiltPoint V Λ K' t)
    (hA : ∀ a ∈ c.A, ι a ∈ P.R ∧ P.seminorm (ι a) ≤ 1)
    (hpos : 0 < P.seminorm (ι ((∏ i, c.xA i ^ c.C.α i : c.A) : K)))
    (hlt : P.seminorm (ι ((∏ i, c.xA i ^ c.C.α i : c.A) : K)) < 1) (y : Fin c.n → WittVector p O)
    (hy : ∀ l, ∃ h : ι ((c.xA l : c.A) : K) ∈ P.R,
      algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ (y l)) = P.η ⟨_, h⟩) (τ₀ : Fin c.n → O)
    (hτ : ∀ i ∈ c.C.xs, ∃ w : WittVector p O, IsUnit w ∧ y i = WittVector.teichmuller p (τ₀ i) * w) :
    ∃ j : c.S →+* WittVector p O, IsChartLift c ι P j τ₀ ∧ (∀ l, j (c.C.coord l) = y l) ∧
      Ideal.span {j (c.C.definingEquation p)} = Ideal.span {P.ξ} := by
  obtain ⟨j, hjt, hmem, hread⟩ := exists_lift_coord_eq_definingEquation_mem_span c ι P hA hlt y hy
  have hN' := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltNormIsValuation V P.ξ P.dist
  obtain ⟨hC1, -, -, -, -, hUntiltDist, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartDistanceProperties.untiltFieldIsValued V P.ξ P.dist
  have hW : ∀ i, ∃ W : WittVector p O, IsUnit W ∧
      j (c.C.coord i) ^ c.C.α i = WittVector.teichmuller p (τ₀ i ^ c.C.α i) * W := by
    intro i
    by_cases hi : i ∈ c.C.xs
    · obtain ⟨w, hw, he⟩ := hτ i hi
      exact ⟨w ^ c.C.α i, hw.pow _, by rw [hjt, he, mul_pow, map_pow]⟩
    · exact ⟨1, isUnit_one, by rw [c.C.α_zero i hi, pow_zero, pow_zero, map_one, mul_one]⟩
  choose W hWu he using hW
  have hprod : j (∏ i, c.C.coord i ^ c.C.α i) = WittVector.teichmuller p (∏ i, τ₀ i ^ c.C.α i) * ∏ i, W i := by
    rw [map_prod, map_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => by rw [map_pow, he]
  have hWp : IsUnit (∏ i, W i) := IsUnit.prod_univ_iff.2 hWu
  have hu : untiltNorm V P.ξ (j (∏ i, c.C.coord i ^ c.C.α i)) = V.v (∏ i, τ₀ i ^ c.C.α i) := by
    rw [hprod, hN'.2.1, hN'.1, hN'.2.2.2.2.2.2.2.2.2.1 _ hWp, mul_one]
  have hιx : c.fch.ι (∏ i, c.xA i ^ c.C.α i) = Ideal.Quotient.mk _ (∏ i, c.C.coord i ^ c.C.α i) := by
    simp only [map_prod, map_pow, c.hx]
  obtain ⟨h0, e0⟩ := hread _ _ hιx.symm
  have hv : P.seminorm (ι ((∏ i, c.xA i ^ c.C.α i : c.A) : K)) = (V.v (∏ i, τ₀ i ^ c.C.α i) : ℝ) := by
    rw [Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.UntiltPoint.seminorm, dif_pos h0, ← e0, hUntiltDist, hC1, hu]
  rw [hv] at hpos hlt
  have hLift : IsLift V c.C j τ₀ := by
    refine ⟨fun i hi => ?_, fun h => ?_, by exact_mod_cast hlt⟩
    · rw [hjt]; exact hτ i hi
    · rw [h, map_zero] at hpos; exact lt_irrefl _ hpos
  refine ⟨j, ⟨hA, hLift, hread⟩, hjt, ?_⟩
  have hdist := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.liftEquationIsDistinguished V c.n c.S c.C j τ₀ hLift
  obtain ⟨e, he'⟩ := Ideal.mem_span_singleton'.1 hmem
  have hunit := isUnitOfDistinguishedDvd V P.ξ (j (c.C.definingEquation p)) e P.dist hdist (by rw [← he', mul_comm])
  rw [← he', mul_comm, Ideal.span_singleton_mul_right_unit hunit]

theorem exists_isChartLift_coord_eq_teichmuller (hAC : MonicPolynomialsHaveRoots V) (c : ZariskiChart p π U) (ι : K →ₐ[Λ] K') (P : UntiltPoint V Λ K' t)
    (hA : ∀ a ∈ c.A, ι a ∈ P.R ∧ P.seminorm (ι a) ≤ 1)
    (hpos : 0 < P.seminorm (ι ((∏ i, c.xA i ^ c.C.α i : c.A) : K)))
    (hlt : P.seminorm (ι ((∏ i, c.xA i ^ c.C.α i : c.A) : K)) < 1) :
    ∃ (j : c.S →+* WittVector p O) (τ₀ : Fin c.n → O), IsChartLift c ι P j τ₀ ∧
      (∀ l, j (c.C.coord l) = WittVector.teichmuller p (τ₀ l)) ∧ Ideal.span {j (c.C.definingEquation p)} = Ideal.span {P.ξ} := by
  have hon := sharpSurjectiveOfAlgClosed_of_wittIsAdicComplete V (ChartDistanceProperties.untiltNormIsValuation V) (wittIsAdicComplete V) (ChartDistanceProperties.untiltNormalForm V) hAC
  obtain ⟨η, -, hη⟩ := exists_ringHom_untiltRing_extends_eval c ι P hA hlt
  have hτ : ∀ l, ∃ c0 : O, ∃ h : ι ((c.xA l : c.A) : K) ∈ P.R, algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ)
      (Ideal.Quotient.mk _ (WittVector.teichmuller p c0)) = P.η ⟨_, h⟩ := by
    intro l
    obtain ⟨x, hx'⟩ := Ideal.Quotient.mk_surjective (η (c.C.coord l))
    obtain ⟨c0, hc0⟩ := hon P.ξ P.dist x
    obtain ⟨h, e⟩ := hη (c.xA l) (c.C.coord l) (c.hx l).symm
    refine ⟨c0, h, ?_⟩
    rw [← e, ← hx']
    exact congrArg _ (Ideal.Quotient.eq.2 hc0).symm
  choose τ₀ hτ₀ using hτ
  obtain ⟨j, hL, hjt, hsp⟩ := exists_isChartLift_coord_eq_span_eq c ι P hA hpos hlt (fun l => WittVector.teichmuller p (τ₀ l)) hτ₀ τ₀
    (fun i _ => ⟨1, isUnit_one, (mul_one _).symm⟩)
  exact ⟨j, τ₀, hL, hjt, hsp⟩

end ChartLiftAtCenter
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogPrincipalizationOfFrames.OrderReductionOnBalls
