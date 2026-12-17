import Desingularization.LogResolution.StableChartRefinement.TransferMap
open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.PushedBall.PointExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] {𝒜 : ChartAtlas k K v} {e : ℕ}
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
  {ℓ : ParametrizedPointMap k v F e} {i j : 𝒜.ι} (D : ExtensionData 𝒜 ℓ i j) (hL : HasIsometricGaussPoints k v F)

theorem mk_C_eq_mk_C_residueOf (f : 𝒜.R i) (r : 𝒜.R j)
    (h : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (fun π => transferMap D hL π f) (C r)) :
    Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (C r) = Ideal.Quotient.mk _ (C (residueOf D hL f)) := by
  obtain ⟨P, hP, s₀, hs₀⟩ := exists_isIsometricPoint_with_gaussPoint (e := e) hL
  have hu := valuation_sub_lt_one_of_isPresentedFunctionWithResidue j D.ν h (isPresentedFunctionWithResidue_transferMap D hL f) hP hs₀.1
  rw [Ideal.Quotient.eq, ← map_sub]
  exact Ideal.subset_span ⟨_, hu, rfl⟩

noncomputable def residueMap : 𝒜.R i →+* MvPolynomial (Fin e) (𝒜.R j) ⧸ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e where
  toFun f := Ideal.Quotient.mk _ (C (residueOf D hL f))
  map_one' := by
    have hR := henselianFunctionRing_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
    rw [← mk_C_eq_mk_C_residueOf D hL 1 1 (hR.2.2.2.1 _ _ _ (hR.1 (C 1)) fun π _ => by simp), map_one, map_one]
  map_mul' f g := by
    have hR := henselianFunctionRing_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
    have h := (hR.2.1 _ _ _ _ (isPresentedFunctionWithResidue_transferMap D hL f) (isPresentedFunctionWithResidue_transferMap D hL g)).2.1
    rw [← map_mul] at h
    have h' := hR.2.2.2.1 _ (fun π => transferMap D hL π (f * g)) _ h fun π _ => by simp
    rw [← map_mul, ← map_mul, mk_C_eq_mk_C_residueOf D hL (f * g) _ h']
  map_zero' := by
    have hR := henselianFunctionRing_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
    rw [← mk_C_eq_mk_C_residueOf D hL 0 0 (hR.2.2.2.1 _ _ _ (hR.1 (C 0)) fun π _ => by simp), map_zero, map_zero]
  map_add' f g := by
    have hR := henselianFunctionRing_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
    have h := (hR.2.1 _ _ _ _ (isPresentedFunctionWithResidue_transferMap D hL f) (isPresentedFunctionWithResidue_transferMap D hL g)).1
    rw [← map_add] at h
    have h' := hR.2.2.2.1 _ (fun π => transferMap D hL π (f + g)) _ h fun π _ => by simp
    rw [← map_add, ← map_add, mk_C_eq_mk_C_residueOf D hL (f + g) _ h']

theorem transferMap_point (P : K →ₐ[k] F) (σ : Fin e → F) (hP : IsIsometricPoint v P) (hσ : ∀ l, ‖σ l‖ ≤ 1) :
    transferMap D hL (point 𝒜 j D.ν P σ) = restrictPoint (ℓ.act P σ) (𝒜.R i) := by
  ext f
  rw [transferMap_eq_of_admissible D hL _ (isAdmissible_point j D.ν hP hσ), transferValue]
  obtain ⟨hq, hpq⟩ := fractionRepr_spec D f
  have hq0 : evalInField 𝒜 D.s (numDen D f).2 ≠ 0 := by intro h; rw [h] at hq; simp at hq
  have h1 := evalAtPoint_point D P σ hP hσ
  simp only [h1, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← hpq, map_mul, mul_assoc, mul_inv_cancel₀ ((map_ne_zero _).2 hq0), mul_one]
  rfl

theorem valuation_residueOf_lt_one (f : 𝒜.R i) (hf : v (f : K) < 1) : v ((residueOf D hL f : 𝒜.R j) : K) < 1 := by
  obtain ⟨P, hP, s₀, hs₀⟩ := exists_isIsometricPoint_with_gaussPoint (e := e) hL
  refine valuation_lt_one_of_norm_lt_one j D.ν (isPresentedFunctionWithResidue_transferMap D hL f) hP hs₀.1 ?_
  rw [transferMap_point D hL P s₀ hP hs₀.1]
  have hn : ‖restrictPoint (ℓ.act P s₀) (𝒜.R i) f‖ = v (f : K) := norm_apply_eq_valuation (isIsometricPoint_act ℓ hP hs₀.1) f
  rw [hn]
  exact_mod_cast hf

theorem isLetterExtension_transferMap : IsLetterExtension 𝒜 ℓ i j D.ν (transferMap D hL) := by
  have hR := henselianFunctionRing_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
  have hgr : ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π → ∀ c (hc : c ∈ 𝒜.gr),
      transferMap D hL π ⟨c, 𝒜.gr_mem i c hc⟩ = D.χ π ⟨c, hc⟩ := fun π hπ c hc => by
    rw [transferMap_eq_of_admissible D hL _ hπ, eq_evalAtPoint_mul_inv D hL _ hπ _ (C ⟨c, hc⟩) 1 (by rw [eval_one, map_one]) (by simp [evalInField])]
    simp only [evalAtPoint, eval₂Hom_C, map_one, inv_one, mul_one]
  refine ⟨⟨residueMap D hL, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro b a hab
    refine hR.2.2.1 _ _ _ (isPresentedFunctionWithResidue_transferMap D hL b) ?_
    have hq : Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (C (residueOf D hL b)) = Ideal.Quotient.mk _ a :=
      hab.symm
    exact Ideal.Quotient.eq.1 hq
  · intro b hb
    show Ideal.Quotient.mk _ (C (residueOf D hL b)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨_, valuation_residueOf_lt_one D hL b hb, rfl⟩
  · intro b; exact ⟨residueOf D hL b, rfl⟩
  · intro c hc
    exact (mk_C_eq_mk_C_residueOf D hL _ _ (hR.2.2.2.1 _ _ _ (D.hχ ⟨c, hc⟩) fun π hπ => hgr π hπ c hc)).symm
  · intro π hπ
    obtain ⟨θ, hθ, h⟩ := D.χl π hπ
    exact ⟨θ, hθ, fun c hc => by rw [hgr π hπ c hc]; exact h ⟨c, hc⟩⟩
  · intro π hπ σ hσ
    have hadm := isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ σ hσ
    refine ⟨fun c => ?_, fun f => ⟨?_, fun hf => ?_⟩, fun x hx => ?_⟩
    · obtain ⟨P, hP, s₀, hs₀⟩ := exists_isIsometricPoint_with_gaussPoint (e := e) hL
      have h := eq_of_isPresentedFunction_of_eq_at_gaussPoint 𝒜 hP hs₀ j D.ν D.hν (f := fun π => transferMap D hL π ⟨_, 𝒜.k_mem i c⟩)
        (f' := fun π => π (C (scalarsToChart 𝒜 j c))) ⟨_, isPresentedFunctionWithResidue_transferMap D hL _⟩ ⟨_, IsPresentedFunction.const _⟩ (by
          change transferMap D hL (point 𝒜 j D.ν P s₀) _ = point 𝒜 j D.ν P s₀ _
          rw [transferMap_point D hL P s₀ hP hs₀.1, point_C, coe_algebraMap_chartRing, AlgHom.commutes]
          exact (ℓ.act P s₀).commutes c) _ hadm
      rw [h, Desingularization.HenselianFunctions.evalPoint, eval₂Hom_C]
      exact hπ.1 c
    · exact (hR.2.2.2.2.1 _ _ (isPresentedFunctionWithResidue_transferMap D hL f) _ hadm).2
    · have h1 := (hR.2.2.2.2.1 _ _ (isPresentedFunctionWithResidue_transferMap D hL f) _ hadm).1
      have h2 := hadm.2 _ (Ideal.subset_span ⟨_, valuation_residueOf_lt_one D hL f hf, rfl⟩)
      exact norm_lt_one_of_norm_sub_lt_one h1 h2
    · obtain ⟨hxs, hxn⟩ := D.hX x hx
      rw [transferMap_eq_of_admissible D hL _ hadm,
        eq_evalAtPoint_mul_inv D hL _ hadm _ (X ⟨x, hxs⟩) 1 (by rw [eval_one, map_one]) (by simp [evalInField])]
      simp only [evalAtPoint, eval₂Hom_X', map_one, inv_one, mul_one]
      exact hxn π hπ σ hσ
  · intro P s hP hs
    exact transferMap_point D hL P s hP hs

end Desingularization.LogResolution.PushedBall.PointExtension
