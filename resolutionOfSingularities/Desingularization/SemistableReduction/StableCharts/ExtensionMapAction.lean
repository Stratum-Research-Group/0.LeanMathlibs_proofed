import Desingularization.SemistableReduction.StableCharts.ExtensionMap

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] {𝒜 : Atlas k K v} {e : ℕ}
  [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]
  {ℓ : HenselianPointAction k v F e} {i j : 𝒜.ι} (D : ExtensionData 𝒜 ℓ i j) (hL : HasGaussPointsOverValuation k v F)

theorem mk_C_eq_mk_C_extensionResidue (f : 𝒜.R i) (r : 𝒜.R j)
    (h : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (fun π => extensionMap D hL π f) (C r)) :
    Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (C r) = Ideal.Quotient.mk _ (C (extensionResidue D hL f)) := by
  obtain ⟨P, hP, s₀, hs₀⟩ := exists_isPointOverValuation_isGaussPoint (e := e) hL
  have := valuation_residue_sub_lt_one j D.ν h (isHenselianFunctionWithResidue_extensionMap D hL f) hP hs₀.1
  rw [Ideal.Quotient.eq, ← map_sub]
  exact Ideal.subset_span ⟨_, this, rfl⟩

noncomputable def residueHom : 𝒜.R i →+* MvPolynomial (Fin e) (𝒜.R j) ⧸ Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e where
  toFun f := Ideal.Quotient.mk _ (C (extensionResidue D hL f))
  map_one' := by
    have hR := henselianFunctionRingOps_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
    rw [← mk_C_eq_mk_C_extensionResidue D hL 1 1 (hR.2.2.2.1 _ _ _ (hR.1 (C 1)) fun π _ => by simp), map_one, map_one]
  map_mul' f g := by
    have hR := henselianFunctionRingOps_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
    have h := (hR.2.1 _ _ _ _ (isHenselianFunctionWithResidue_extensionMap D hL f) (isHenselianFunctionWithResidue_extensionMap D hL g)).2.1
    rw [← map_mul] at h
    have h' := hR.2.2.2.1 _ (fun π => extensionMap D hL π (f * g)) _ h fun π _ => by simp
    rw [← map_mul, ← map_mul, mk_C_eq_mk_C_extensionResidue D hL (f * g) _ h']
  map_zero' := by
    have hR := henselianFunctionRingOps_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
    rw [← mk_C_eq_mk_C_extensionResidue D hL 0 0 (hR.2.2.2.1 _ _ _ (hR.1 (C 0)) fun π _ => by simp), map_zero, map_zero]
  map_add' f g := by
    have hR := henselianFunctionRingOps_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
    have h := (hR.2.1 _ _ _ _ (isHenselianFunctionWithResidue_extensionMap D hL f) (isHenselianFunctionWithResidue_extensionMap D hL g)).1
    rw [← map_add] at h
    have h' := hR.2.2.2.1 _ (fun π => extensionMap D hL π (f + g)) _ h fun π _ => by simp
    rw [← map_add, ← map_add, mk_C_eq_mk_C_extensionResidue D hL (f + g) _ h']

theorem extensionMap_scaledPoint (P : K →ₐ[k] F) (σ : Fin e → F) (hP : IsPointOverValuation v P) (hσ : ∀ l, ‖σ l‖ ≤ 1) :
    extensionMap D hL (scaledPoint 𝒜 j D.ν P σ) = restrictPoint (ℓ.act P σ) (𝒜.R i) := by
  ext f
  rw [extensionMap_eq_extensionValue D hL _ (isAdmissible_scaledPoint j D.ν hP hσ), extensionValue]
  obtain ⟨hq, hpq⟩ := numDen_spec D f
  have hq0 : aevalGenerators D.s (numDen D f).2 ≠ 0 := by intro h; rw [h] at hq; simp at hq
  have h1 := evalValues_scaledPoint D P σ hP hσ
  simp only [h1, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  rw [← hpq, map_mul, mul_assoc, mul_inv_cancel₀ ((map_ne_zero _).2 hq0), mul_one]
  rfl

theorem valuation_extensionResidue_lt_one (f : 𝒜.R i) (hf : v (f : K) < 1) : v ((extensionResidue D hL f : 𝒜.R j) : K) < 1 := by
  obtain ⟨P, hP, s₀, hs₀⟩ := exists_isPointOverValuation_isGaussPoint (e := e) hL
  refine valuation_residue_lt_one_of_norm_lt_one j D.ν (isHenselianFunctionWithResidue_extensionMap D hL f) hP hs₀.1 ?_
  rw [extensionMap_scaledPoint D hL P s₀ hP hs₀.1]
  have : ‖restrictPoint (ℓ.act P s₀) (𝒜.R i) f‖ = v (f : K) := norm_apply_eq_valuation (isPointOverValuation_act ℓ hP hs₀.1) f
  rw [this]
  exact_mod_cast hf

theorem isActionExtension_extensionMap : IsActionExtension 𝒜 ℓ i j D.ν (extensionMap D hL) := by
  have hR := henselianFunctionRingOps_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
  refine ⟨⟨residueHom D hL, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro b a hab
    refine hR.2.2.1 _ _ _ (isHenselianFunctionWithResidue_extensionMap D hL b) ?_
    have : Ideal.Quotient.mk (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (C (extensionResidue D hL b)) = Ideal.Quotient.mk _ a := hab.symm
    exact Ideal.Quotient.eq.1 this
  · intro b hb
    show Ideal.Quotient.mk _ (C (extensionResidue D hL b)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span ⟨_, valuation_extensionResidue_lt_one D hL b hb, rfl⟩
  · intro b; exact ⟨extensionResidue D hL b, rfl⟩
  · intro π hπ σ hσ
    have hadm := isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ σ hσ
    refine ⟨fun c => ?_, fun f => ⟨?_, fun hf => ?_⟩, fun x hx => ?_⟩
    · rw [extensionMap_eq_extensionValue D hL _ hadm, extensionValue_eq_evalValues_mul_inv D hL _ hadm _ (C c) 1 (by rw [aevalGenerators_one, map_one]) (by simp [aevalGenerators])]
      simp only [evalValues, eval₂Hom_C, map_one, inv_one, mul_one, RingHom.comp_apply, Desingularization.HenselianFunctions.evalPoint]
      exact hπ.1 c
    · exact (hR.2.2.2.2.1 _ _ (isHenselianFunctionWithResidue_extensionMap D hL f) _ hadm).2
    · have h1 := (hR.2.2.2.2.1 _ _ (isHenselianFunctionWithResidue_extensionMap D hL f) _ hadm).1
      have h2 := hadm.2 _ (Ideal.subset_span ⟨_, valuation_extensionResidue_lt_one D hL f hf, rfl⟩)
      exact norm_lt_one_of_norm_sub_lt_one h1 h2
    · obtain ⟨hxs, hxn⟩ := D.hX x hx
      rw [extensionMap_eq_extensionValue D hL _ hadm, extensionValue_eq_evalValues_mul_inv D hL _ hadm _ (X ⟨x, hxs⟩) 1 (by rw [aevalGenerators_one, map_one]) (by simp [aevalGenerators])]
      simp only [evalValues, eval₂Hom_X', map_one, inv_one, mul_one]
      exact hxn π hπ σ hσ
  · intro P s hP hs
    exact extensionMap_scaledPoint D hL P s hP hs

end Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap
