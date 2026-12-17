import Desingularization.LogResolution.StableChartRefinement.ChartAtlasPoints
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PointExtension

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] (𝒜 : ChartAtlas k K v) {e : ℕ}

noncomputable def scalarsToChart (j : 𝒜.ι) : k →+* 𝒜.R j := (algebraMap k K).codRestrict (𝒜.R j) (𝒜.k_mem j)

noncomputable def groundToChart (j : 𝒜.ι) : 𝒜.gr →+* 𝒜.R j := Subring.inclusion (groundField_le_chartRing 𝒜 j)

noncomputable def evalInField (s : Finset K) : MvPolynomial s 𝒜.gr →+* K := eval₂Hom 𝒜.gr.subtype fun g : s => (g : K)

noncomputable def point (j : 𝒜.ι) (ν : 𝒜.R j) (P : K →ₐ[k] F) (s : Fin e → F) :
    MvPolynomial (Fin e) (𝒜.R j) →+* F :=
  Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l

structure ExtensionData (ℓ : ParametrizedPointMap k v F e) (i j : 𝒜.ι) where
  ν : 𝒜.R j
  hν : (ν : K) ≠ 0
  s : Finset K
  hs : ∀ g ∈ s, g ∈ 𝒜.R i
  gen : ∀ f ∈ 𝒜.R i, ∃ p q : MvPolynomial s 𝒜.gr, v (evalInField 𝒜 s q) = 1 ∧ f * evalInField 𝒜 s q = evalInField 𝒜 s p
  z : K → (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F
  r : K → 𝒜.R j
  hz : ∀ g ∈ s, IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (z g) (C (r g))
  hact : ∀ (P : K →ₐ[k] F) (σ : Fin e → F), IsIsometricPoint v P → (∀ l, ‖σ l‖ ≤ 1) → ∀ g ∈ s,
    z g (point 𝒜 j ν P σ) = ℓ.act P σ g
  hX : ∀ x ∈ 𝒜.X i, x ∈ s ∧ ∀ π ∈ 𝒜.centredPoints F j, ∀ σ : Fin e → F, (∀ l, ‖σ l‖ ≤ 1) → ‖z x (Desingularization.HenselianFunctions.evalPoint π σ)‖₊ = v x
  χ : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → (𝒜.gr →+* F)
  hχ : ∀ c : 𝒜.gr, IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (fun π => χ π c) (C (groundToChart 𝒜 j c))
  χl : ∀ π, Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π → ∃ θ : ℝ, θ < 1 ∧ ∀ c : 𝒜.gr, ‖χ π c - π (C (groundToChart 𝒜 j c))‖ ≤ θ
  χa : ∀ (P : K →ₐ[k] F) (σ : Fin e → F), IsIsometricPoint v P → (∀ l, ‖σ l‖ ≤ 1) → ∀ c : 𝒜.gr,
    χ (point 𝒜 j ν P σ) c = ℓ.act P σ c

noncomputable def evalAtPoint {ℓ : ParametrizedPointMap k v F e} {i j : 𝒜.ι} (D : ExtensionData 𝒜 ℓ i j)
    (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) : MvPolynomial D.s 𝒜.gr →+* F :=
  eval₂Hom (D.χ π) fun g => D.z g π

noncomputable def residueEval {j : 𝒜.ι} (s : Finset K) (r : K → 𝒜.R j) : MvPolynomial s 𝒜.gr →+* 𝒜.R j :=
  eval₂Hom (groundToChart 𝒜 j) fun g => r g

variable {𝒜}

theorem coe_algebraMap_chartRing (j : 𝒜.ι) (c : k) : ((scalarsToChart 𝒜 j c : 𝒜.R j) : K) = algebraMap k K c := rfl

theorem point_C (j : 𝒜.ι) (ν : 𝒜.R j) (P : K →ₐ[k] F) (s : Fin e → F) (r : 𝒜.R j) :
    point 𝒜 j ν P s (C r) = P (r : K) := by
  simp [point, Desingularization.HenselianFunctions.evalPoint, restrictPoint]

theorem evalAtPoint_point {ℓ : ParametrizedPointMap k v F e} {i j : 𝒜.ι} (D : ExtensionData 𝒜 ℓ i j) (P : K →ₐ[k] F) (σ : Fin e → F)
    (hP : IsIsometricPoint v P) (hσ : ∀ l, ‖σ l‖ ≤ 1) :
    evalAtPoint 𝒜 D (point 𝒜 j D.ν P σ) = (ℓ.act P σ).toRingHom.comp (evalInField 𝒜 D.s) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [evalAtPoint, eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalInField]
    exact D.χa P σ hP hσ c
  · intro g
    simp only [evalAtPoint, eval₂Hom_X', RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, evalInField]
    exact D.hact P σ hP hσ g g.2

section
variable [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem norm_sub_lt_one {a b : F} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha (by rwa [norm_neg]))

theorem henselianFunctionRing_chartRing (j : 𝒜.ι) : ApproxRingClosedForAllSubrings (MvPolynomial (Fin e) (𝒜.R j)) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) :=
  IsPresentedFunction.existsUnique_henselSolution_and_approx.2.1 _ F _

theorem isPresentedFunctionWithResidue_evalAtPoint {ℓ : ParametrizedPointMap k v F e} {i j : 𝒜.ι} (D : ExtensionData 𝒜 ℓ i j) (p : MvPolynomial D.s 𝒜.gr) :
    IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (fun π => evalAtPoint 𝒜 D π p) (C (residueEval 𝒜 D.s D.r p)) := by
  have hR := henselianFunctionRing_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
  induction p using MvPolynomial.induction_on with
  | C c =>
    have e1 : ∀ π : MvPolynomial (Fin e) (𝒜.R j) →+* F, evalAtPoint 𝒜 D π (C c) = D.χ π c :=
      fun π => by simp [evalAtPoint]
    have e2 : residueEval 𝒜 D.s D.r (C c) = groundToChart 𝒜 j c := by simp [residueEval]
    simp only [e1, e2]
    exact D.hχ c
  | add p q hp hq =>
    simp only [map_add]
    exact (hR.2.1 _ _ _ _ hp hq).1
  | mul_X p g hp =>
    have e1 : ∀ π : MvPolynomial (Fin e) (𝒜.R j) →+* F, evalAtPoint 𝒜 D π (X g) = D.z g π :=
      fun π => by simp [evalAtPoint]
    have e2 : residueEval 𝒜 D.s D.r (X g) = D.r g := by simp [residueEval]
    simp only [map_mul, e1, e2]
    exact (hR.2.1 _ _ _ _ hp (D.hz g g.2)).2.1

theorem exists_isIsometricPoint_with_gaussPoint (hL : HasIsometricGaussPoints k v F) :
    ∃ P : K →ₐ[k] F, IsIsometricPoint v P ∧ ∃ s : Fin e → F, Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P v.integer) s := by
  obtain ⟨⟨P, hP⟩, h2⟩ := hL
  obtain ⟨s, hs⟩ := h2 P hP e
  exact ⟨P, hP, s, hs⟩

theorem isAdmissible_point (j : 𝒜.ι) (ν : 𝒜.R j) {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {σ : Fin e → F}
    (hσ : ∀ l, ‖σ l‖ ≤ 1) : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (point 𝒜 j ν P σ) := by
  refine isAdmissible_evalPoint_of_mem_centredPoints 𝒜 (restrictPoint_mem_centredPoints 𝒜 hP j) _ fun l => ?_
  rw [norm_mul]
  exact mul_le_one₀ (norm_restrictPoint_le_one hP (𝒜.R j) (𝒜.R_le j) ν) (norm_nonneg _) (hσ l)

theorem evalAtPoint_eq_zero_of_eval_eq_zero (hL : HasIsometricGaussPoints k v F) {ℓ : ParametrizedPointMap k v F e} {i j : 𝒜.ι} (D : ExtensionData 𝒜 ℓ i j)
    (p : MvPolynomial D.s 𝒜.gr) (hp : evalInField 𝒜 D.s p = 0) (π : MvPolynomial (Fin e) (𝒜.R j) →+* F)
    (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π) : evalAtPoint 𝒜 D π p = 0 := by
  obtain ⟨P, hP, s₀, hs₀⟩ := exists_isIsometricPoint_with_gaussPoint (e := e) hL
  have h := eq_of_isPresentedFunction_of_eq_at_gaussPoint 𝒜 hP hs₀ j D.ν D.hν (f := fun π => evalAtPoint 𝒜 D π p) (f' := fun π => π 0) ⟨_, isPresentedFunctionWithResidue_evalAtPoint D p⟩
    ⟨_, IsPresentedFunction.const 0⟩ ?_ π hπ
  · simpa using h
  rw [map_zero]
  have h1 := congrArg (fun g => g p) (evalAtPoint_point D P s₀ hP hs₀.1)
  simp only [RingHom.comp_apply] at h1
  change evalAtPoint 𝒜 D (point 𝒜 j D.ν P s₀) p = 0
  rw [h1]
  simp [hp]

theorem norm_sub_lt_one_of_isPresentedFunctionWithResidue (j : 𝒜.ι) (ν : 𝒜.R j) {f : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {r : 𝒜.R j}
    (hf : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f (C r)) {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {σ : Fin e → F}
    (hσ : ∀ l, ‖σ l‖ ≤ 1) : ‖f (point 𝒜 j ν P σ) - P (r : K)‖ < 1 := by
  have h := ((henselianFunctionRing_chartRing (𝒜 := 𝒜) (e := e) (F := F) j).2.2.2.2.1 f _ hf _ (isAdmissible_point j ν hP hσ)).1
  rwa [point_C] at h

theorem norm_apply_eq_valuation {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) (x : K) : ‖P x‖ = v x := by
  have := congrArg (fun r : ℝ≥0 => (r : ℝ)) (hP x)
  simpa using this

theorem valuation_lt_one_of_norm_lt_one (j : 𝒜.ι) (ν : 𝒜.R j) {f : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {r : 𝒜.R j}
    (hf : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f (C r)) {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {σ : Fin e → F}
    (hσ : ∀ l, ‖σ l‖ ≤ 1) (h : ‖f (point 𝒜 j ν P σ)‖ < 1) : v (r : K) < 1 := by
  have h1 := norm_sub_lt_one_of_isPresentedFunctionWithResidue j ν hf hP hσ
  have h2 : ‖P (r : K)‖ < 1 := by
    have : P (r : K) = f (point 𝒜 j ν P σ) - (f (point 𝒜 j ν P σ) - P (r : K)) := by ring
    rw [this]
    exact norm_sub_lt_one h h1
  rw [norm_apply_eq_valuation hP] at h2
  exact_mod_cast h2

theorem valuation_eq_one_of_norm_eq_one (j : 𝒜.ι) (ν : 𝒜.R j) {f : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {r : 𝒜.R j}
    (hf : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f (C r)) {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {σ : Fin e → F}
    (hσ : ∀ l, ‖σ l‖ ≤ 1) (h : ‖f (point 𝒜 j ν P σ)‖ = 1) : v (r : K) = 1 := by
  have h1 := norm_sub_lt_one_of_isPresentedFunctionWithResidue j ν hf hP hσ
  rw [← norm_neg, neg_sub, ← h] at h1
  have h2 := (norm_eq_of_norm_sub_lt h1).trans h
  rw [norm_apply_eq_valuation hP] at h2
  exact_mod_cast h2

theorem valuation_sub_lt_one_of_isPresentedFunctionWithResidue (j : 𝒜.ι) (ν : 𝒜.R j) {f : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {r r' : 𝒜.R j}
    (hf : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f (C r)) (hf' : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R j) e) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f (C r'))
    {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {σ : Fin e → F} (hσ : ∀ l, ‖σ l‖ ≤ 1) : v ((r - r' : 𝒜.R j) : K) < 1 := by
  have h1 := norm_sub_lt_one_of_isPresentedFunctionWithResidue j ν hf hP hσ
  have h2 := norm_sub_lt_one_of_isPresentedFunctionWithResidue j ν hf' hP hσ
  have h3 : ‖P ((r - r' : 𝒜.R j) : K)‖ < 1 := by
    have : P ((r - r' : 𝒜.R j) : K) = (f (point 𝒜 j ν P σ) - P (r' : K)) - (f (point 𝒜 j ν P σ) - P (r : K)) := by
      rw [show ((r - r' : 𝒜.R j) : K) = (r : K) - r' from rfl, map_sub]; ring
    rw [this]
    exact norm_sub_lt_one h2 h1
  rw [norm_apply_eq_valuation hP] at h3
  exact_mod_cast h3

end
end Desingularization.LogResolution.PushedBall.PointExtension
