import Desingularization.SemistableReduction.StableCharts.CenteredPoints
import Desingularization.SemistableReduction.StableCharts.HenselianIdentityPrinciple

open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] (𝒜 : Atlas k K v) {e : ℕ}

noncomputable def algebraMapChart (j : 𝒜.ι) : k →+* 𝒜.R j := (algebraMap k K).codRestrict (𝒜.R j) (𝒜.k_mem j)

noncomputable def aevalGenerators (s : Finset K) : MvPolynomial s k →ₐ[k] K := aeval fun g : s => (g : K)

noncomputable def scaledPoint (j : 𝒜.ι) (ν : 𝒜.R j) (P : K →ₐ[k] F) (s : Fin e → F) :
    MvPolynomial (Fin e) (𝒜.R j) →+* F :=
  Desingularization.HenselianFunctions.evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l

structure ExtensionData (ℓ : HenselianPointAction k v F e) (i j : 𝒜.ι) where
  ν : 𝒜.R j
  hν : (ν : K) ≠ 0
  s : Finset K
  hs : ∀ g ∈ s, g ∈ 𝒜.R i
  gen : ∀ f ∈ 𝒜.R i, ∃ p q : MvPolynomial s k, v (aevalGenerators s q) = 1 ∧ f * aevalGenerators s q = aevalGenerators s p
  z : K → (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F
  r : K → 𝒜.R j
  hz : ∀ g ∈ s, Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (z g) (C (r g))
  hact : ∀ (P : K →ₐ[k] F) (σ : Fin e → F), IsPointOverValuation v P → (∀ l, ‖σ l‖ ≤ 1) → ∀ g ∈ s,
    z g (scaledPoint 𝒜 j ν P σ) = ℓ.act P σ g
  hX : ∀ x ∈ 𝒜.X i, x ∈ s ∧ ∀ π ∈ 𝒜.centredPoints F j, ∀ σ : Fin e → F, (∀ l, ‖σ l‖ ≤ 1) → ‖z x (Desingularization.HenselianFunctions.evalPoint π σ)‖₊ = v x

noncomputable def evalValues {j : 𝒜.ι} (s : Finset K) (z : K → (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F)
    (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) : MvPolynomial s k →+* F :=
  eval₂Hom (π.comp (C.comp (algebraMapChart 𝒜 j))) fun g => z g π

noncomputable def evalResidues {j : 𝒜.ι} (s : Finset K) (r : K → 𝒜.R j) : MvPolynomial s k →+* 𝒜.R j :=
  eval₂Hom (algebraMapChart 𝒜 j) fun g => r g

variable {𝒜}

theorem coe_algebraMapChart (j : 𝒜.ι) (c : k) : ((algebraMapChart 𝒜 j c : 𝒜.R j) : K) = algebraMap k K c := rfl

theorem scaledPoint_C (j : 𝒜.ι) (ν : 𝒜.R j) (P : K →ₐ[k] F) (s : Fin e → F) (r : 𝒜.R j) :
    scaledPoint 𝒜 j ν P s (C r) = P (r : K) := by
  simp [scaledPoint, Desingularization.HenselianFunctions.evalPoint, restrictPoint]

theorem evalValues_scaledPoint {ℓ : HenselianPointAction k v F e} {i j : 𝒜.ι} (D : ExtensionData 𝒜 ℓ i j) (P : K →ₐ[k] F) (σ : Fin e → F)
    (hP : IsPointOverValuation v P) (hσ : ∀ l, ‖σ l‖ ≤ 1) :
    evalValues 𝒜 D.s D.z (scaledPoint 𝒜 j D.ν P σ) = (ℓ.act P σ).toRingHom.comp (aevalGenerators (k := k) D.s).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [evalValues, eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aevalGenerators, aeval_C]
    rw [scaledPoint_C, coe_algebraMapChart, AlgHom.commutes, AlgHom.commutes]
  · intro g
    simp only [evalValues, eval₂Hom_X', RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aevalGenerators, aeval_X]
    exact D.hact P σ hP hσ g g.2

section
variable [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem norm_sub_lt_one {a b : F} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha (by rwa [norm_neg]))

theorem henselianFunctionRingOps_chartRing (j : 𝒜.ι) : Desingularization.HenselianFunctions.HenselianFunctionRingOps (MvPolynomial (Fin e) (𝒜.R j)) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) :=
  Desingularization.HenselianFunctions.henselian_function_axioms.2.1 _ F _

theorem isHenselianFunctionWithResidue_evalValues {ℓ : HenselianPointAction k v F e} {i j : 𝒜.ι} (D : ExtensionData 𝒜 ℓ i j) (p : MvPolynomial D.s k) :
    Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (fun π => evalValues 𝒜 D.s D.z π p) (C (evalResidues 𝒜 D.s D.r p)) := by
  have hR := henselianFunctionRingOps_chartRing (𝒜 := 𝒜) (e := e) (F := F) j
  induction p using MvPolynomial.induction_on with
  | C c =>
    have e1 : ∀ π : MvPolynomial (Fin e) (𝒜.R j) →+* F, evalValues 𝒜 D.s D.z π (C c) = π (C (algebraMapChart 𝒜 j c)) :=
      fun π => by simp [evalValues]
    have e2 : evalResidues 𝒜 D.s D.r (C c) = algebraMapChart 𝒜 j c := by simp [evalResidues]
    simp only [e1, e2]
    exact hR.1 _
  | add p q hp hq =>
    simp only [map_add]
    exact (hR.2.1 _ _ _ _ hp hq).1
  | mul_X p g hp =>
    have e1 : ∀ π : MvPolynomial (Fin e) (𝒜.R j) →+* F, evalValues 𝒜 D.s D.z π (X g) = D.z g π :=
      fun π => by simp [evalValues]
    have e2 : evalResidues 𝒜 D.s D.r (X g) = D.r g := by simp [evalResidues]
    simp only [map_mul, e1, e2]
    exact (hR.2.1 _ _ _ _ hp (D.hz g g.2)).2.1

theorem exists_isPointOverValuation_isGaussPoint (hL : HasGaussPointsOverValuation k v F) :
    ∃ P : K →ₐ[k] F, IsPointOverValuation v P ∧ ∃ s : Fin e → F, Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P v.integer) s := by
  obtain ⟨⟨P, hP⟩, h2⟩ := hL
  obtain ⟨s, hs⟩ := h2 P hP e
  exact ⟨P, hP, s, hs⟩

theorem isAdmissible_scaledPoint (j : 𝒜.ι) (ν : 𝒜.R j) {P : K →ₐ[k] F} (hP : IsPointOverValuation v P) {σ : Fin e → F}
    (hσ : ∀ l, ‖σ l‖ ≤ 1) : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (scaledPoint 𝒜 j ν P σ) := by
  refine isAdmissible_evalPoint_of_mem_centredPoints 𝒜 (restrictPoint_mem_centredPoints 𝒜 hP j) _ fun l => ?_
  rw [norm_mul]
  exact mul_le_one₀ (norm_restrictPoint_le_one hP (𝒜.R j) (𝒜.R_le j) ν) (norm_nonneg _) (hσ l)

theorem evalValues_eq_zero_of_aevalGenerators_eq_zero (hL : HasGaussPointsOverValuation k v F) {ℓ : HenselianPointAction k v F e} {i j : 𝒜.ι} (D : ExtensionData 𝒜 ℓ i j)
    (p : MvPolynomial D.s k) (hp : aevalGenerators D.s p = 0) (π : MvPolynomial (Fin e) (𝒜.R j) →+* F)
    (hπ : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) π) : evalValues 𝒜 D.s D.z π p = 0 := by
  obtain ⟨P, hP, s₀, hs₀⟩ := exists_isPointOverValuation_isGaussPoint (e := e) hL
  obtain ⟨hadm, hinj⟩ := isAdmissible_and_injective_evalPoint_of_isGaussPoint 𝒜 hP hs₀ j D.ν D.hν
  have := 𝒜.normal j
  have hI := henselianFunctionIdentityPrinciple_of_closureProperties Desingularization.HenselianFunctions.henselian_function_axioms (MvPolynomial (Fin e) (𝒜.R j)) F (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e)
  refine hI inferInstance (isIntegrallyClosed_mvPolynomial_fin _ e) (maximalIdealMvPolynomial_isPrime v _ (𝒜.R_le j) e)
    (fun π => evalValues 𝒜 D.s D.z π p) ⟨_, isHenselianFunctionWithResidue_evalValues D p⟩ _ hadm hinj ?_ π hπ
  have h1 := congrArg (fun g => g p) (evalValues_scaledPoint D P s₀ hP hs₀.1)
  simp only [RingHom.comp_apply] at h1
  change evalValues 𝒜 D.s D.z (scaledPoint 𝒜 j D.ν P s₀) p = 0
  rw [h1]
  simp [hp]

theorem norm_apply_scaledPoint_sub_lt_one (j : 𝒜.ι) (ν : 𝒜.R j) {f : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {r : 𝒜.R j}
    (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f (C r)) {P : K →ₐ[k] F} (hP : IsPointOverValuation v P) {σ : Fin e → F}
    (hσ : ∀ l, ‖σ l‖ ≤ 1) : ‖f (scaledPoint 𝒜 j ν P σ) - P (r : K)‖ < 1 := by
  have h := ((henselianFunctionRingOps_chartRing (𝒜 := 𝒜) (e := e) (F := F) j).2.2.2.2.1 f _ hf _ (isAdmissible_scaledPoint j ν hP hσ)).1
  rwa [scaledPoint_C] at h

theorem norm_apply_eq_valuation {P : K →ₐ[k] F} (hP : IsPointOverValuation v P) (x : K) : ‖P x‖ = v x := by
  have := congrArg (fun r : ℝ≥0 => (r : ℝ)) (hP x)
  simpa using this

theorem valuation_residue_lt_one_of_norm_lt_one (j : 𝒜.ι) (ν : 𝒜.R j) {f : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {r : 𝒜.R j}
    (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f (C r)) {P : K →ₐ[k] F} (hP : IsPointOverValuation v P) {σ : Fin e → F}
    (hσ : ∀ l, ‖σ l‖ ≤ 1) (h : ‖f (scaledPoint 𝒜 j ν P σ)‖ < 1) : v (r : K) < 1 := by
  have h1 := norm_apply_scaledPoint_sub_lt_one j ν hf hP hσ
  have h2 : ‖P (r : K)‖ < 1 := by
    have : P (r : K) = f (scaledPoint 𝒜 j ν P σ) - (f (scaledPoint 𝒜 j ν P σ) - P (r : K)) := by ring
    rw [this]
    exact norm_sub_lt_one h h1
  rw [norm_apply_eq_valuation hP] at h2
  exact_mod_cast h2

theorem valuation_residue_eq_one_of_norm_eq_one (j : 𝒜.ι) (ν : 𝒜.R j) {f : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {r : 𝒜.R j}
    (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f (C r)) {P : K →ₐ[k] F} (hP : IsPointOverValuation v P) {σ : Fin e → F}
    (hσ : ∀ l, ‖σ l‖ ≤ 1) (h : ‖f (scaledPoint 𝒜 j ν P σ)‖ = 1) : v (r : K) = 1 := by
  have h1 := norm_apply_scaledPoint_sub_lt_one j ν hf hP hσ
  rw [← norm_neg, neg_sub, ← h] at h1
  have h2 := (norm_eq_of_norm_sub_lt h1).trans h
  rw [norm_apply_eq_valuation hP] at h2
  exact_mod_cast h2

theorem valuation_residue_sub_lt_one (j : 𝒜.ι) (ν : 𝒜.R j) {f : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {r r' : 𝒜.R j}
    (hf : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f (C r)) (hf' : Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) f (C r'))
    {P : K →ₐ[k] F} (hP : IsPointOverValuation v P) {σ : Fin e → F} (hσ : ∀ l, ‖σ l‖ ≤ 1) : v ((r - r' : 𝒜.R j) : K) < 1 := by
  have h1 := norm_apply_scaledPoint_sub_lt_one j ν hf hP hσ
  have h2 := norm_apply_scaledPoint_sub_lt_one j ν hf' hP hσ
  have h3 : ‖P ((r - r' : 𝒜.R j) : K)‖ < 1 := by
    have : P ((r - r' : 𝒜.R j) : K) = (f (scaledPoint 𝒜 j ν P σ) - P (r' : K)) - (f (scaledPoint 𝒜 j ν P σ) - P (r : K)) := by
      rw [show ((r - r' : 𝒜.R j) : K) = (r : K) - r' from rfl, map_sub]; ring
    rw [this]
    exact norm_sub_lt_one h2 h1
  rw [norm_apply_eq_valuation hP] at h3
  exact_mod_cast h3

end
end Desingularization.SemistableReduction.FormalFlows.HenselianExtensionMap
