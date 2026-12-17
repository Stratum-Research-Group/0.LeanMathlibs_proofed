import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AtlasPoints
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.HenselianFunctionIdentity
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer

variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
  {F : Type u} [NormedField F] [Algebra k F] (𝒜 : ValuationAtlas k K v) {e : ℕ}

noncomputable abbrev groundValuationRing (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K] (v : Valuation K ℝ≥0) : Subring k :=
  (v.comap (algebraMap k K)).integer

noncomputable def constantsToChartRing (j : 𝒜.ι) : groundValuationRing k v →+* 𝒜.R j :=
  ((algebraMap k K).comp (groundValuationRing k v).subtype).codRestrict (𝒜.R j) fun c => 𝒜.k_mem j c.1 c.2

noncomputable def aevalGenerators (s : Finset K) : MvPolynomial s (groundValuationRing k v) →ₐ[groundValuationRing k v] K := aeval fun g : s => (g : K)

noncomputable def scaledPoint (j : 𝒜.ι) (ν : 𝒜.R j) (P : K →ₐ[k] F) (s : Fin e → F) :
    MvPolynomial (Fin e) (𝒜.R j) →+* F :=
  evalPoint (restrictPoint P (𝒜.R j)) fun l => P (ν : K) * s l

structure ExtensionData (ℓ : EntireLetter k v F e) (i j : 𝒜.ι) where
  ν : 𝒜.R j
  hν : (ν : K) ≠ 0
  s : Finset K
  hs : ∀ g ∈ s, g ∈ 𝒜.R i
  gen : ∀ f ∈ 𝒜.R i, ∃ p q : MvPolynomial s (groundValuationRing k v), v (aevalGenerators s q) = 1 ∧ f * aevalGenerators s q = aevalGenerators s p
  z : K → (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F
  r : K → 𝒜.R j
  hz : ∀ g ∈ s, IsHenselianFunctionWithResidue (extendedMaximalIdeal v (𝒜.R j) e) (z g) (C (r g))
  hact : ∀ (P : K →ₐ[k] F) (σ : Fin e → F), IsIsometricPoint v P → (∀ l, ‖σ l‖ ≤ 1) → ∀ g ∈ s,
    z g (scaledPoint 𝒜 j ν P σ) = ℓ.act P σ g
  hX : ∀ x ∈ 𝒜.X i, x ∈ s ∧ ∀ π ∈ 𝒜.centredPoints F j, ∀ σ : Fin e → F, (∀ l, ‖σ l‖ ≤ 1) → ‖z x (evalPoint π σ)‖₊ = v x

noncomputable def evalAtPoint {j : 𝒜.ι} (s : Finset K) (z : K → (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F)
    (π : MvPolynomial (Fin e) (𝒜.R j) →+* F) : MvPolynomial s (groundValuationRing k v) →+* F :=
  eval₂Hom (π.comp (C.comp (constantsToChartRing 𝒜 j))) fun g => z g π

noncomputable def residueEval {j : 𝒜.ι} (s : Finset K) (r : K → 𝒜.R j) : MvPolynomial s (groundValuationRing k v) →+* 𝒜.R j :=
  eval₂Hom (constantsToChartRing 𝒜 j) fun g => r g

variable {𝒜}

theorem coe_constantsToChartRing (j : 𝒜.ι) (c : groundValuationRing k v) : ((constantsToChartRing 𝒜 j c : 𝒜.R j) : K) = algebraMap k K c.1 := rfl

theorem scaledPoint_C (j : 𝒜.ι) (ν : 𝒜.R j) (P : K →ₐ[k] F) (s : Fin e → F) (r : 𝒜.R j) :
    scaledPoint 𝒜 j ν P s (C r) = P (r : K) := by
  simp [scaledPoint, evalPoint, restrictPoint]

theorem evalAtPoint_scaledPoint {ℓ : EntireLetter k v F e} {i j : 𝒜.ι} (D : ExtensionData 𝒜 ℓ i j) (P : K →ₐ[k] F) (σ : Fin e → F)
    (hP : IsIsometricPoint v P) (hσ : ∀ l, ‖σ l‖ ≤ 1) :
    evalAtPoint 𝒜 D.s D.z (scaledPoint 𝒜 j D.ν P σ) = (ℓ.act P σ).toRingHom.comp (aevalGenerators (k := k) (v := v) D.s).toRingHom := by
  apply MvPolynomial.ringHom_ext
  · intro c
    simp only [evalAtPoint, eval₂Hom_C, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aevalGenerators, aeval_C]
    rw [scaledPoint_C, coe_constantsToChartRing, AlgHom.commutes]
    exact ((ℓ.act P σ).commutes c.1).symm
  · intro g
    simp only [evalAtPoint, eval₂Hom_X', RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aevalGenerators, aeval_X]
    exact D.hact P σ hP hσ g g.2

section
variable [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem norm_sub_lt_one {a b : F} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ha (by rwa [norm_neg]))

theorem henselianFunctionRingOps_mvPolynomial (j : 𝒜.ι) : HenselianFunctionRingOps (MvPolynomial (Fin e) (𝒜.R j)) F (extendedMaximalIdeal v (𝒜.R j) e) :=
  henselianFunction_properties.2.1 _ F _

theorem isHenselianFunctionWithResidue_evalAtPoint {ℓ : EntireLetter k v F e} {i j : 𝒜.ι} (D : ExtensionData 𝒜 ℓ i j) (p : MvPolynomial D.s (groundValuationRing k v)) :
    IsHenselianFunctionWithResidue (extendedMaximalIdeal v (𝒜.R j) e) (fun π => evalAtPoint 𝒜 D.s D.z π p) (C (residueEval 𝒜 D.s D.r p)) := by
  have hR := henselianFunctionRingOps_mvPolynomial (𝒜 := 𝒜) (e := e) (F := F) j
  induction p using MvPolynomial.induction_on with
  | C c =>
    have e1 : ∀ π : MvPolynomial (Fin e) (𝒜.R j) →+* F, evalAtPoint 𝒜 D.s D.z π (C c) = π (C (constantsToChartRing 𝒜 j c)) :=
      fun π => by simp [evalAtPoint]
    have e2 : residueEval 𝒜 D.s D.r (C c) = constantsToChartRing 𝒜 j c := by simp [residueEval]
    simp only [e1, e2]
    exact hR.1 _
  | add p q hp hq =>
    simp only [map_add]
    exact (hR.2.1 _ _ _ _ hp hq).1
  | mul_X p g hp =>
    have e1 : ∀ π : MvPolynomial (Fin e) (𝒜.R j) →+* F, evalAtPoint 𝒜 D.s D.z π (X g) = D.z g π :=
      fun π => by simp [evalAtPoint]
    have e2 : residueEval 𝒜 D.s D.r (X g) = D.r g := by simp [residueEval]
    simp only [map_mul, e1, e2]
    exact (hR.2.1 _ _ _ _ hp (D.hz g g.2)).2.1

theorem exists_isIsometricPoint_isGaussPoint (hL : ContainsGaussPoints k v F) :
    ∃ P : K →ₐ[k] F, IsIsometricPoint v P ∧ ∃ s : Fin e → F, IsGaussPoint (restrictPoint P v.integer) s := by
  obtain ⟨⟨P, hP⟩, h2⟩ := hL
  obtain ⟨s, hs⟩ := h2 P hP e
  exact ⟨P, hP, s, hs⟩

theorem isAdmissiblePoint_scaledPoint (j : 𝒜.ι) (ν : 𝒜.R j) {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {σ : Fin e → F}
    (hσ : ∀ l, ‖σ l‖ ≤ 1) : IsAdmissiblePoint (extendedMaximalIdeal v (𝒜.R j) e) (scaledPoint 𝒜 j ν P σ) := by
  refine isAdmissiblePoint_evalPoint_of_mem_centredPoints 𝒜 (restrictPoint_mem_centredPoints 𝒜 hP j) _ fun l => ?_
  rw [norm_mul]
  exact mul_le_one₀ (norm_restrictPoint_le_one hP (𝒜.R j) (𝒜.R_le j) ν) (norm_nonneg _) (hσ l)

theorem evalAtPoint_eq_zero_of_aevalGenerators_eq_zero (hL : ContainsGaussPoints k v F) {ℓ : EntireLetter k v F e} {i j : 𝒜.ι} (D : ExtensionData 𝒜 ℓ i j)
    (p : MvPolynomial D.s (groundValuationRing k v)) (hp : aevalGenerators D.s p = 0) (π : MvPolynomial (Fin e) (𝒜.R j) →+* F)
    (hπ : IsAdmissiblePoint (extendedMaximalIdeal v (𝒜.R j) e) π) : evalAtPoint 𝒜 D.s D.z π p = 0 := by
  obtain ⟨P, hP, s₀, hs₀⟩ := exists_isIsometricPoint_isGaussPoint (e := e) hL
  obtain ⟨hadm, hinj⟩ := isAdmissiblePoint_and_injective_evalPoint_mul 𝒜 hP hs₀ j D.ν D.hν
  have := 𝒜.normal j
  have hI := henselianFunctionIdentity_forall_completeAlgClosed henselianFunction_properties (MvPolynomial (Fin e) (𝒜.R j)) F (extendedMaximalIdeal v (𝒜.R j) e)
  refine hI inferInstance (isIntegrallyClosed_mvPolynomial_fin _ e) (extendedMaximalIdeal_isPrime v _ (𝒜.R_le j) e)
    (fun π => evalAtPoint 𝒜 D.s D.z π p) ⟨_, isHenselianFunctionWithResidue_evalAtPoint D p⟩ _ hadm hinj ?_ π hπ
  have h1 := congrArg (fun g => g p) (evalAtPoint_scaledPoint D P s₀ hP hs₀.1)
  simp only [RingHom.comp_apply] at h1
  change evalAtPoint 𝒜 D.s D.z (scaledPoint 𝒜 j D.ν P s₀) p = 0
  rw [h1]
  simp [hp]

theorem norm_apply_scaledPoint_sub_lt_one (j : 𝒜.ι) (ν : 𝒜.R j) {f : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {r : 𝒜.R j}
    (hf : IsHenselianFunctionWithResidue (extendedMaximalIdeal v (𝒜.R j) e) f (C r)) {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {σ : Fin e → F}
    (hσ : ∀ l, ‖σ l‖ ≤ 1) : ‖f (scaledPoint 𝒜 j ν P σ) - P (r : K)‖ < 1 := by
  have h := ((henselianFunctionRingOps_mvPolynomial (𝒜 := 𝒜) (e := e) (F := F) j).2.2.2.2.1 f _ hf _ (isAdmissiblePoint_scaledPoint j ν hP hσ)).1
  rwa [scaledPoint_C] at h

theorem norm_apply_of_isIsometricPoint {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) (x : K) : ‖P x‖ = v x := by
  have := congrArg (fun r : ℝ≥0 => (r : ℝ)) (hP x)
  simpa using this

theorem valuation_lt_one_of_norm_lt_one (j : 𝒜.ι) (ν : 𝒜.R j) {f : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {r : 𝒜.R j}
    (hf : IsHenselianFunctionWithResidue (extendedMaximalIdeal v (𝒜.R j) e) f (C r)) {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {σ : Fin e → F}
    (hσ : ∀ l, ‖σ l‖ ≤ 1) (h : ‖f (scaledPoint 𝒜 j ν P σ)‖ < 1) : v (r : K) < 1 := by
  have h1 := norm_apply_scaledPoint_sub_lt_one j ν hf hP hσ
  have h2 : ‖P (r : K)‖ < 1 := by
    have : P (r : K) = f (scaledPoint 𝒜 j ν P σ) - (f (scaledPoint 𝒜 j ν P σ) - P (r : K)) := by ring
    rw [this]
    exact norm_sub_lt_one h h1
  rw [norm_apply_of_isIsometricPoint hP] at h2
  exact_mod_cast h2

theorem valuation_eq_one_of_norm_eq_one (j : 𝒜.ι) (ν : 𝒜.R j) {f : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {r : 𝒜.R j}
    (hf : IsHenselianFunctionWithResidue (extendedMaximalIdeal v (𝒜.R j) e) f (C r)) {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {σ : Fin e → F}
    (hσ : ∀ l, ‖σ l‖ ≤ 1) (h : ‖f (scaledPoint 𝒜 j ν P σ)‖ = 1) : v (r : K) = 1 := by
  have h1 := norm_apply_scaledPoint_sub_lt_one j ν hf hP hσ
  rw [← norm_neg, neg_sub, ← h] at h1
  have h2 := (norm_eq_of_norm_sub_lt h1).trans h
  rw [norm_apply_of_isIsometricPoint hP] at h2
  exact_mod_cast h2

theorem valuation_sub_lt_one_of_residues (j : 𝒜.ι) (ν : 𝒜.R j) {f : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → F} {r r' : 𝒜.R j}
    (hf : IsHenselianFunctionWithResidue (extendedMaximalIdeal v (𝒜.R j) e) f (C r)) (hf' : IsHenselianFunctionWithResidue (extendedMaximalIdeal v (𝒜.R j) e) f (C r'))
    {P : K →ₐ[k] F} (hP : IsIsometricPoint v P) {σ : Fin e → F} (hσ : ∀ l, ‖σ l‖ ≤ 1) : v ((r - r' : 𝒜.R j) : K) < 1 := by
  have h1 := norm_apply_scaledPoint_sub_lt_one j ν hf hP hσ
  have h2 := norm_apply_scaledPoint_sub_lt_one j ν hf' hP hσ
  have h3 : ‖P ((r - r' : 𝒜.R j) : K)‖ < 1 := by
    have : P ((r - r' : 𝒜.R j) : K) = (f (scaledPoint 𝒜 j ν P σ) - P (r' : K)) - (f (scaledPoint 𝒜 j ν P σ) - P (r : K)) := by
      rw [show ((r - r' : 𝒜.R j) : K) = (r : K) - r' from rfl, map_sub]; ring
    rw [this]
    exact norm_sub_lt_one h2 h1
  rw [norm_apply_of_isIsometricPoint hP] at h3
  exact_mod_cast h3

end
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases.ExtensionTransfer
