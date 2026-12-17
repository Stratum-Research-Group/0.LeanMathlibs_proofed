import Desingularization.LogResolution.StableChartRefinement.ThetaPushHenselization
import Desingularization.LogResolution.StableChartRefinement.TorusForParameter
import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.BaseFieldImage
import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.LogResolution.StableChartRefinement.ChartTower
import Desingularization.LogResolution.HahnFieldEmbeddings.LargeHahnField
import Desingularization.HenselianFunctions.HenselianFunctionRingOps
import Desingularization.LogResolution.StableChartRefinement.MovedGround.MovedGround
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies.ThetaPush
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleAppend Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA}

theorem pushedPoint_mem_fieldRange (Y : PushedValuation X) (f : K) : pushedPoint Y f ∈ Y.Q.fieldRange := AlgHom.mem_fieldRange.2 ⟨_, rfl⟩

theorem gaussVariable_mem_fieldRange (Y : PushedValuation X) : Y.u ∈ Y.Q.fieldRange :=
  AlgHom.mem_fieldRange.2 ⟨⟨Y.u, apply_mem_sup_adjoin_range K ![Y.u] 0⟩, Y.Q_u _ rfl⟩

noncomputable def restrictToBase (Y : PushedValuation X) (χ : Y.Q.fieldRange →ₐ[k] Ω) : K →ₐ[k] Ω :=
  χ.comp ((IntermediateField.inclusion (baseFieldImage_le_fieldRange Y)).comp (toFieldRange (pushedPoint Y)))

theorem restrictToBase_apply (Y : PushedValuation X) (χ : Y.Q.fieldRange →ₐ[k] Ω) (f : K) : restrictToBase Y χ f = χ ⟨pushedPoint Y f, pushedPoint_mem_fieldRange Y f⟩ := rfl

theorem isGaussTuple_append_natAdd {L : IntermediateField k Ω} (a' a'' : Fin (N + X.e) → Ω)
    (hG : IsGaussTuple (normValuation Ω) L.val (Fin.append a' a'') 1) :
    IsGaussTuple (normValuation Ω) L.val (Fin.append (fun i => a' (Fin.natAdd N i)) (fun i => a'' (Fin.natAdd N i))) 1 := by
  have h1 : IsGaussTuple (normValuation Ω) L.val a' 1 := by
    have := isGaussTuple_comp_of_injective hG (Fin.castAdd_injective (N + X.e) (N + X.e))
    convert this using 1 <;> funext i <;> simp
  have hG' : IsGaussTuple (normValuation Ω) L.val (Fin.append a' a'') (Fin.append 1 1) := by rw [append_one_one]; exact hG
  have h2 := isGaussTuple_of_append hG'
  have hc' : IsGaussTuple (normValuation Ω) L.val (fun i => a' (Fin.natAdd N i)) 1 := by
    have := isGaussTuple_comp_of_injective h1 (Fin.natAdd_injective X.e N)
    convert this using 1 <;> funext i <;> rfl
  have hc'' : IsGaussTuple (normValuation Ω) (L ⊔ adjoin k (range a')).val (fun i => a'' (Fin.natAdd N i)) 1 := by
    have := isGaussTuple_comp_of_injective h2 (Fin.natAdd_injective X.e N)
    convert this using 1 <;> funext i <;> rfl
  have hle : L ⊔ adjoin k (range fun i => a' (Fin.natAdd N i)) ≤ L ⊔ adjoin k (range a') :=
    sup_le_sup_left (adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)) _
  have := isGaussTuple_append hc' (isGaussTuple_mono hle hc'')
  rwa [append_one_one] at this

theorem hasGroupLaw_of_thetaPushAdditive (Y : PushedValuation X) (hF : PushedHasSmallerCorank Y) (hN2 : ThetaPushAdditive Y)
    (ϑ : K →ₐ[k] Ω) (hϑR : ∀ b : centerSubring X.C₁, ϑ b = thetaPush X true (pushedPoint Y) Y.u Y.c b) (hϑn : ∀ f, ‖ϑ f‖ = ‖pushedPoint Y f‖)
    (Θp : AutomorphismFamily Y.pushedGround Y.Q.fieldRange (Fin.append a Y.c)) (hg : ∀ f : K, Θp.g (pushedPoint Y f) = ϑ f) (hgu : Θp.g Y.u = Y.u) :
    Θp.HasGroupLaw := by
  classical
  have hcn : ∀ i, ‖Y.c i‖ ≤ 1 := fun i => (norm_familyParams Y i).le
  refine ⟨0, fun i => by simp, fun a' a'' hG Q₁ Q₂ Q₃ h1 h2 h3 => ?_⟩
  obtain ⟨j₁, hj₁i, hj₁f, hj₁a, hQ₁⟩ := h1
  obtain ⟨j₂, hj₂i, hj₂f, hj₂a, hQ₂⟩ := h2
  obtain ⟨j₃, hj₃i, hj₃f, hj₃a, hQ₃⟩ := h3
  have hQ₁' : ∀ f, Q₁ f = j₁ (Θp.g f) := fun f => hQ₁ f
  have hQ₂' : ∀ f, Q₂ f = j₂ (Θp.g f) := fun f => hQ₂ f
  have hQ₃' : ∀ f, Q₃ f = j₃ (Θp.g f) := fun f => hQ₃ f
  set c' : Fin X.e → Ω := fun i => a' (Fin.natAdd N i) with hc'
  set c'' : Fin X.e → Ω := fun i => a'' (Fin.natAdd N i) with hc''
  have hj₁c : ∀ i, j₁ (Y.c i) = c' i := fun i => by
    have := hj₁a (Fin.natAdd N i); rwa [Fin.append_right] at this
  have hj₂c : ∀ i, j₂ (Y.c i) = c'' i := fun i => by
    have := hj₂a (Fin.natAdd N i); rwa [Fin.append_right] at this
  have hj₃c : ∀ i, j₃ (Y.c i) = (c' + c'') i := fun i => by
    have := hj₃a (Fin.natAdd N i); rw [Fin.append_right] at this; rw [this]; simp [hc', hc'']
  have hj₁u : j₁ Y.u = Y.u := hj₁f ⟨Y.u, gaussVariable_mem_fieldRange Y⟩
  have hj₃u : j₃ Y.u = Y.u := hj₃f ⟨Y.u, gaussVariable_mem_fieldRange Y⟩
  have hj₂u : j₂ Y.u = Y.u := by
    rw [hj₂f ⟨Y.u, gaussVariable_mem_fieldRange Y⟩, hQ₁']; show j₁ (Θp.g Y.u) = Y.u; rw [hgu, hj₁u]
  set ϑ' := restrictToBase Y Q₁ with hϑ'
  have hϑ'a : ∀ f, ϑ' f = j₁ (ϑ f) := fun f => by
    rw [hϑ', restrictToBase_apply, hQ₁']; show j₁ (Θp.g (pushedPoint Y f)) = _; rw [hg]
  have hϑ'R : ∀ b : centerSubring X.C₁, ϑ' b = thetaPush X true (pushedPoint Y) Y.u c' b := fun b => by
    rw [hϑ'a, hϑR]
    exact map_thetaPush_of_isometry Y hF true j₁ hj₁i (pushedPoint Y) (pushedPoint Y) (fun _ => rfl) Y.c c' hcn
      (fun r => hj₁f ⟨pushedPoint Y r, pushedPoint_mem_fieldRange Y r⟩) hj₁c hj₁u b
  have hQ₂b : ∀ b : centerSubring X.C₁, restrictToBase Y Q₂ b = thetaPush X true ϑ' Y.u c'' b := fun b => by
    rw [restrictToBase_apply, hQ₂']; show j₂ (Θp.g (pushedPoint Y b)) = _; rw [hg, hϑR]
    exact map_thetaPush_of_isometry Y hF true j₂ hj₂i (pushedPoint Y) ϑ' (fun _ => rfl) Y.c c'' hcn
      (fun r => (hj₂f ⟨pushedPoint Y r, pushedPoint_mem_fieldRange Y r⟩).trans (restrictToBase_apply Y Q₁ r).symm) hj₂c hj₂u b
  have hQ₃b : ∀ b : centerSubring X.C₁, restrictToBase Y Q₃ b = thetaPush X true (pushedPoint Y) Y.u (c' + c'') b := fun b => by
    rw [restrictToBase_apply, hQ₃']; show j₃ (Θp.g (pushedPoint Y b)) = _; rw [hg, hϑR]
    exact map_thetaPush_of_isometry Y hF true j₃ hj₃i (pushedPoint Y) (pushedPoint Y) (fun _ => rfl) Y.c (c' + c'') hcn
      (fun r => hj₃f ⟨pushedPoint Y r, pushedPoint_mem_fieldRange Y r⟩) hj₃c hj₃u b
  obtain ⟨θ, hθ, hN⟩ := hN2 c' c'' (isGaussTuple_append_natAdd a' a'' hG) ϑ' hϑ'R
  have hnearR : ∀ b : centerSubring X.C₁, ‖restrictPoint (restrictToBase Y Q₂) (centerSubring X.C₁) b - restrictToBase Y Q₃ b‖ ≤ θ * ‖restrictToBase Y Q₃ b‖ := fun b => by
    show ‖restrictToBase Y Q₂ b - restrictToBase Y Q₃ b‖ ≤ _
    rw [hQ₂b, hQ₃b]; exact hN b
  obtain ⟨ϑ₂, hϑ₂R, hϑ₂n⟩ := exists_algHom_extend_near X.C₁ (restrictPoint (restrictToBase Y Q₂) (centerSubring X.C₁)) (restrictToBase Y Q₃)
    (fun b c0 hb => by show restrictToBase Y Q₂ (b : K) = _; rw [hb, AlgHom.commutes]) hθ hnearR
  have hϑ₂ : ϑ₂ = restrictToBase Y Q₂ := algHom_ext_of_eq_on_centerSubring X.C₁ _ _ hϑ₂R
  rw [hϑ₂] at hϑ₂n
  have hθ' : max θ 0 < 1 := max_lt hθ one_pos
  have hiso : ∀ (j : Ω ≃ₐ[k] Ω), (∀ z, ‖j z‖ = ‖z‖) → ∀ (χ : Y.Q.fieldRange →ₐ[k] Ω), (∀ f, χ f = j (Θp.g f)) →
      ∀ x : Y.Q.fieldRange, ‖χ x‖ = ‖(x : Ω)‖ := fun j hj χ hχ x => by rw [hχ, hj, Θp.iso]
  have hM2 : ∀ i, (![Y.u] : Fin 1 → Ω) i ∈ Y.Q.fieldRange := fun i => by
    have : i = 0 := Subsingleton.elim _ _
    subst this; exact gaussVariable_mem_fieldRange Y
  have hM3 : Y.Q.fieldRange ≤ baseFieldImage Y ⊔ adjoin k (range ![Y.u]) := (adjoinTuple_baseFieldImage_eq_fieldRange Y).symm.le
  have hGu : IsGaussTuple (normValuation Ω) (baseFieldImage Y).val ![Y.u] ![Y.ru] := isGaussTuple_mono le_sup_left (isGaussTuple_gaussVariable IsPresentedFunction.exists_tateExpansion Y)
  have hfin := norm_sub_le_mul_norm_of_isGaussTuple (baseFieldImage_le_fieldRange Y) hM2 hM3 hGu (χ₁ := Q₃) (χ₂ := Q₂) (hiso j₃ hj₃i Q₃ hQ₃') hθ'
    (fun x => by
      have e : (IntermediateField.inclusion (baseFieldImage_le_fieldRange Y) x : Y.Q.fieldRange) = ⟨pushedPoint Y (fieldRangeInverse (pushedPoint Y) x), pushedPoint_mem_fieldRange Y _⟩ :=
        Subtype.ext (apply_fieldRangeInverse (pushedPoint Y) x).symm
      rw [e, ← restrictToBase_apply, ← restrictToBase_apply]
      exact hϑ₂n _)
    (fun i => by
      have : i = 0 := Subsingleton.elim _ _
      subst this
      rw [hQ₃', hQ₂']
      show j₃ (Θp.g Y.u) = j₂ (Θp.g Y.u)
      rw [hgu, hj₃u, hj₂u])
  refine ⟨max θ 0, hθ', fun x => ?_⟩
  rw [norm_sub_rev, hiso j₂ hj₂i Q₂ hQ₂' x, ← hiso j₃ hj₃i Q₃ hQ₃' x]
  exact hfin x

end
end Desingularization.LogResolution.PushedBall.PushedFamilies.ThetaPush
