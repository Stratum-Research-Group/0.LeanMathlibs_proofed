import Desingularization.SemistableReduction.StableCharts.ThetaPushOnChartHenselization
import Desingularization.SemistableReduction.StableCharts.IsometricFamilyTorus
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.ThetaPushExtension
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend Desingularization.SemistableReduction.EquivariantActions.ShiftAction

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω] {k : Type u} [Field k] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA}

theorem baseEmbedding_mem_fieldRange (Y : PushedEmbedding X) (f : K) : baseEmbedding Y f ∈ Y.Q.fieldRange := AlgHom.mem_fieldRange.2 ⟨_, rfl⟩

theorem parameter_mem_fieldRange_embedding (Y : PushedEmbedding X) : Y.u ∈ Y.Q.fieldRange :=
  AlgHom.mem_fieldRange.2 ⟨⟨Y.u, mem_sup_adjoin_range_self K ![Y.u] 0⟩, Y.Q_u _ rfl⟩

noncomputable def pullbackToBase (Y : PushedEmbedding X) (χ : Y.Q.fieldRange →ₐ[k] Ω) : K →ₐ[k] Ω :=
  χ.comp ((IntermediateField.inclusion (imageOfBase_le_fieldRange Y)).comp (toFieldRange (baseEmbedding Y)))

theorem pullbackToBase_apply (Y : PushedEmbedding X) (χ : Y.Q.fieldRange →ₐ[k] Ω) (f : K) : pullbackToBase Y χ f = χ ⟨baseEmbedding Y f, baseEmbedding_mem_fieldRange Y f⟩ := rfl

theorem isGaussTuple_append_natAdd {L : IntermediateField k Ω} (a' a'' : Fin (N + X.e) → Ω)
    (hG : IsGaussTuple (normValuation Ω) L.val (Fin.append a' a'') 1) :
    IsGaussTuple (normValuation Ω) L.val (Fin.append (fun i => a' (Fin.natAdd N i)) (fun i => a'' (Fin.natAdd N i))) 1 := by
  have h1 : IsGaussTuple (normValuation Ω) L.val a' 1 := by
    have := isGaussTuple_comp_injective hG (Fin.castAdd_injective (N + X.e) (N + X.e))
    convert this using 1 <;> funext i <;> simp
  have hG' : IsGaussTuple (normValuation Ω) L.val (Fin.append a' a'') (Fin.append 1 1) := by rw [append_one_one]; exact hG
  have h2 := isGaussTuple_sup_adjoin_of_append hG'
  have hc' : IsGaussTuple (normValuation Ω) L.val (fun i => a' (Fin.natAdd N i)) 1 := by
    have := isGaussTuple_comp_injective h1 (Fin.natAdd_injective X.e N)
    convert this using 1 <;> funext i <;> rfl
  have hc'' : IsGaussTuple (normValuation Ω) (L ⊔ adjoin k (range a')).val (fun i => a'' (Fin.natAdd N i)) 1 := by
    have := isGaussTuple_comp_injective h2 (Fin.natAdd_injective X.e N)
    convert this using 1 <;> funext i <;> rfl
  have hle : L ⊔ adjoin k (range fun i => a' (Fin.natAdd N i)) ≤ L ⊔ adjoin k (range a') :=
    sup_le_sup_left (adjoin.mono _ _ _ (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)) _
  have := isGaussTuple_append hc' (isGaussTuple_of_le hle hc'')
  rwa [append_one_one] at this

theorem isGroupLaw_of_thetaPush (Y : PushedEmbedding X) (hF : PushedEmbeddingSpec Y) (hN2 : ThetaPushAdditive Y)
    (ϑ : K →ₐ[k] Ω) (hϑR : ∀ b : chartSubring X.C₁, ϑ b = thetaPushOnChart X true (baseEmbedding Y) Y.u Y.c b) (hϑn : ∀ f, ‖ϑ f‖ = ‖baseEmbedding Y f‖)
    (Θp : IsometricFamily Y.Q.fieldRange (Fin.append a Y.c)) (hg : ∀ f : K, Θp.g (baseEmbedding Y f) = ϑ f) (hgu : Θp.g Y.u = Y.u) :
    Θp.IsGroupLaw := by
  classical
  have hcn : ∀ i, ‖Y.c i‖ ≤ 1 := fun i => (norm_extraVariables Y i).le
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
  have hj₁u : j₁ Y.u = Y.u := hj₁f ⟨Y.u, parameter_mem_fieldRange_embedding Y⟩
  have hj₃u : j₃ Y.u = Y.u := hj₃f ⟨Y.u, parameter_mem_fieldRange_embedding Y⟩
  have hj₂u : j₂ Y.u = Y.u := by
    rw [hj₂f ⟨Y.u, parameter_mem_fieldRange_embedding Y⟩, hQ₁']; show j₁ (Θp.g Y.u) = Y.u; rw [hgu, hj₁u]
  set ϑ' := pullbackToBase Y Q₁ with hϑ'
  have hϑ'a : ∀ f, ϑ' f = j₁ (ϑ f) := fun f => by
    rw [hϑ', pullbackToBase_apply, hQ₁']; show j₁ (Θp.g (baseEmbedding Y f)) = _; rw [hg]
  have hϑ'R : ∀ b : chartSubring X.C₁, ϑ' b = thetaPushOnChart X true (baseEmbedding Y) Y.u c' b := fun b => by
    rw [hϑ'a, hϑR]
    exact algEquiv_thetaPushOnChart_of_isometry Y hF true j₁ hj₁i (baseEmbedding Y) (baseEmbedding Y) (fun _ => rfl) Y.c c' hcn
      (fun r => hj₁f ⟨baseEmbedding Y r, baseEmbedding_mem_fieldRange Y r⟩) hj₁c hj₁u b
  have hQ₂b : ∀ b : chartSubring X.C₁, pullbackToBase Y Q₂ b = thetaPushOnChart X true ϑ' Y.u c'' b := fun b => by
    rw [pullbackToBase_apply, hQ₂']; show j₂ (Θp.g (baseEmbedding Y b)) = _; rw [hg, hϑR]
    exact algEquiv_thetaPushOnChart_of_isometry Y hF true j₂ hj₂i (baseEmbedding Y) ϑ' (fun _ => rfl) Y.c c'' hcn
      (fun r => (hj₂f ⟨baseEmbedding Y r, baseEmbedding_mem_fieldRange Y r⟩).trans (pullbackToBase_apply Y Q₁ r).symm) hj₂c hj₂u b
  have hQ₃b : ∀ b : chartSubring X.C₁, pullbackToBase Y Q₃ b = thetaPushOnChart X true (baseEmbedding Y) Y.u (c' + c'') b := fun b => by
    rw [pullbackToBase_apply, hQ₃']; show j₃ (Θp.g (baseEmbedding Y b)) = _; rw [hg, hϑR]
    exact algEquiv_thetaPushOnChart_of_isometry Y hF true j₃ hj₃i (baseEmbedding Y) (baseEmbedding Y) (fun _ => rfl) Y.c (c' + c'') hcn
      (fun r => hj₃f ⟨baseEmbedding Y r, baseEmbedding_mem_fieldRange Y r⟩) hj₃c hj₃u b
  obtain ⟨θ, hθ, hN⟩ := hN2 c' c'' (isGaussTuple_append_natAdd a' a'' hG) ϑ' hϑ'R
  have hnearR : ∀ b : chartSubring X.C₁, ‖restrictPoint (pullbackToBase Y Q₂) (chartSubring X.C₁) b - pullbackToBase Y Q₃ b‖ ≤ θ * ‖pullbackToBase Y Q₃ b‖ := fun b => by
    show ‖pullbackToBase Y Q₂ b - pullbackToBase Y Q₃ b‖ ≤ _
    rw [hQ₂b, hQ₃b]; exact hN b
  obtain ⟨ϑ₂, hϑ₂R, hϑ₂n⟩ := exists_algHom_extend_of_near X.C₁ (restrictPoint (pullbackToBase Y Q₂) (chartSubring X.C₁)) (pullbackToBase Y Q₃)
    (fun b c0 hb => by show pullbackToBase Y Q₂ (b : K) = _; rw [hb, AlgHom.commutes]) hθ hnearR
  have hϑ₂ : ϑ₂ = pullbackToBase Y Q₂ := algHom_ext_of_chartSubring X.C₁ _ _ hϑ₂R
  rw [hϑ₂] at hϑ₂n
  have hθ' : max θ 0 < 1 := max_lt hθ one_pos
  have hiso : ∀ (j : Ω ≃ₐ[k] Ω), (∀ z, ‖j z‖ = ‖z‖) → ∀ (χ : Y.Q.fieldRange →ₐ[k] Ω), (∀ f, χ f = j (Θp.g f)) →
      ∀ x : Y.Q.fieldRange, ‖χ x‖ = ‖(x : Ω)‖ := fun j hj χ hχ x => by rw [hχ, hj, Θp.iso]
  have hM2 : ∀ i, (![Y.u] : Fin 1 → Ω) i ∈ Y.Q.fieldRange := fun i => by
    have : i = 0 := Subsingleton.elim _ _
    subst this; exact parameter_mem_fieldRange_embedding Y
  have hM3 : Y.Q.fieldRange ≤ imageOfBase Y ⊔ adjoin k (range ![Y.u]) := (adjoinTuple_imageOfBase_parameter_eq_fieldRange Y).symm.le
  have hGu : IsGaussTuple (normValuation Ω) (imageOfBase Y).val ![Y.u] ![Y.ru] := isGaussTuple_of_le le_sup_left (isGaussTuple_parameter henselianFunctionsAreRestrictedPowerSeries Y)
  have hfin := norm_sub_le_mul_of_isGaussTuple_of_eq_on_tuple (imageOfBase_le_fieldRange Y) hM2 hM3 hGu (χ₁ := Q₃) (χ₂ := Q₂) (hiso j₃ hj₃i Q₃ hQ₃') hθ'
    (fun x => by
      have e : (IntermediateField.inclusion (imageOfBase_le_fieldRange Y) x : Y.Q.fieldRange) = ⟨baseEmbedding Y (fieldRangeInverse (baseEmbedding Y) x), baseEmbedding_mem_fieldRange Y _⟩ :=
        Subtype.ext (apply_fieldRangeInverse (baseEmbedding Y) x).symm
      rw [e, ← pullbackToBase_apply, ← pullbackToBase_apply]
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
end Desingularization.SemistableReduction.FormalFlows.ProductChartPushforward.ThetaPushExtension
