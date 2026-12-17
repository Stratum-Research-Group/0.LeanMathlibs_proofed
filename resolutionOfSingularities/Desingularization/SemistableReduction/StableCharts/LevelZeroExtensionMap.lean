import Desingularization.SemistableReduction.StableCharts.RescaledPoint
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
open Desingularization.HenselianFunctions.IsHenselianFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : Atlas k K v)

open Classical in
noncomputable def levelZeroExtensionMap {j0 j1 : 𝒜.ι} (h01 : 𝒜.R j0 ≤ 𝒜.R j1) {e : ℕ} (ν0 : 𝒜.R j1)
    (T0 : (MvPolynomial (Fin e) (𝒜.R j1) →+* F) → (𝒜.R j0 →+* F)) :
    (Fin e → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F) :=
  fun s Q => if h : ∃ π ∈ 𝒜.centredPoints F j1, π.comp (Subring.inclusion h01) = Q then
    T0 (Desingularization.HenselianFunctions.evalPoint h.choose fun a => h.choose ν0 * s a) else Q

theorem levelZeroExtensionMap_comp_inclusion {j0 j1 : 𝒜.ι} (h01 : 𝒜.le j0 j1) {e : ℕ} (ν0 : 𝒜.R j1)
    (T0 : (MvPolynomial (Fin e) (𝒜.R j1) →+* F) → (𝒜.R j0 →+* F)) {π : 𝒜.R j1 →+* F}
    (hπ : π ∈ 𝒜.centredPoints F j1) (s : Fin e → F) :
    levelZeroExtensionMap 𝒜 (𝒜.le_R j0 j1 h01) ν0 T0 s (π.comp (Subring.inclusion (𝒜.le_R j0 j1 h01))) =
      T0 (Desingularization.HenselianFunctions.evalPoint π fun a => π ν0 * s a) := by
  have hex : ∃ π' ∈ 𝒜.centredPoints F j1, π'.comp (Subring.inclusion (𝒜.le_R j0 j1 h01)) =
      π.comp (Subring.inclusion (𝒜.le_R j0 j1 h01)) := ⟨π, hπ, rfl⟩
  unfold levelZeroExtensionMap
  rw [dif_pos hex]
  have := HenselianExtensionMap.eq_of_mem_centredPoints_of_comp_inclusion_eq 𝒜 h01 hex.choose_spec.1 hex.choose_spec.2
  rw [this]

theorem isHenselianMap_of_isActionExtension {e : ℕ} {ℓ : HenselianPointAction k v F e} {i j : 𝒜.ι} {ν : 𝒜.R j}
    {T : (MvPolynomial (Fin e) (𝒜.R j) →+* F) → (𝒜.R i →+* F)} (hT : IsActionExtension 𝒜 ℓ i j ν T) :
    IsHenselianMap (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R j) e) (HenselianExtensionMap.idealValuationLtOne v (𝒜.R i) (𝒜.R_le i)) C (RingHom.id _) T := by
  obtain ⟨⟨τ, h1, h2, h3⟩, -, -⟩ := hT
  exact ⟨τ, h1, fun b hb => h2 b hb, fun c => h3 c⟩

theorem levelZeroExtensionMap_eq_actionExtension_of_le {e : ℕ} (ℓ : HenselianPointAction k v F e) {j0 j1 jl jl1 : 𝒜.ι} (h01 : 𝒜.le j0 j1)
    (h0l : 𝒜.R j0 ≤ 𝒜.R jl) (h1L : 𝒜.le j1 jl1)
    {ν0 : K} (hν0 : ν0 ∈ 𝒜.R j1) {T0 : (MvPolynomial (Fin e) (𝒜.R j1) →+* F) → (𝒜.R j0 →+* F)}
    (hT0 : IsActionExtension 𝒜 ℓ j0 j1 ⟨ν0, hν0⟩ T0)
    {νl : K} (hνl : νl ∈ 𝒜.R jl1) {Tl : (MvPolynomial (Fin e) (𝒜.R jl1) →+* F) → (𝒜.R jl →+* F)}
    (hTl : IsActionExtension 𝒜 ℓ jl jl1 ⟨νl, hνl⟩ Tl)
    (hνln : ∀ π ∈ 𝒜.centredPoints F jl1, ‖π ⟨νl, hνl⟩‖₊ = v νl) (hνl0 : νl ≠ 0) (hrat : ν0 / νl ∈ 𝒜.R jl1)
    (ρ : ℝ≥0) (hρ : ρ * v νl ≤ 1) (P₀ : K →ₐ[k] F) (hP₀ : IsPointOverValuation v P₀) (s₀ : Fin e → F)
    (hs₀ : Desingularization.HenselianFunctions.IsGaussPoint (restrictPoint P₀ v.integer) s₀) (h0L : 𝒜.R j0 ≤ 𝒜.R jl1) :
    ∀ π ∈ 𝒜.centredPoints F jl1, ∀ s : Fin e → F, (∀ a, ‖s a‖₊ ≤ ρ) →
      levelZeroExtensionMap 𝒜 (𝒜.le_R j0 j1 h01) ⟨ν0, hν0⟩ T0 s (π.comp (Subring.inclusion h0L)) =
        (Tl (Desingularization.HenselianFunctions.evalPoint π fun a => π ⟨νl, hνl⟩ * s a)).comp (Subring.inclusion h0l) := by
  intro π hπ s hs
  have hπ1 : π.comp (Subring.inclusion (𝒜.le_R j1 jl1 h1L)) ∈ 𝒜.centredPoints F j1 :=
    HenselianExtensionMap.comp_inclusion_mem_centredPoints 𝒜 h1L hπ
  have hQ : π.comp (Subring.inclusion h0L) =
      (π.comp (Subring.inclusion (𝒜.le_R j1 jl1 h1L))).comp
        (Subring.inclusion (𝒜.le_R j0 j1 h01)) := RingHom.ext fun _ => rfl
  rw [hQ, levelZeroExtensionMap_comp_inclusion 𝒜 h01 _ T0 hπ1 s]
  have hσ : ∀ a, ‖π ⟨νl, hνl⟩ * s a‖ ≤ 1 := fun a => by
    rw [norm_mul]
    have h1 : ‖π ⟨νl, hνl⟩‖ = v νl := by rw [← coe_nnnorm, hνln π hπ]
    have h2 : ‖s a‖ ≤ ρ := by exact_mod_cast hs a
    calc ‖π ⟨νl, hνl⟩‖ * ‖s a‖ ≤ v νl * ρ := by
          rw [h1]; exact mul_le_mul_of_nonneg_left h2 (by positivity)
      _ ≤ 1 := by rw [mul_comm]; exact_mod_cast hρ
  have hg := isHenselianMap_comp
    (isHenselianMap_rescalePoint (F := F) v (𝒜.R_le jl1) (𝒜.le_R j1 jl1 h1L) (e := e) ⟨ν0 / νl, hrat⟩)
    (isHenselianMap_of_isActionExtension 𝒜 hT0)
  obtain ⟨had0, hinj⟩ := HenselianExtensionMap.isAdmissible_and_injective_evalPoint_of_isGaussPoint 𝒜 hP₀ hs₀ jl1 ⟨νl, hνl⟩ hνl0
  have hadm := HenselianExtensionMap.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ _ hσ
  have hr : ∀ q : 𝒜.R jl1 →+* F,
      q ⟨ν0 / νl, hrat⟩ * q ⟨νl, hνl⟩ = q ⟨ν0, 𝒜.le_R j1 jl1 h1L hν0⟩ := by
    intro q; rw [← map_mul]; congr 1; exact Subtype.ext (div_mul_cancel₀ ν0 hνl0)
  ext b
  have key := isHenselianFunction_eq_of_eq_at_injective v (𝒜.R jl1) (𝒜.R_le jl1) (𝒜.normal jl1) (isHenselianFunction_apply_of_isHenselianMap hg b)
    (isHenselianFunction_apply_of_isHenselianMap (isHenselianMap_of_isActionExtension 𝒜 hTl) ⟨b, h0l b.2⟩) _ had0 hinj ?_ _ hadm
  · simp only [rescalePoint_evalPoint] at key
    have hfun : (fun a => π ⟨ν0 / νl, hrat⟩ * (π ⟨νl, hνl⟩ * s a)) =
        fun a => (π.comp (Subring.inclusion (𝒜.le_R j1 jl1 h1L))) ⟨ν0, hν0⟩ * s a := by
      funext a; rw [← mul_assoc, hr]; rfl
    rw [hfun] at key
    exact key
  · simp only [rescalePoint_evalPoint]
    rw [hTl.2.2 P₀ s₀ hP₀ hs₀.1, restrictPoint_comp_inclusion]
    have : (fun a => restrictPoint P₀ (𝒜.R jl1) ⟨ν0 / νl, hrat⟩ *
          (P₀ ((⟨νl, hνl⟩ : 𝒜.R jl1) : K) * s₀ a)) =
        fun a => P₀ ((⟨ν0, hν0⟩ : 𝒜.R j1) : K) * s₀ a := by
      funext a; rw [← mul_assoc]; congr 1; exact hr (restrictPoint P₀ (𝒜.R jl1))
    rw [this, hT0.2.2 P₀ s₀ hP₀ hs₀.1]
    rfl

end
end Desingularization.SemistableReduction.FormalFlows.ExistsChartTowerInvertingActions
