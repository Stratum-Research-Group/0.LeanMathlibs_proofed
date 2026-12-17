import Desingularization.LogResolution.StableChartRefinement.ChainDifference
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
open Desingularization.LogResolution.PushedBall.IsPresentedFunction

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {v : Valuation K ℝ≥0}
variable {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F] [Algebra k F]
variable (𝒜 : ChartAtlas k K v)

variable {j0 jt : 𝒜.ι} {m : ℕ} {μ : K} {hμ : μ ∈ 𝒜.R jt} {rm : ℝ≥0} {Y₁ Y₂ : Finset K} {jc₁ jc₂ : 𝒜.ι}
    {Pt₁ : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → (𝒜.R jc₁ →+* F)}
    {Pt₂ : (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → (𝒜.R jc₂ →+* F)}
    {Pk₁ Pk₂ : (K →ₐ[k] F) → (Fin m → F) → (K →ₐ[k] F)}
    {U₁ U₂ : K → (MvPolynomial (Fin m) (𝒜.R jt) →+* F) → F}
    {Mk₁ Mk₂ : (Fin m → F) → (𝒜.R j0 →+* F) → (𝒜.R j0 →+* F)}

theorem norm_sub_lt_one_of_isIsometricPoint (hS₁ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂)
    (hμn : ∀ π ∈ 𝒜.centredPoints F jt, ‖π ⟨μ, hμ⟩‖₊ = v μ) (hμρ : v μ ≤ rm)
    (P₀ : K →ₐ[k] F) (hP₀ : IsIsometricPoint v P₀) (S₀ : Fin m → F) (hS₀ : ∀ l, ‖S₀ l‖ ≤ 1)
    (b : 𝒜.R j0) (hiso : ‖Pk₁ P₀ S₀ b - Pk₂ P₀ S₀ b‖ < 1) :
    ∀ ρ : ℝ≥0, ρ * rm ≤ 1 → ∀ π ∈ 𝒜.centredPoints F jt, ∀ s : Fin m → F, (∀ l, ‖s l‖₊ ≤ ρ) →
      ∀ h0 : 𝒜.R j0 ≤ 𝒜.R jt,
      ‖Mk₁ s (π.comp (Subring.inclusion h0)) b - Mk₂ s (π.comp (Subring.inclusion h0)) b‖ < 1 := by
  intro ρ hρ π hπ s hs h0
  have hμρ' : ρ * v μ ≤ 1 := (mul_le_mul_of_nonneg_left hμρ ρ.2).trans hρ
  obtain ⟨c₁, hc₁⟩ := exists_isPresentedFunctionWithResidue_apply_const hS₁.hmap (Subring.inclusion hS₁.h0c b)
  obtain ⟨c₂, hc₂⟩ := exists_isPresentedFunctionWithResidue_apply_const hS₂.hmap (Subring.inclusion hS₂.h0c b)
  have hh : IsPresentedFunctionWithResidue (groundPolynomial 𝒜.gr (𝒜.R jt) m) (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m) (chainDifference 𝒜 hS₁ hS₂ b) (C c₁ + -C c₂) :=
    Desingularization.LogResolution.PushedBall.IsPresentedFunction.congr (add hc₁ (neg hc₂)) (fun _ _ => by simp only [chainDifference, RingHom.id_apply]; ring)
  have hadm0 : Desingularization.HenselianFunctions.IsAdmissible (Desingularization.HenselianFunctions.maximalIdealMvPolynomial v (𝒜.R jt) m) (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * S₀ l) :=
    PointExtension.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 (PointExtension.restrictPoint_mem_centredPoints 𝒜 hP₀ jt) _ fun l => by
      rw [norm_mul]; exact mul_le_one₀ (PointExtension.norm_restrictPoint_le_one hP₀ _ (𝒜.R_le jt) ⟨μ, hμ⟩) (norm_nonneg _) (hS₀ l)
  have h1 := (norm_sub_lt_one_and_norm_le_one hh _ hadm0).1
  rw [chainDifference_evalPoint_restrictPoint 𝒜 hS₁ hS₂ b P₀ hP₀ S₀ hS₀] at h1
  have h2 : ‖(Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * S₀ l) (C c₁ + -C c₂)‖ < 1 := by
    have := IsUltrametricDist.norm_add_le_max (Pk₁ P₀ S₀ b - Pk₂ P₀ S₀ b)
      (-((Pk₁ P₀ S₀ b - Pk₂ P₀ S₀ b) - (Desingularization.HenselianFunctions.evalPoint (restrictPoint P₀ (𝒜.R jt)) fun l => P₀ μ * S₀ l) (C c₁ + -C c₂)))
    rw [norm_neg, neg_sub, add_sub_cancel] at this
    exact lt_of_le_of_lt this (max_lt hiso h1)
  have hv : v ((c₁ : K) - (c₂ : K)) < 1 := by
    have : ‖P₀ ((c₁ : K) - (c₂ : K))‖ < 1 := by simpa [Desingularization.HenselianFunctions.evalPoint, restrictPoint, sub_eq_add_neg] using h2
    have h3 := hP₀ ((c₁ : K) - (c₂ : K))
    rw [← h3]; exact_mod_cast this
  have hσ := norm_mul_le_one_of_mul_valuation_le_one 𝒜 hμ (hμn π hπ) hμρ' hs
  have hadm := PointExtension.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ _ hσ
  have h4 := (norm_sub_lt_one_and_norm_le_one hh _ hadm).1
  have h5 : ‖(Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l) (C c₁ + -C c₂)‖ < 1 := by
    have : (Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l) (C c₁ + -C c₂) = π (c₁ - c₂) := by simp [Desingularization.HenselianFunctions.evalPoint, sub_eq_add_neg]
    rw [this]
    exact (hπ.2.1 _).2 (by simpa using hv)
  rw [sub_eq_chainDifference_evalPoint 𝒜 hS₁ hS₂ b ρ hρ π hπ s hs h0]
  have := IsUltrametricDist.norm_add_le_max
    (chainDifference 𝒜 hS₁ hS₂ b (Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l) - (Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l) (C c₁ + -C c₂))
    ((Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l) (C c₁ + -C c₂))
  rw [sub_add_cancel] at this
  exact lt_of_le_of_lt this (max_lt h4 h5)

theorem exists_uniform_norm_sub_le_lt_one (hS₁ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₁ jc₁ Pt₁ Pk₁ U₁ Mk₁)
    (hS₂ : ChainState (F := F) 𝒜 j0 jt m μ hμ rm Y₂ jc₂ Pt₂ Pk₂ U₂ Mk₂)
    (hμn : ∀ π ∈ 𝒜.centredPoints F jt, ‖π ⟨μ, hμ⟩‖₊ = v μ) (hμρ : v μ ≤ rm)
    (ρ : ℝ≥0) (hρ : ρ * rm ≤ 1) (π : 𝒜.R jt →+* F) (hπ : π ∈ 𝒜.centredPoints F jt) (s : Fin m → F) (hs : ∀ l, ‖s l‖₊ ≤ ρ)
    (h0 : 𝒜.R j0 ≤ 𝒜.R jt)
    (hpt : ∀ b, ‖Mk₂ s (π.comp (Subring.inclusion h0)) b - Mk₁ s (π.comp (Subring.inclusion h0)) b‖ < 1) :
    ∃ θ : ℝ, θ < 1 ∧ ∀ b, ‖Mk₂ s (π.comp (Subring.inclusion h0)) b - Mk₁ s (π.comp (Subring.inclusion h0)) b‖ ≤ θ := by
  have hμρ' : ρ * v μ ≤ 1 := (mul_le_mul_of_nonneg_left hμρ ρ.2).trans hρ
  have hσ := norm_mul_le_one_of_mul_valuation_le_one 𝒜 hμ (hμn π hπ) hμρ' hs
  have hadm := PointExtension.isAdmissible_evalPoint_of_mem_centredPoints 𝒜 hπ _ hσ
  have e₁ : Mk₁ s (π.comp (Subring.inclusion h0)) = _ := hS₁.real ρ hρ π hπ s hs
  have e₂ : Mk₂ s (π.comp (Subring.inclusion h0)) = _ := hS₂.real ρ hρ π hπ s hs
  rw [e₁, e₂] at hpt ⊢
  have p₁ := hS₁.pts π hπ _ hσ
  have p₂ := hS₂.pts π hπ _ hσ
  set ω := Desingularization.HenselianFunctions.evalPoint π fun l => π ⟨μ, hμ⟩ * s l
  refine exists_uniform_bound_of_groundField_bound 𝒜 j0 _ _ (fun f => (p₁.2.1 _).1) (fun f => (p₂.2.1 _).1) hpt ?_
  obtain ⟨hg, ι₁, θ₁, hθ₁, b₁⟩ := isGround_and_exists_near_of_isHenselianMap hS₁.hmap ((isGround_groundIn_iff (groundField_le_chartRing 𝒜 jc₁)).2 𝒜.gr_fgr) hadm
  obtain ⟨-, ι₂, θ₂, hθ₂, b₂⟩ := isGround_and_exists_near_of_isHenselianMap hS₂.hmap ((isGround_groundIn_iff (groundField_le_chartRing 𝒜 jc₂)).2 𝒜.gr_fgr) hadm
  refine ⟨max θ₂ θ₁, max_lt hθ₂ hθ₁, fun c hc => ?_⟩
  have c₁ := b₁ ⟨⟨c, 𝒜.gr_mem _ c hc⟩, hc⟩
  have c₂ := b₂ ⟨⟨c, 𝒜.gr_mem _ c hc⟩, hc⟩
  have c₀ := hpt ⟨c, 𝒜.gr_mem _ c hc⟩
  set x₁ := ι₁ ⟨⟨c, 𝒜.gr_mem _ c hc⟩, hc⟩
  set x₂ := ι₂ ⟨⟨c, 𝒜.gr_mem _ c hc⟩, hc⟩
  set y₁ : F := Pt₁ ω ⟨c, 𝒜.gr_mem _ c hc⟩
  set y₂ : F := Pt₂ ω ⟨c, 𝒜.gr_mem _ c hc⟩
  change ‖y₂ - y₁‖ < 1 at c₀
  change ‖y₁ - ω x₁‖ ≤ θ₁ at c₁
  change ‖y₂ - ω x₂‖ ≤ θ₂ at c₂
  change ‖y₂ - y₁‖ ≤ _
  have hx : x₁ = x₂ := by
    by_contra hne
    obtain ⟨w, hw⟩ := hg.1.mul_inv_cancel (sub_ne_zero.2 hne)
    have h1 : (ω x₁ - ω x₂) * ω w = 1 := by
      have := congrArg ω (congrArg Subtype.val hw)
      simpa using this
    have h2 : ‖ω x₁ - ω x₂‖ < 1 := by
      have e : ω x₁ - ω x₂ = ((y₂ - ω x₂) + -(y₂ - y₁)) + -(y₁ - ω x₁) := by ring
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
        ((IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (c₂.trans_lt hθ₂) ?_)) ?_) <;> rw [norm_neg]
      · exact c₀
      · exact c₁.trans_lt hθ₁
    have h3 := congrArg norm h1
    rw [norm_mul, norm_one] at h3
    exact absurd h3 (mul_lt_one_of_nonneg_of_lt_one_left (norm_nonneg _) h2 (hadm.1 _)).ne
  have e : y₂ - y₁ = (y₂ - ω x₂) + -(y₁ - ω x₁) := by rw [hx]; ring
  rw [e]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le_max c₂ (by rwa [norm_neg]))
end
end Desingularization.LogResolution.PushedBall.InverseLettersLiftToTower
