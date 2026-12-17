import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.HahnFieldEmbeddings.LetterMoveSecondPointMap
import Desingularization.LogResolution.StableChartRefinement.EvalPointHom
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.AdditiveWords.NearAdmissibleLocalization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization Desingularization.LogResolution.PushedBall.ChartDynamics.Specialization.BallPoints Desingularization.LogResolution.PushedBall.ChartDynamics.GaussStableDynamics Desingularization.LogResolution.PushedBall.ChartDynamics.CompatibleAutomorphisms
open Desingularization.LogResolution.AdditiveWords.IdentityPrinciple Desingularization.LogResolution.AdditiveWords.LocalizationAtNormOne Desingularization.LogResolution.AdditiveWords.NormOneApply

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω} [Desingularization.LogResolution.IsPerfectPrimeField k]

theorem norm_eq_one_of_norm_sub_lt_one {x y : Ω} (hy : ‖y‖ = 1) (h : ‖x - y‖ < 1) : ‖x‖ = 1 := by
  have e : x = (x - y) + y := by ring
  rw [e, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (h.trans_eq hy.symm).ne, hy]
  exact max_eq_right h.le

theorem norm_div_sub_div_lt_one {s s₀ t t₀ : Ω} (hs : ‖s - s₀‖ < 1) (ht : ‖t - t₀‖ < 1) (hs₀ : ‖s₀‖ ≤ 1)
    (ht₀ : ‖t₀‖ = 1) (ht1 : ‖t‖ = 1) : ‖s / t - s₀ / t₀‖ < 1 := by
  have ht0 : t ≠ 0 := fun h => by rw [h, norm_zero] at ht1; exact zero_ne_one ht1
  have ht₀0 : t₀ ≠ 0 := fun h => by rw [h, norm_zero] at ht₀; exact zero_ne_one ht₀
  have e : s / t - s₀ / t₀ = ((s - s₀) * t₀ + s₀ * (t₀ - t)) / (t * t₀) := by
    rw [div_sub_div _ _ ht0 ht₀0]; congr 1; ring
  rw [e, norm_div, norm_mul, ht1, ht₀, mul_one, div_one]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt ?_ ?_)
  · rw [norm_mul, ht₀, mul_one]; exact hs
  · rw [norm_mul]
    calc ‖s₀‖ * ‖t₀ - t‖ ≤ 1 * ‖t₀ - t‖ := mul_le_mul_of_nonneg_right hs₀ (norm_nonneg _)
      _ < 1 := by rw [one_mul, norm_sub_rev]; exact ht

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem exists_localization_with_near_admissible_points [CompleteSpace Ω] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (c : Fin X.e → Ω) (π₁ π₁' : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ₁ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π₁)
    (hπ₁' : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π₁') (hInUnitBall : IsInUnitBallOf Z.R₁.x π₁ π₁')
    (hd0 : ∀ i, ‖arrowParameterValues Y c i‖ ≤ 1) (v : Fin (N + X.e) → Ω) (hv : ∀ i, ‖v i‖ ≤ 1) (hvd : ∀ i, ‖v i - arrowParameterValues Y c i‖ < 1)
    (hvR : ∀ i, allGaussVars Z i ∈ Z.R₁.R) (Dq Zs : Finset Ω)
    (hId : ∀ σ : chartSupAdjoinParams Z →ₐ[k] Ω, (∀ (f : chartSupAdjoinParams Z) (f' : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) ∈ Z.R₁.R → (f : Ω) = f' → σ f = π₁ f') →
      (∀ i (f : chartSupAdjoinParams Z), (f : Ω) = Fin.append a Y.c i → σ f = arrowParameterValues Y c i) → ∀ f : chartSupAdjoinParams Z, (f : Ω) ∈ Dq → ‖σ f‖ = 1)
    (hsp : ∀ σ₀ : chartSupAdjoinParams Z →ₐ[k] Ω, (∀ f : chartSupAdjoinParams Z, (f : Ω) ∈ Dq → ‖σ₀ f‖ = 1) →
        (∀ q : chartSupAdjoinParams Z, ‖(q : Ω)‖ < 1 → ‖σ₀ q‖ < 1) →
        ∀ z ∈ Zs, ∃ (F : (localizationAtNormOne (chartSupAdjoinParams Z) σ₀ →+* Ω) → Ω) (z₀ : Ω) (hz₀ : z₀ ∈ localizationAtNormOne (chartSupAdjoinParams Z) σ₀),
          IsPresentedFunctionWithResidue (PushedBall.groundSubalgebra Y.pushedGround (localizationAtNormOne (chartSupAdjoinParams Z) σ₀)) (normLtOneIdeal (localizationAtNormOne (chartSupAdjoinParams Z) σ₀)) F ⟨z₀, hz₀⟩ ∧ F ((localizationAtNormOne (chartSupAdjoinParams Z) σ₀).val : _ →+* Ω) = z ∧ ‖z - z₀‖ < 1 ∧
          (‖z₀‖ = 1 → z₀⁻¹ ∈ localizationAtNormOne (chartSupAdjoinParams Z) σ₀)) :
    ∃ (A : Subalgebra k Ω) (ψ₀ ψ : A →ₐ[k] Ω), (∀ f ∈ A, ‖f‖ ≤ 1) ∧ HasIdentityPrinciple Y.pushedGround A ∧ ContainsChartGenerators Y A ∧
      Z.R₁.R ≤ A ∧ (∀ i, Fin.append a Y.c i ∈ A) ∧
      Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal A) (ψ₀ : A →+* Ω) ∧ Desingularization.HenselianFunctions.IsAdmissible (normLtOneIdeal A) (ψ : A →+* Ω) ∧ (∀ f, ‖ψ f - ψ₀ f‖ < 1) ∧
      (∀ (f : A) (f₁ : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = f₁ → (f : Ω) ∈ Z.R₁.R → ψ₀ f = π₁ f₁) ∧
      (∀ (f : A) (f₁ : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) = f₁ → (f : Ω) ∈ Z.R₁.R → ψ f = π₁' f₁) ∧
      (∀ i (f : A), (f : Ω) = Fin.append a Y.c i → ψ₀ f = arrowParameterValues Y c i) ∧
      (∀ i (f : A), (f : Ω) = Fin.append a Y.c i → ψ f = v i) ∧
      ∀ z ∈ Zs, ∃ (F : (A →+* Ω) → Ω) (z₀ : Ω) (hz₀ : z₀ ∈ A),
        IsPresentedFunctionWithResidue (PushedBall.groundSubalgebra Y.pushedGround A) (normLtOneIdeal A) F ⟨z₀, hz₀⟩ ∧ F (A.val : A →+* Ω) = z ∧ ‖z - z₀‖ < 1 ∧ (‖z₀‖ = 1 → z₀⁻¹ ∈ A) := by
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : Z.R₁.R →ₐ[k] Ω, P₀ = π₁.comp (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin Z.R₁ a)) :=
    ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : Z.R₁.R →ₐ[k] Ω, P' = π₁'.comp (Subalgebra.inclusion (MonomialElements.centerRing_le_centerSubalgebraAdjoin Z.R₁ a)) :=
    ⟨_, rfl⟩
  have hP₀s : ∀ f : Z.R₁.R, ‖P₀ f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖P₀ f‖ < 1) := fun f => by
    rw [hP₀]; exact hπ₁.1 _
  have hP's : ∀ f : Z.R₁.R, ‖P' f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖P' f‖ < 1) := fun f => by
    rw [hP']; exact hπ₁'.1 _
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : chartSupAdjoinParams Z →ₐ[k] Ω, σ₀ = pointOnChartSup Z P₀ (arrowParameterValues Y c) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : chartSupAdjoinParams Z →ₐ[k] Ω, σ = pointOnChartSup Z P' v := ⟨_, rfl⟩
  have hσ₀s : ∀ f : chartSupAdjoinParams Z, ‖σ₀ f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖σ₀ f‖ < 1) := fun f => by
    rw [hσ₀]; exact norm_pointOnChartSup_le_one_and_lt_one P₀ hP₀s (arrowParameterValues Y c) hd0 f
  have hσs : ∀ f : chartSupAdjoinParams Z, ‖σ f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖σ f‖ < 1) := fun f => by
    rw [hσ]; exact norm_pointOnChartSup_le_one_and_lt_one P' hP's v hv f
  have hclose : ∀ f, ‖σ f - σ₀ f‖ < 1 := fun f => by
    rw [hσ, hσ₀]
    refine norm_sub_pointOnChartSup_lt_one P' P₀ (fun f => (hP₀s f).1) (fun f => ?_) v (arrowParameterValues Y c) hv hd0 hvd f
    rw [hP', hP₀]; exact LocalHenselizationNorms.norm_sub_lt_one_of_isInUnitBallOf hInUnitBall _
  have hσR₀ : ∀ (f : chartSupAdjoinParams Z) (f' : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) ∈ Z.R₁.R → (f : Ω) = f' → σ₀ f = π₁ f' := by
    intro f f' hf e
    rw [hσ₀, pointOnChartSup_apply_of_mem_chart P₀ _ f hf, hP₀]
    show π₁ _ = π₁ f'
    congr 1; exact Subtype.ext e
  have hσR : ∀ (f : chartSupAdjoinParams Z) (f' : centerSubalgebraSupAdjoin Z.R₁ a), (f : Ω) ∈ Z.R₁.R → (f : Ω) = f' → σ f = π₁' f' := by
    intro f f' hf e
    rw [hσ, pointOnChartSup_apply_of_mem_chart P' _ f hf, hP']
    show π₁' _ = π₁' f'
    congr 1; exact Subtype.ext e
  have hσd₀ : ∀ i (f : chartSupAdjoinParams Z), (f : Ω) = Fin.append a Y.c i → σ₀ f = arrowParameterValues Y c i := fun i f hf => by
    rw [hσ₀]; exact pointOnChartSup_apply_param P₀ _ i f hf
  have hσd : ∀ i (f : chartSupAdjoinParams Z), (f : Ω) = Fin.append a Y.c i → σ f = v i := fun i f hf => by
    rw [hσ]; exact pointOnChartSup_apply_param P' _ i f hf
  have hDq := hId σ₀ hσR₀ hσd₀
  have hsm₀ : ∀ q : chartSupAdjoinParams Z, ‖(q : Ω)‖ < 1 → ‖σ₀ q‖ < 1 := fun q h => (hσ₀s q).2 h
  have hu : ∀ q : chartSupAdjoinParams Z, ‖σ₀ q‖ = 1 → ‖σ q‖ = 1 := fun q h => norm_eq_one_of_norm_sub_lt_one h (hclose q)
  have hne : ∀ {x : Ω}, ‖x‖ = 1 → x ≠ 0 := fun h e => by rw [e, norm_zero] at h; exact zero_ne_one h
  obtain ⟨ψ₀, hψ₀⟩ := exists_extend_localizationAtNormOne (σ₀ := σ₀) σ₀ (fun q h => hne h)
  obtain ⟨ψ, hψ⟩ := exists_extend_localizationAtNormOne (σ₀ := σ₀) σ (fun q h => hne (hu q h))
  have hle : ∀ q : chartSupAdjoinParams Z, ‖(q : Ω)‖ ≤ 1 := fun q => norm_le_one_of_mem_chartSupAdjoinParams q
  obtain ⟨-, hAdm₀⟩ := extension_norm_le_one_and_isAdmissible hle hsm₀ σ₀ (fun q => (hσ₀s q).1) hsm₀ (fun q h => h) ψ₀ hψ₀
  obtain ⟨-, hAdm⟩ := extension_norm_le_one_and_isAdmissible hle hsm₀ σ (fun q => (hσs q).1) (fun q h => (hσs q).2 h) hu ψ hψ
  have hR1 : ∀ f ∈ Z.R₁.R, f ∈ localizationAtNormOne (chartSupAdjoinParams Z) σ₀ := fun f hf => le_localizationAtNormOne (chart_le_chartSupAdjoinParams Z hf)
  refine ⟨localizationAtNormOne (chartSupAdjoinParams Z) σ₀, ψ₀, ψ, norm_le_one_of_mem_localizationAtNormOne σ₀ hsm₀, hasIdentityPrinciple_localizationAtNormOne σ₀ (norm_le_one_of_mem_localizationAtNormOne σ₀ hsm₀), ⟨fun r => hR1 _ (secondChartRingHom_mem_chart Z r),
    hR1 _ (secondChartRingHom_secondScale_div_mem_chart Z), fun i => le_localizationAtNormOne (by simpa using append_mem_chartSupAdjoinParams Z (Fin.natAdd N i))⟩, hR1,
    fun i => le_localizationAtNormOne (append_mem_chartSupAdjoinParams Z i), hAdm₀, hAdm, ?_, ?_, ?_, ?_, ?_, fun z hz => hsp σ₀ hDq hsm₀ z hz⟩
  · intro f
    obtain ⟨p, q, hq, e⟩ := (mem_localizationAtNormOne (σ₀ := σ₀)).1 f.2
    rw [hψ p q f hq e, hψ₀ p q f hq e]
    exact norm_div_sub_div_lt_one (hclose p) (hclose q) (hσ₀s p).1 hq (hu q hq)
  · intro f f₁ e hf
    rw [hψ₀ ⟨f, chart_le_chartSupAdjoinParams Z hf⟩ 1 f (norm_apply_one σ₀) (by simp), map_one, div_one]
    exact hσR₀ _ f₁ hf e
  · intro f f₁ e hf
    rw [hψ ⟨f, chart_le_chartSupAdjoinParams Z hf⟩ 1 f (norm_apply_one σ₀) (by simp), map_one, div_one]
    exact hσR _ f₁ hf e
  · intro i f e
    have hm : (f : Ω) ∈ chartSupAdjoinParams Z := by rw [e]; exact append_mem_chartSupAdjoinParams Z i
    rw [hψ₀ ⟨f, hm⟩ 1 f (norm_apply_one σ₀) (by simp), map_one, div_one]
    exact hσd₀ i _ e
  · intro i f e
    have hm : (f : Ω) ∈ chartSupAdjoinParams Z := by rw [e]; exact append_mem_chartSupAdjoinParams Z i
    rw [hψ ⟨f, hm⟩ 1 f (norm_apply_one σ₀) (by simp), map_one, div_one]
    exact hσd i _ e

end
end Desingularization.LogResolution.AdditiveWords.NearAdmissibleLocalization
