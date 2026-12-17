import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.EquivariantFamilies.SecondChartRingHom
import Desingularization.SemistableReduction.StableCharts.PolynomialPointOverSecondChart
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.EquivariantActions.AdmissiblePointsNear
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.TowerExtensions Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization Desingularization.SemistableReduction.FormalFlows.TowerExtensions.Specialization.GenericBallPoints Desingularization.SemistableReduction.FormalFlows.TowerExtensions.GenericShiftDynamics Desingularization.SemistableReduction.FormalFlows.TowerExtensions.CompatibleAutomorphisms
open Desingularization.SemistableReduction.EquivariantActions.HenselianRepresentation Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall Desingularization.SemistableReduction.EquivariantActions.UnitNormMap

noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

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

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem exists_subalgebra_isAdmissible_points_near [CompleteSpace Ω] [IsAlgClosed Ω] [Desingularization.PerfectBaseField k] (hB : LargeField k Ω) (Z : LaterGaussExtension Y)
    (c : Fin X.e → Ω) (π₁ π₁' : productChartRing Z.R₁ a →ₐ[k] Ω) (hπ₁ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π₁)
    (hπ₁' : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π₁') (hInUnitBall : InUnitBallOf Z.R₁.x π₁ π₁')
    (hd0 : ∀ i, ‖parameterValues Y c i‖ ≤ 1) (v : Fin (N + X.e) → Ω) (hv : ∀ i, ‖v i‖ ≤ 1) (hvd : ∀ i, ‖v i - parameterValues Y c i‖ < 1)
    (hvR : ∀ i, parameterAndGaussVariables Z i ∈ Z.R₁.R) (Dq Zs : Finset Ω)
    (hId : ∀ σ : chartSupTranslations Z →ₐ[k] Ω, (∀ (f : chartSupTranslations Z) (f' : productChartRing Z.R₁ a), (f : Ω) ∈ Z.R₁.R → (f : Ω) = f' → σ f = π₁ f') →
      (∀ i (f : chartSupTranslations Z), (f : Ω) = Fin.append a Y.c i → σ f = parameterValues Y c i) → ∀ f : chartSupTranslations Z, (f : Ω) ∈ Dq → ‖σ f‖ = 1)
    (hsp : ∀ σ₀ : chartSupTranslations Z →ₐ[k] Ω, (∀ f : chartSupTranslations Z, (f : Ω) ∈ Dq → ‖σ₀ f‖ = 1) →
        (∀ q : chartSupTranslations Z, ‖(q : Ω)‖ < 1 → ‖σ₀ q‖ < 1) →
        ∀ z ∈ Zs, ∃ (F : (localizationAtUnitNorm (chartSupTranslations Z) σ₀ →+* Ω) → Ω) (z₀ : Ω) (hz₀ : z₀ ∈ localizationAtUnitNorm (chartSupTranslations Z) σ₀),
          Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (idealNormLtOne (localizationAtUnitNorm (chartSupTranslations Z) σ₀)) F ⟨z₀, hz₀⟩ ∧ F ((localizationAtUnitNorm (chartSupTranslations Z) σ₀).val : _ →+* Ω) = z ∧ ‖z - z₀‖ < 1 ∧
          (‖z₀‖ = 1 → z₀⁻¹ ∈ localizationAtUnitNorm (chartSupTranslations Z) σ₀)) :
    ∃ (A : Subalgebra k Ω) (ψ₀ ψ : A →ₐ[k] Ω), (∀ f ∈ A, ‖f‖ ≤ 1) ∧ IsIntegrallyClosed A ∧ ContainsPushedGenerators Y A ∧
      Z.R₁.R ≤ A ∧ (∀ i, Fin.append a Y.c i ∈ A) ∧
      Desingularization.HenselianFunctions.IsAdmissible (idealNormLtOne A) (ψ₀ : A →+* Ω) ∧ Desingularization.HenselianFunctions.IsAdmissible (idealNormLtOne A) (ψ : A →+* Ω) ∧ (∀ f, ‖ψ f - ψ₀ f‖ < 1) ∧
      (∀ (f : A) (f₁ : productChartRing Z.R₁ a), (f : Ω) = f₁ → (f : Ω) ∈ Z.R₁.R → ψ₀ f = π₁ f₁) ∧
      (∀ (f : A) (f₁ : productChartRing Z.R₁ a), (f : Ω) = f₁ → (f : Ω) ∈ Z.R₁.R → ψ f = π₁' f₁) ∧
      (∀ i (f : A), (f : Ω) = Fin.append a Y.c i → ψ₀ f = parameterValues Y c i) ∧
      (∀ i (f : A), (f : Ω) = Fin.append a Y.c i → ψ f = v i) ∧
      ∀ z ∈ Zs, ∃ (F : (A →+* Ω) → Ω) (z₀ : Ω) (hz₀ : z₀ ∈ A),
        Desingularization.HenselianFunctions.IsHenselianFunctionWithResidue (idealNormLtOne A) F ⟨z₀, hz₀⟩ ∧ F (A.val : A →+* Ω) = z ∧ ‖z - z₀‖ < 1 ∧ (‖z₀‖ = 1 → z₀⁻¹ ∈ A) := by
  have : IsIntegrallyClosed (chartSupTranslations Z) := isIntegrallyClosed_chartSupTranslations hB
  obtain ⟨P₀, hP₀⟩ : ∃ P₀ : Z.R₁.R →ₐ[k] Ω, P₀ = π₁.comp (Subalgebra.inclusion (MonomialElements.localRing_le_productChartRing Z.R₁ a)) :=
    ⟨_, rfl⟩
  obtain ⟨P', hP'⟩ : ∃ P' : Z.R₁.R →ₐ[k] Ω, P' = π₁'.comp (Subalgebra.inclusion (MonomialElements.localRing_le_productChartRing Z.R₁ a)) :=
    ⟨_, rfl⟩
  have hP₀s : ∀ f : Z.R₁.R, ‖P₀ f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖P₀ f‖ < 1) := fun f => by
    rw [hP₀]; exact hπ₁.1 _
  have hP's : ∀ f : Z.R₁.R, ‖P' f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖P' f‖ < 1) := fun f => by
    rw [hP']; exact hπ₁'.1 _
  obtain ⟨σ₀, hσ₀⟩ : ∃ σ₀ : chartSupTranslations Z →ₐ[k] Ω, σ₀ = pointOnChartSup Z P₀ (parameterValues Y c) := ⟨_, rfl⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : chartSupTranslations Z →ₐ[k] Ω, σ = pointOnChartSup Z P' v := ⟨_, rfl⟩
  have hσ₀s : ∀ f : chartSupTranslations Z, ‖σ₀ f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖σ₀ f‖ < 1) := fun f => by
    rw [hσ₀]; exact norm_pointOnChartSup_le_one_and_lt_one P₀ hP₀s (parameterValues Y c) hd0 f
  have hσs : ∀ f : chartSupTranslations Z, ‖σ f‖ ≤ 1 ∧ (‖(f : Ω)‖ < 1 → ‖σ f‖ < 1) := fun f => by
    rw [hσ]; exact norm_pointOnChartSup_le_one_and_lt_one P' hP's v hv f
  have hclose : ∀ f, ‖σ f - σ₀ f‖ < 1 := fun f => by
    rw [hσ, hσ₀]
    refine norm_pointOnChartSup_sub_lt_one P' P₀ (fun f => (hP₀s f).1) (fun f => ?_) v (parameterValues Y c) hv hd0 hvd f
    rw [hP', hP₀]; exact hInUnitBall.1 _
  have hσR₀ : ∀ (f : chartSupTranslations Z) (f' : productChartRing Z.R₁ a), (f : Ω) ∈ Z.R₁.R → (f : Ω) = f' → σ₀ f = π₁ f' := by
    intro f f' hf e
    rw [hσ₀, pointOnChartSup_of_mem_chart P₀ _ f hf, hP₀]
    show π₁ _ = π₁ f'
    congr 1; exact Subtype.ext e
  have hσR : ∀ (f : chartSupTranslations Z) (f' : productChartRing Z.R₁ a), (f : Ω) ∈ Z.R₁.R → (f : Ω) = f' → σ f = π₁' f' := by
    intro f f' hf e
    rw [hσ, pointOnChartSup_of_mem_chart P' _ f hf, hP']
    show π₁' _ = π₁' f'
    congr 1; exact Subtype.ext e
  have hσd₀ : ∀ i (f : chartSupTranslations Z), (f : Ω) = Fin.append a Y.c i → σ₀ f = parameterValues Y c i := fun i f hf => by
    rw [hσ₀]; exact pointOnChartSup_of_eq_append P₀ _ i f hf
  have hσd : ∀ i (f : chartSupTranslations Z), (f : Ω) = Fin.append a Y.c i → σ f = v i := fun i f hf => by
    rw [hσ]; exact pointOnChartSup_of_eq_append P' _ i f hf
  have hDq := hId σ₀ hσR₀ hσd₀
  have hsm₀ : ∀ q : chartSupTranslations Z, ‖(q : Ω)‖ < 1 → ‖σ₀ q‖ < 1 := fun q h => (hσ₀s q).2 h
  have hu : ∀ q : chartSupTranslations Z, ‖σ₀ q‖ = 1 → ‖σ q‖ = 1 := fun q h => norm_eq_one_of_norm_sub_lt_one h (hclose q)
  have hne : ∀ {x : Ω}, ‖x‖ = 1 → x ≠ 0 := fun h e => by rw [e, norm_zero] at h; exact zero_ne_one h
  obtain ⟨ψ₀, hψ₀⟩ := exists_extension_localizationAtUnitNorm (σ₀ := σ₀) σ₀ (fun q h => hne h)
  obtain ⟨ψ, hψ⟩ := exists_extension_localizationAtUnitNorm (σ₀ := σ₀) σ (fun q h => hne (hu q h))
  have hle : ∀ q : chartSupTranslations Z, ‖(q : Ω)‖ ≤ 1 := fun q => chartSupTranslations_norm_le_one q
  obtain ⟨-, hAdm₀⟩ := localizationAtUnitNorm_norm_le_one_and_isAdmissible hle hsm₀ σ₀ (fun q => (hσ₀s q).1) hsm₀ (fun q h => h) ψ₀ hψ₀
  obtain ⟨-, hAdm⟩ := localizationAtUnitNorm_norm_le_one_and_isAdmissible hle hsm₀ σ (fun q => (hσs q).1) (fun q h => (hσs q).2 h) hu ψ hψ
  have hR1 : ∀ f ∈ Z.R₁.R, f ∈ localizationAtUnitNorm (chartSupTranslations Z) σ₀ := fun f hf => le_localizationAtUnitNorm (chart_localRing_le_chartSupTranslations Z hf)
  refine ⟨localizationAtUnitNorm (chartSupTranslations Z) σ₀, ψ₀, ψ, norm_le_one_of_mem_localizationAtUnitNorm σ₀ hsm₀, isIntegrallyClosed_localizationAtUnitNorm, ⟨fun r => hR1 _ (secondChartRingHom_mem_chart Z r),
    hR1 _ (secondNormalizer_div_parameter_mem_chart Z), fun i => le_localizationAtUnitNorm (by simpa using append_mem_chartSupTranslations Z (Fin.natAdd N i))⟩, hR1,
    fun i => le_localizationAtUnitNorm (append_mem_chartSupTranslations Z i), hAdm₀, hAdm, ?_, ?_, ?_, ?_, ?_, fun z hz => hsp σ₀ hDq hsm₀ z hz⟩
  · intro f
    obtain ⟨p, q, hq, e⟩ := (mem_localizationAtUnitNorm (σ₀ := σ₀)).1 f.2
    rw [hψ p q f hq e, hψ₀ p q f hq e]
    exact norm_div_sub_div_lt_one (hclose p) (hclose q) (hσ₀s p).1 hq (hu q hq)
  · intro f f₁ e hf
    rw [hψ₀ ⟨f, chart_localRing_le_chartSupTranslations Z hf⟩ 1 f (norm_apply_one σ₀) (by simp), map_one, div_one]
    exact hσR₀ _ f₁ hf e
  · intro f f₁ e hf
    rw [hψ ⟨f, chart_localRing_le_chartSupTranslations Z hf⟩ 1 f (norm_apply_one σ₀) (by simp), map_one, div_one]
    exact hσR _ f₁ hf e
  · intro i f e
    have hm : (f : Ω) ∈ chartSupTranslations Z := by rw [e]; exact append_mem_chartSupTranslations Z i
    rw [hψ₀ ⟨f, hm⟩ 1 f (norm_apply_one σ₀) (by simp), map_one, div_one]
    exact hσd₀ i _ e
  · intro i f e
    have hm : (f : Ω) ∈ chartSupTranslations Z := by rw [e]; exact append_mem_chartSupTranslations Z i
    rw [hψ ⟨f, hm⟩ 1 f (norm_apply_one σ₀) (by simp), map_one, div_one]
    exact hσd i _ e

end
end Desingularization.SemistableReduction.EquivariantActions.AdmissiblePointsNear
