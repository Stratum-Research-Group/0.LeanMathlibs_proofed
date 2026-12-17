import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FieldRangeRestrict
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1}

structure PushedEmbeddingData (X : ChartTower p K a FF ℓA) (L : IntermediateField k Ω) where
  Y : PushedEmbedding X
  τ : Fin X.e → Ω
  Q₀ : K →ₐ[k] Ω
  hs' : ∀ i, Y.s' i = Y.u * τ i
  hτc : IsGaussTuple (normValuation Ω) L.val (Fin.append τ Y.c) (Fin.append (fun _ => Y.ru⁻¹) 1)
  hQ₀ : ∀ b : chartSubring X.C₃, Q₀ (b : K) = X.T₄ (evalPoint (restrictPoint K.val (chartSubring X.C₄)) (fun i => ((X.ν₄ : K) : Ω) * τ i)) b
  pushedEmbedding_restrict_eq : ∀ x : K, Y.Q (IntermediateField.inclusion le_sup_left x) = Q₀ x
  hu : IsGaussTuple (normValuation Ω) (L ⊔ adjoin k (range (Fin.append τ Y.c)) ⊔ Q₀.fieldRange).val ![Y.u] ![Y.ru]
  hLa : adjoinParams K a ≤ L
  hgauss : IsGaussTuple (normValuation Ω) L.val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1)

theorem fourthScale_ne_zero (X : ChartTower p K a FF ℓA) : ((X.ν₄ : K) : Ω) ≠ 0 := by
  obtain ⟨γ, hγ, e, -, he, α, hα⟩ := X.h₄.mono
  rw [hα]
  refine mul_ne_zero (mul_ne_zero ((map_ne_zero _).2 hγ) (fun h0 => by rw [h0, map_zero] at he; exact zero_ne_one he)) ?_
  exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (X.C₄.valIndep.1 i)

theorem isAdmissibleBase_of_isLargeExtension (hB : IsLargeExtension k Ω) : HenselianValuations.IsAdmissibleBase k Ω (normValuation Ω) := Or.inr hB.ground

theorem nonempty_pushedEmbeddingData [CompleteSpace Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) (hT : HenselianIsRestrictedPowerSeries.{u})
    (hG : GaussNormOfRestrictedSeries.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (X : ChartTower p K a FF ℓA) (hK : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K))
    (M : IntermediateField k Ω) (hM : Algebra.trdeg k M < Cardinal.aleph0) : Nonempty (PushedEmbeddingData X (M ⊔ adjoinParams K a)) := by
  have hw := isAdmissibleBase_of_isLargeExtension hB
  obtain ⟨ru, hru0, hru1, hρ, hind⟩ := exists_radius_pow_ne_nnnorm hw hK hB.ground.2.2 X.ρ_gt
  have hLfin : Algebra.trdeg k (M ⊔ adjoinParams K a : IntermediateField k Ω) < Cardinal.aleph0 :=
    trdeg_sup_finite_of_fg M (adjoinParams K a) hM (fg_sup (essFiniteType_iff.1 hK.1) (fg_adjoin_of_finite (finite_range a)))
  obtain ⟨tc, htc⟩ := hB.gauss (M ⊔ adjoinParams K a) hLfin (X.e + X.e) (Fin.append (fun _ => ru⁻¹) 1)
    (fun i => Fin.addCases (fun _ => by simp [hru0]) (fun j => by rw [Fin.append_right]; simp) i)
  set τ : Fin X.e → Ω := fun i => tc (Fin.castAdd X.e i) with hτdef
  set c : Fin X.e → Ω := fun i => tc (Fin.natAdd X.e i) with hcdef
  have htc' : Fin.append τ c = tc := Fin.append_castAdd_natAdd
  rw [← htc'] at htc
  have hKL : K ≤ M ⊔ adjoinParams K a := le_sup_left.trans le_sup_right
  have hτG : IsGaussTuple (normValuation Ω) K.val τ (fun _ => ru⁻¹) := by
    have h1 := isGaussTuple_comp_of_injective htc (Fin.castAdd_injective X.e X.e)
    have e1 : (Fin.append τ c ∘ Fin.castAdd X.e) = τ := by funext i; simp
    have e2 : (Fin.append (fun _ : Fin X.e => ru⁻¹) (1 : Fin X.e → ℝ≥0) ∘ Fin.castAdd X.e) = fun _ : Fin X.e => ru⁻¹ := by
      funext i; simp
    rw [e1, e2] at h1
    exact isGaussTuple_of_le hKL h1
  have hν0 := fourthScale_ne_zero X
  have hσG : IsGaussTuple (normValuation Ω) K.val (fun i => ((X.ν₄ : K) : Ω) * τ i) (fun _ => ru⁻¹ * ‖((X.ν₄ : K) : Ω)‖₊) := by
    have := isGaussTuple_mul_of_isGaussTuple hτG (fun _ => (X.ν₄ : K))
    simpa [mul_comm] using this
  have hr0 : 0 < ru⁻¹ * ‖((X.ν₄ : K) : Ω)‖₊ := mul_pos (inv_pos.2 hru0) (nnnorm_pos.2 hν0)
  have hr1 : ru⁻¹ * ‖((X.ν₄ : K) : Ω)‖₊ ≤ 1 := by
    have h1 := X.ν_le.2.2
    have hρ0 : 0 < X.ρ := zero_lt_one.trans X.ρ_gt
    have h2 : ‖((X.ν₄ : K) : Ω)‖₊ < ru := by
      have : X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ < X.ρ * ru := h1.trans_lt hρ
      exact (mul_lt_mul_iff_right₀ hρ0).1 this
    calc ru⁻¹ * ‖((X.ν₄ : K) : Ω)‖₊ ≤ ru⁻¹ * ru := by gcongr
      _ = 1 := inv_mul_cancel₀ hru0.ne'
  have hσ1 : ∀ i, ‖((X.ν₄ : K) : Ω) * τ i‖ ≤ 1 := fun i => by
    rw [(norm_le_norm_eval₂_of_isGaussTuple hσG).1 i]; exact_mod_cast hr1
  have hinj := fourthExtension_evalPoint_injective hT hG hL X hr0 hr1 hσG
  obtain ⟨Q₀, hQ₀⟩ := exists_algHom_eq_fourthExtension_of_injective X hσ1 hinj
  have hL'fin : Algebra.trdeg k ((M ⊔ adjoinParams K a) ⊔ adjoin k (range (Fin.append τ c)) ⊔ Q₀.fieldRange :
      IntermediateField k Ω) < Cardinal.aleph0 := by
    have e : (M ⊔ adjoinParams K a) ⊔ adjoin k (range (Fin.append τ c)) ⊔ Q₀.fieldRange =
        M ⊔ (adjoinParams K a ⊔ adjoin k (range (Fin.append τ c)) ⊔ Q₀.fieldRange) := by simp only [sup_assoc]
    rw [e]
    exact trdeg_sup_finite_of_fg M _ hM (fg_sup (fg_sup (fg_sup (essFiniteType_iff.1 hK.1)
      (fg_adjoin_of_finite (finite_range a))) (fg_adjoin_of_finite (finite_range _))) (fieldRange_fg_of_essFiniteType Q₀ hK.1))
  obtain ⟨uu, huu⟩ := hB.gauss _ hL'fin 1 ![ru] (fun i => by fin_cases i; simp [hru0])
  have huu' : uu = ![uu 0] := by funext i; fin_cases i; rfl
  rw [huu'] at huu
  set u := uu 0 with hudef
  have hun : ‖u‖ = ru := by have := (norm_le_norm_eval₂_of_isGaussTuple huu).1 0; simpa using this
  have hu0 : u ≠ 0 := fun h => by
    rw [h, norm_zero] at hun; exact hru0.ne' (by exact_mod_cast hun.symm)
  have hrpos : ∀ i : Fin 1, 0 < (![ru] : Fin 1 → ℝ≥0) i := fun i => by fin_cases i; simpa using hru0
  have hgauss := isGaussTuple_append_mul_of_isGaussTuple hru0 htc le_sup_left huu
  have h1 : Function.Injective (eval₂Hom (K.val : K →+* Ω) ![u]) :=
    eval₂Hom_injective_of_isGaussTuple (isGaussTuple_of_le (hKL.trans (le_sup_left.trans le_sup_left)) huu) hrpos
  have h2 := eval₂Hom_injective_of_isGaussTuple_fieldRange Q₀ (isGaussTuple_of_le le_sup_right huu) hrpos
  obtain ⟨Q, hQK, hQX⟩ := exists_algHom_adjoinParams_extend Q₀ h1 h2
  have hQu : ∀ f : adjoinParams K ![u], (f : Ω) = u → Q f = u := by
    intro f hf
    have : f = ⟨(![u] : Fin 1 → Ω) 0, mem_adjoinParams K ![u] 0⟩ := Subtype.ext (by simpa using hf)
    rw [this, hQX 0]; simp
  have hQeq : ∀ (b : chartSubring X.C₃) (f : adjoinParams K ![u]), (f : Ω) = ((b : K) : Ω) →
      Q f = X.T₄ (evalPoint (restrictPoint K.val (chartSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * ((u * τ i) / u)) b := by
    intro b f hf
    have : f = IntermediateField.inclusion le_sup_left (b : K) := Subtype.ext hf
    rw [this, hQK, hQ₀]
    have e : (fun i => ((X.ν₄ : K) : Ω) * ((u * τ i) / u)) = fun i => ((X.ν₄ : K) : Ω) * τ i := by
      funext i; rw [mul_div_cancel_left₀ _ hu0]
    rw [e]
  exact ⟨
    { Y :=
        { u := u
          ru := ru
          s' := fun i => u * τ i
          c := c
          ru_pos := hru0
          ru_lt := hru1
          ru_gt := hρ
          indep := hind
          gauss := isGaussTuple_of_le le_sup_right hgauss
          Q := Q
          Q_u := hQu
          Q_eq := hQeq }
      τ := τ
      Q₀ := Q₀
      hs' := fun i => rfl
      hτc := htc
      hQ₀ := hQ₀
      pushedEmbedding_restrict_eq := hQK
      hu := huu
      hLa := le_sup_right
      hgauss := hgauss }⟩

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
