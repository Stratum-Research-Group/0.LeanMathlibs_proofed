import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.FieldRangeEquiv
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1}

structure PushedPointData (X : ChartTower p K a FF ℓA) (L : IntermediateField k Ω) where
  Y : PushedValuation X
  τ : Fin X.e → Ω
  Q₀ : K →ₐ[k] Ω
  hs' : ∀ i, Y.s' i = Y.u * τ i
  hτc : IsGaussTuple (normValuation Ω) L.val (Fin.append τ Y.c) (Fin.append (fun _ => Y.ru⁻¹) 1)
  hQ₀ : ∀ b : centerSubring X.C₃, Q₀ (b : K) = X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) (fun i => ((X.ν₄ : K) : Ω) * τ i)) b
  point_apply_base : ∀ x : K, Y.Q (IntermediateField.inclusion le_sup_left x) = Q₀ x
  hu : IsGaussTuple (normValuation Ω) (L ⊔ adjoin k (range (Fin.append τ Y.c)) ⊔ Q₀.fieldRange).val ![Y.u] ![Y.ru]
  hLa : adjoinTuple K a ≤ L
  hgauss : IsGaussTuple (normValuation Ω) L.val (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) (Fin.append ![Y.ru] 1)

theorem fourthScale_ne_zero (X : ChartTower p K a FF ℓA) : ((X.ν₄ : K) : Ω) ≠ 0 := by
  obtain ⟨e, -, he, α, hα⟩ := X.h₄.mono
  rw [hα]
  refine mul_ne_zero (fun h0 => by rw [h0, map_zero] at he; exact zero_ne_one he) ?_
  exact Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (X.C₄.valIndep.1 i)

theorem isTrivialOn_normValuation_of_isLargeHahnField (hB : IsLargeHahnField k Ω) : Henselization.IsTrivialOn k Ω (normValuation Ω) := fun c hc => by
  have := hB.triv c hc
  ext; simpa using this

theorem nonempty_pushedPointData_sup_adjoinTuple [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hT : PresentedFunctionTateExpansion.{u})
    (hG : RestrictedPowerSeriesGaussNorm.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (X : ChartTower p K a FF ℓA) (hK : IsValuedFunctionFieldOverGround κg K)
    (M : IntermediateField k Ω) (hM : IsSmall M) : Nonempty (PushedPointData X (M ⊔ adjoinTuple K a)) := by
  have hw := isTrivialOn_normValuation_of_isLargeHahnField hB
  obtain ⟨ru, hru0, hru1, hρ, hind⟩ := exists_radius_pow_ne_nnnorm hw hK X.ρ_gt
  have hLfin : IsSmall (M ⊔ adjoinTuple K a : IntermediateField k Ω) :=
    hM.sup (hK.1.2.adjoinTuple a)
  obtain ⟨tc, htc⟩ := hB.gauss (M ⊔ adjoinTuple K a) hLfin (X.e + X.e) (Fin.append (fun _ => ru⁻¹) 1)
    (fun i => Fin.addCases (fun _ => by simp [hru0]) (fun j => by rw [Fin.append_right]; simp) i)
  set τ : Fin X.e → Ω := fun i => tc (Fin.castAdd X.e i) with hτdef
  set c : Fin X.e → Ω := fun i => tc (Fin.natAdd X.e i) with hcdef
  have htc' : Fin.append τ c = tc := Fin.append_castAdd_natAdd
  rw [← htc'] at htc
  have hKL : K ≤ M ⊔ adjoinTuple K a := le_sup_left.trans le_sup_right
  have hτG : IsGaussTuple (normValuation Ω) K.val τ (fun _ => ru⁻¹) := by
    have h1 := isGaussTuple_comp_of_injective htc (Fin.castAdd_injective X.e X.e)
    have e1 : (Fin.append τ c ∘ Fin.castAdd X.e) = τ := by funext i; simp
    have e2 : (Fin.append (fun _ : Fin X.e => ru⁻¹) (1 : Fin X.e → ℝ≥0) ∘ Fin.castAdd X.e) = fun _ : Fin X.e => ru⁻¹ := by
      funext i; simp
    rw [e1, e2] at h1
    exact isGaussTuple_mono hKL h1
  have hν0 := fourthScale_ne_zero X
  have hσG : IsGaussTuple (normValuation Ω) K.val (fun i => ((X.ν₄ : K) : Ω) * τ i) (fun _ => ru⁻¹ * ‖((X.ν₄ : K) : Ω)‖₊) := by
    have := isGaussTuple_mul hτG (fun _ => (X.ν₄ : K))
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
    rw [(norm_eq_and_le_of_isGaussTuple hσG).1 i]; exact_mod_cast hr1
  have hinj := fourthPointMap_evalPoint_injective_of_isGaussTuple hT hG hL X hr0 hr1 hσG
  obtain ⟨Q₀, hQ₀⟩ := exists_algHom_eq_fourthPointMap_of_injective X hσ1 hinj
  have hL'fin : IsSmall ((M ⊔ adjoinTuple K a) ⊔ adjoin k (range (Fin.append τ c)) ⊔ Q₀.fieldRange :
      IntermediateField k Ω) := by
    exact (hLfin.sup_adjoin (finite_range _)).sup (hK.1.2.fieldRange Q₀)
  obtain ⟨uu, huu⟩ := hB.gauss _ hL'fin 1 ![ru] (fun i => by fin_cases i; simp [hru0])
  have huu' : uu = ![uu 0] := by funext i; fin_cases i; rfl
  rw [huu'] at huu
  set u := uu 0 with hudef
  have hun : ‖u‖ = ru := by have := (norm_eq_and_le_of_isGaussTuple huu).1 0; simpa using this
  have hu0 : u ≠ 0 := fun h => by
    rw [h, norm_zero] at hun; exact hru0.ne' (by exact_mod_cast hun.symm)
  have hrpos : ∀ i : Fin 1, 0 < (![ru] : Fin 1 → ℝ≥0) i := fun i => by fin_cases i; simpa using hru0
  have hgauss := isGaussTuple_append_gaussVariable_mul hru0 htc le_sup_left huu
  have h1 : Function.Injective (eval₂Hom (K.val : K →+* Ω) ![u]) :=
    eval₂Hom_injective_of_isGaussTuple (isGaussTuple_mono (hKL.trans (le_sup_left.trans le_sup_left)) huu) hrpos
  have h2 := eval₂Hom_injective_of_isGaussTuple_fieldRange Q₀ (isGaussTuple_mono le_sup_right huu) hrpos
  obtain ⟨Q, hQK, hQX⟩ := exists_extend_algHom_adjoinTuple_of_injective Q₀ h1 h2
  have hQu : ∀ f : adjoinTuple K ![u], (f : Ω) = u → Q f = u := by
    intro f hf
    have : f = ⟨(![u] : Fin 1 → Ω) 0, mem_adjoinTuple K ![u] 0⟩ := Subtype.ext (by simpa using hf)
    rw [this, hQX 0]; simp
  have hQeq : ∀ (b : centerSubring X.C₃) (f : adjoinTuple K ![u]), (f : Ω) = ((b : K) : Ω) →
      Q f = X.T₄ (Desingularization.HenselianFunctions.evalPoint (restrictPoint K.val (centerSubring X.C₄)) fun i => ((X.ν₄ : K) : Ω) * ((u * τ i) / u)) b := by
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
          gauss := isGaussTuple_mono le_sup_right hgauss
          Q := Q
          Q_u := hQu
          Q_eq := hQeq }
      τ := τ
      Q₀ := Q₀
      hs' := fun i => rfl
      hτc := htc
      hQ₀ := hQ₀
      point_apply_base := hQK
      hu := huu
      hLa := le_sup_right
      hgauss := hgauss }⟩

end PushedPoint
end Desingularization.LogResolution.PushedBall
