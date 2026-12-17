import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinedVariables
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.AdjoinParamsMonomials
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem prod_pow_single {R : Type*} [CommMonoid R] {M : ℕ} (i₀ : Fin M) (f : Fin M → R) (n : ℕ) :
    ∏ i, f i ^ (Finsupp.single i₀ n) i = f i₀ ^ n := by
  rw [Fintype.prod_eq_single i₀]
  · simp
  · intro i hi; simp [Ne.symm hi]

theorem le_normValuation_sum_mul_distinguishedVar_pow (Y : PushedValuationData X) {ι : Type*} (T : Finset ι) (c : ι → K) (j : ι → ℕ) (hj : Set.InjOn j T)
    {i₀ : ι} (hi : i₀ ∈ T) :
    normValuation Ω (c i₀ : Ω) * Y.ru ^ j i₀ ≤ normValuation Ω (∑ i ∈ T, (c i : Ω) * Y.u ^ j i) := by
  let e : ι → (Fin (1 + (X.e + X.e)) →₀ ℕ) := fun i => Finsupp.single (Fin.castAdd _ 0) (j i)
  have he : Set.InjOn e T := fun i hi i' hi' h => hj hi hi' (by
    have := congrArg (fun f => f (Fin.castAdd (X.e + X.e) (0 : Fin 1))) h
    simpa [e] using this)
  let cc : (Fin (1 + (X.e + X.e)) →₀ ℕ) → adjoinParams K a := fun d =>
    if h : ∃ i ∈ T, e i = d then ⟨(c h.choose : Ω), (le_sup_left : K ≤ adjoinParams K a) (c h.choose).2⟩ else 0
  have hcc : ∀ i ∈ T, cc (e i) = ⟨(c i : Ω), (le_sup_left : K ≤ adjoinParams K a) (c i).2⟩ := by
    intro i hi
    have h : ∃ i' ∈ T, e i' = e i := ⟨i, hi, rfl⟩
    simp only [cc, dif_pos h]
    rw [he h.choose_spec.1 hi h.choose_spec.2]
  let P : MvPolynomial (Fin (1 + (X.e + X.e))) (adjoinParams K a) := ∑ d ∈ T.image e, MvPolynomial.monomial d (cc d)
  have hG := Y.gauss.2 P (e i₀)
  rw [MonomialSumsInAdjoinParams.coeff_sum_monomial _ _ (Finset.mem_image_of_mem e hi), MonomialSumsInAdjoinParams.eval₂_sum_monomial,
    Finset.sum_image he, hcc i₀ hi] at hG
  simp only [e] at hG hcc
  rw [prod_pow_single, Finset.sum_congr rfl (fun i hi => by rw [hcc i hi, prod_pow_single])] at hG
  simpa [Fin.append_left] using hG

theorem isGaussTuple_variables (Z : LaterGaussExtension Y) : IsGaussTuple (normValuation Ω) K.val (allVars Z) (Fin.cons Y.ru Z.r) := by
  refine ⟨fun i => ?_, fun P d => ?_⟩
  · refine Fin.cases ?_ (fun j => ?_) i
    · simp only [allVars, Fin.cons_zero]; exact normValuation_distinguishedVar Y
    · simp only [allVars, Fin.cons_succ]; exact Z.gauss.1 j
  set F := adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange with hF
  by_cases hd : d ∈ P.support
  swap
  · rw [MvPolynomial.notMem_support_iff.1 hd]; simp
  set S := P.support with hS
  have huF : Y.u ∈ F := (le_sup_left : adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ≤ F)
    ((le_sup_right : adjoin k _ ≤ adjoinParams (adjoinParams K a) _) (subset_adjoin k _ ⟨Fin.castAdd _ 0, by simp⟩))
  have hKF : ∀ x : K, (x : Ω) ∈ F := fun x =>
    (le_sup_left : adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ≤ F)
      ((le_sup_left : adjoinParams K a ≤ adjoinParams (adjoinParams K a) _) ((le_sup_left : K ≤ adjoinParams K a) x.2))
  let c' : (Fin Z.m →₀ ℕ) → F := fun e =>
    ⟨∑ d' ∈ S.filter (fun d' => Finsupp.tail d' = e), ((P.coeff d' : K) : Ω) * Y.u ^ (d' 0),
      sum_mem fun d' _ => mul_mem (hKF _) (pow_mem huF _)⟩
  let P' : MvPolynomial (Fin Z.m) F := ∑ e ∈ S.image Finsupp.tail, MvPolynomial.monomial e (c' e)
  have hG := Z.gauss.2 P' (Finsupp.tail d)
  rw [MonomialSumsInAdjoinParams.coeff_sum_monomial _ _ (Finset.mem_image_of_mem _ hd), MonomialSumsInAdjoinParams.eval₂_sum_monomial] at hG
  have heval : ∑ e ∈ S.image Finsupp.tail, ((c' e : F) : Ω) * ∏ i, Z.b i ^ e i =
      MvPolynomial.eval₂ (K.val : K →+* Ω) (allVars Z) P := by
    rw [MvPolynomial.eval₂_eq']
    simp only [c', Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl
      (g := fun i => ((P.coeff i : K) : Ω) * Y.u ^ (i 0) * ∏ j, Z.b j ^ (Finsupp.tail i) j) (fun i hi => by
      rw [(Finset.mem_filter.1 hi).2]))]
    rw [Finset.sum_fiberwise_of_maps_to (fun d' hd' => Finset.mem_image_of_mem _ hd')
      (fun d' => ((P.coeff d' : K) : Ω) * Y.u ^ (d' 0) * ∏ i, Z.b i ^ (Finsupp.tail d') i)]
    refine Finset.sum_congr rfl fun d' _ => ?_
    rw [Fin.prod_univ_succ]
    simp only [allVars, Fin.cons_zero, Fin.cons_succ, Finsupp.tail_apply, mul_assoc]
    rfl
  have hinj : Set.InjOn (fun d' : Fin (Z.m + 1) →₀ ℕ => d' 0) (S.filter (fun d' => Finsupp.tail d' = Finsupp.tail d)) := by
    intro d₁ h₁ d₂ h₂ h
    have e₁ := (Finset.mem_filter.1 h₁).2; have e₂ := (Finset.mem_filter.1 h₂).2
    rw [← Finsupp.cons_tail d₁, ← Finsupp.cons_tail d₂, e₁, e₂]
    simp only at h; rw [h]
  have hU := le_normValuation_sum_mul_distinguishedVar_pow Y (S.filter (fun d' => Finsupp.tail d' = Finsupp.tail d)) (fun d' => P.coeff d')
    (fun d' => d' 0) hinj (Finset.mem_filter.2 ⟨hd, rfl⟩)
  rw [heval] at hG
  calc normValuation Ω (K.val (P.coeff d)) * ∏ i, (Fin.cons Y.ru Z.r : Fin (Z.m + 1) → ℝ≥0) i ^ d i
      = (normValuation Ω ((P.coeff d : K) : Ω) * Y.ru ^ d 0) * ∏ i, Z.r i ^ (Finsupp.tail d) i := by
        rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, Finsupp.tail_apply, mul_assoc]; rfl
    _ ≤ normValuation Ω ((c' (Finsupp.tail d) : F) : Ω) * ∏ i, Z.r i ^ (Finsupp.tail d) i := by
        gcongr
    _ ≤ _ := hG

end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
