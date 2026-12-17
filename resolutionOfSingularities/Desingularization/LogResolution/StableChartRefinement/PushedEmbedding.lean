import Desingularization.LogResolution.StableChartRefinement.PushedBallLemmaSetup
import Desingularization.HenselianFunctions.UnitBallHenselSolution
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionTateExpansion
import Desingularization.LogResolution.StableChartRefinement.MovedGround.AdmissibleClosedSet
open IntermediateField MvPolynomial Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PushedFamilies
open Desingularization.LogResolution.LocalMonomialization

section
variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [CompleteSpace Ω]
variable {κg : Subfield Ω}

instance instIsUltrametricDistSubfield (E : Subfield Ω) : IsUltrametricDist E :=
  ⟨fun x y z => IsUltrametricDist.dist_triangle_max (x : Ω) y z⟩

theorem apply_mem_of_isClosed_subfield {A : Type u} [CommRing A] {gA : Subring A} {I : Ideal A} {f : (A →+* Ω) → Ω} {a₀ : A} (hf : IsPresentedFunctionWithResidue gA I f a₀)
    (E : Subfield Ω) (hE : IsClosed (E : Set Ω)) (π : A →+* Ω) (hπ : Desingularization.HenselianFunctions.IsAdmissible I π) (hπE : ∀ z, π z ∈ E) :
    f π ∈ E := by
  by_cases hg : IsGround gA
  · rw [IsPresentedFunctionWithResidue, dif_pos hg] at hf
    letI : Field gA := hg.1.toField
    exact PushedHenselization.ClosedSubsets.apply_mem_of_isClosed_of_isAdmissible hf E hE π ⟨hπ.1, hπ.2⟩ hπE
  rw [IsPresentedFunctionWithResidue, dif_neg hg] at hf
  have : CompleteSpace E := hE.completeSpace_coe
  obtain ⟨p, z, -, hfz⟩ := hf
  let π' : A →+* E := π.codRestrict E hπE
  have hcoe : ∀ a, ((π' a : E) : Ω) = π a := fun _ => rfl
  have hπ' : Desingularization.HenselianFunctions.IsAdmissible I π' := ⟨fun a => by simpa [hcoe] using hπ.1 a, fun a ha => by simpa [hcoe] using hπ.2 a ha⟩
  obtain ⟨y', hy', -⟩ := Desingularization.HenselianFunctions.IsHenselianFunction.existsUnique_isHenselSolution p π' hπ'
  have hev : ∀ q : MvPolynomial (Fin p.m) A, eval₂ π (fun i => ((y' i : E) : Ω)) q = ((eval₂ π' y' q : E) : Ω) := by
    intro q
    have : (E.subtype : E →+* Ω).comp π' = π := by ext; rfl
    rw [← this]; exact (eval₂_comp_left E.subtype π' y' q).symm
  have hy : p.IsHenselSolution π (fun i => (y' i : Ω)) := by
    refine ⟨fun i => ?_, fun i => ?_⟩
    · rw [hev, hy'.1 i]; rfl
    · have := hy'.2 i
      rw [← hcoe]; simpa using this
  rw [hfz π hπ _ hy, hev]
  exact (eval₂ π' y' z).2

variable {k : Type u} [Field k] [Algebra k Ω]

theorem norm_le_one_of_mem_centerRing {K : IntermediateField k Ω} (C : ValuationChart (normValuation Ω) K) {f : Ω} (hf : f ∈ C.R) : ‖f‖ ≤ 1 := by
  obtain ⟨_, B, hB, hR⟩ := C.aff
  have hf' : f ∈ centerLocalization (normValuation Ω) B := by rw [← hR]; exact hf
  obtain ⟨g, hg, h, -, hh, rfl⟩ := hf'
  have h1 : ‖h‖ = 1 := by
    have := congrArg (fun x : ℝ≥0 => (x : ℝ)) hh
    simpa [normValuation, NormedField.valuation_apply] using this
  have h2 : ‖g‖ ≤ 1 := by
    have := NNReal.coe_le_coe.2 (hB.2.1 g hg)
    simpa [normValuation, NormedField.valuation_apply] using this
  rw [norm_div, h1, div_one]; exact h2

theorem nnnorm_gaussVariable_scaledParams_familyParams {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
    {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} (Y : PushedValuation X) :
    ‖Y.u‖₊ = Y.ru ∧ (∀ i, ‖Y.s' i‖₊ = 1) ∧ ∀ i, ‖Y.c i‖₊ = 1 := by
  have h := Y.gauss.1
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · have := h (Fin.castAdd _ 0); rw [Fin.append_left, Fin.append_left] at this
    simpa [normValuation, NormedField.valuation_apply] using this
  · have := h (Fin.natAdd 1 (Fin.castAdd X.e i)); rw [Fin.append_right, Fin.append_left] at this
    simpa [normValuation, NormedField.valuation_apply] using this
  · have := h (Fin.natAdd 1 (Fin.natAdd X.e i)); rw [Fin.append_right, Fin.append_right] at this
    simpa [normValuation, NormedField.valuation_apply] using this

theorem maximalIdealMvPolynomial_eq_map_span {K : Type u} [Field K] (v : Valuation K ℝ≥0) (R : Subring K) (e : ℕ) :
    Desingularization.HenselianFunctions.maximalIdealMvPolynomial v R e = (Ideal.span {r : R | v (r : K) < 1}).map (C : R →+* MvPolynomial (Fin e) R) := by
  unfold Desingularization.HenselianFunctions.maximalIdealMvPolynomial
  rw [Ideal.map_span]
  congr 1
  ext q
  constructor
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩
  · rintro ⟨r, hr, rfl⟩; exact ⟨r, hr, rfl⟩

theorem embedding_mem_of_mem_centerSubring (hT : PresentedFunctionTateExpansion.{u}) {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω}
    {FF : Fin n → AutomorphismFamily κg K a} {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} (Y : PushedValuation X)
    (E : Subfield Ω) (hE : IsClosed (E : Set Ω)) (hKE : ∀ f ∈ K, f ∈ E) (hsE : ∀ i, Y.s' i / Y.u ∈ E)
    (b : centerSubring X.C₃) (f : adjoinTuple K ![Y.u]) (hf : (f : Ω) = ((b : K) : Ω)) : Y.Q f ∈ E := by
  rw [Y.Q_eq b f hf]
  have hle : X.C₃.R ≤ X.C₄.R := X.h₄.le.1.1
  let b' : centerSubring X.C₄ := ⟨(b : K), hle b.2⟩
  have hf4 := X.h₄.hf b b' rfl
  set I : Ideal (centerSubring X.C₄) := Ideal.span {r | restrict (normValuation Ω) K (r : K) < 1} with hIdef
  rw [maximalIdealMvPolynomial_eq_map_span] at hf4
  obtain ⟨c, hc, hsum⟩ := hT (centerSubring X.C₄) _ I Ω X.e (fun π => X.T₄ π b) (C b') hf4
  let π₀ : centerSubring X.C₄ →+* Ω := restrictPoint K.val (centerSubring X.C₄)
  have hval : ∀ r : centerSubring X.C₄, π₀ r = ((r : K) : Ω) := fun _ => rfl
  have hπ₀ : Desingularization.HenselianFunctions.IsAdmissible I π₀ := by
    refine ⟨fun r => by rw [hval]; exact norm_le_one_of_mem_centerRing X.C₄ r.2, fun r hr => ?_⟩
    induction hr using Submodule.span_induction with
    | mem x hx =>
      rw [hval]
      have : Desingularization.restrict (normValuation Ω) K (x : K) < 1 := hx
      have := NNReal.coe_lt_coe.2 this
      simpa [Desingularization.restrict, normValuation, NormedField.valuation_apply] using this
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt hx hy)
    | smul x y _ hy =>
      rw [smul_eq_mul, map_mul, norm_mul]
      have hx1 : ‖π₀ x‖ ≤ 1 := by rw [hval]; exact norm_le_one_of_mem_centerRing X.C₄ x.2
      calc ‖π₀ x‖ * ‖π₀ y‖ ≤ 1 * ‖π₀ y‖ := mul_le_mul_of_nonneg_right hx1 (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hy
  obtain ⟨hu, hs', -⟩ := nnnorm_gaussVariable_scaledParams_familyParams Y
  let σ : Fin X.e → Ω := fun i => ((X.ν₄ : K) : Ω) * (Y.s' i / Y.u)
  have hσ : ∀ i, ‖σ i‖ ≤ 1 := by
    intro i
    have hρ : 0 < X.ρ := lt_trans zero_lt_one X.ρ_gt
    have hν : ‖((X.ν₄ : K) : Ω)‖₊ < Y.ru := by
      have h1 := X.ν_le.2.2
      have h2 := Y.ru_gt
      by_contra hcon
      push Not at hcon
      have : X.ρ * Y.ru ≤ X.ρ * ‖((X.ν₄ : K) : Ω)‖₊ := mul_le_mul_of_nonneg_left hcon X.ρ.2
      exact absurd (lt_of_lt_of_le h2 (this.trans h1)) (lt_irrefl _)
    have : ‖σ i‖₊ ≤ 1 := by
      simp only [σ, nnnorm_mul, nnnorm_div, hu, hs' i, one_div]
      rw [← div_eq_mul_inv]
      exact (div_le_one (Y.ru_pos)).2 hν.le
    exact_mod_cast this
  have h := (hsum π₀ hπ₀).2.2 σ hσ
  refine hE.mem_of_tendsto h (Eventually.of_forall fun s => ?_)
  refine E.sum_mem fun d _ => E.mul_mem ?_ (E.prod_mem fun i _ => E.pow_mem ?_ _)
  · exact apply_mem_of_isClosed_subfield (hc d) E hE π₀ hπ₀ (fun z => hKE _ (z : K).2)
  · exact E.mul_mem (hKE _ (X.ν₄ : K).2) (hsE i)

end
end Desingularization.LogResolution.PushedBall.PushedFamilies
