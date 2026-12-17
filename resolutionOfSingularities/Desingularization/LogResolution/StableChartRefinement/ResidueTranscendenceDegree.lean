import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.StableChartRefinement.ResidueInFieldRange
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.AdditiveWords.GaussTupleEvaluation Desingularization.LogResolution.AdditiveWords.GaussTupleAppend
namespace PushedPoint
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

omit [Algebra k Ω] in
theorem norm_eval₂_sub_lt_one {A : Type u} [CommRing A] (φ φ' : A →+* Ω) (h1 : ∀ c, ‖φ c‖ ≤ 1) (h2 : ∀ c, ‖φ' c‖ ≤ 1)
    (h3 : ∀ c, ‖φ c - φ' c‖ < 1) {m : ℕ} {x x' : Fin m → Ω} (hx : ∀ i, ‖x i‖ ≤ 1)
    (hx' : ∀ i, ‖x' i‖ ≤ 1) (hxx : ∀ i, ‖x i - x' i‖ < 1) (P : MvPolynomial (Fin m) A) :
    ‖eval₂ φ x P‖ ≤ 1 ∧ ‖eval₂ φ' x' P‖ ≤ 1 ∧ ‖eval₂ φ x P - eval₂ φ' x' P‖ < 1 := by
  induction P using MvPolynomial.induction_on with
  | C c => simp only [eval₂_C]; exact ⟨h1 c, h2 c, h3 c⟩
  | add P Q hP hQ =>
    simp only [eval₂_add]
    refine ⟨(IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP.1 hQ.1),
      (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hP.2.1 hQ.2.1), ?_⟩
    rw [show eval₂ φ x P + eval₂ φ x Q - (eval₂ φ' x' P + eval₂ φ' x' Q) =
      (eval₂ φ x P - eval₂ φ' x' P) + (eval₂ φ x Q - eval₂ φ' x' Q) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hP.2.2 hQ.2.2)
  | mul_X P i hP =>
    simp only [eval₂_mul, eval₂_X]
    refine ⟨by rw [norm_mul]; exact mul_le_one₀ hP.1 (norm_nonneg _) (hx i),
      by rw [norm_mul]; exact mul_le_one₀ hP.2.1 (norm_nonneg _) (hx' i), ?_⟩
    rw [show eval₂ φ x P * x i - eval₂ φ' x' P * x' i =
      (eval₂ φ x P - eval₂ φ' x' P) * x i + eval₂ φ' x' P * (x i - x' i) by ring]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
    · rw [norm_mul]
      calc _ ≤ ‖eval₂ φ x P - eval₂ φ' x' P‖ * 1 := mul_le_mul_of_nonneg_left (hx i) (norm_nonneg _)
        _ < 1 := by rw [mul_one]; exact hP.2.2
    · rw [norm_mul]
      calc _ ≤ 1 * ‖x i - x' i‖ := mul_le_mul_of_nonneg_right hP.2.1 (norm_nonneg _)
        _ < 1 := by rw [one_mul]; exact hxx i

theorem residueTrdeg_add_one_le_fieldRange [CompleteSpace Ω] [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) (hT : PresentedFunctionTateExpansion.{u})
    (hG : RestrictedPowerSeriesGaussNorm.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedPointData X L) (hK : IsValuedFunctionFieldOverGround κg K) :
    Desingularization.residueTrdeg κg (Desingularization.restrict (normValuation Ω) (adjoinOverGround κg K)) + 1 ≤
      Desingularization.residueTrdeg (movedGround κg D.Y.Q) (Desingularization.restrict (normValuation Ω) (adjoinOverGround (movedGround κg D.Y.Q) D.Y.Q.fieldRange)) := by
  have hQF := isSmallFiniteTypeOverGround_embedding_fieldRange D hK.1
  have hκu : ∀ c ∈ κg, c ∈ adjoinTuple K ![D.Y.u] := (isSmallFiniteTypeOverGround_adjoinTuple hK.1 ![D.Y.u]).mem_of_mem_ground
  obtain ⟨W, hWR, hWi⟩ := exists_algebraicIndependentResidues_mem_centerRing hK.1 X.thirdChart_isCenterOfFiniteType
  generalize Desingularization.residueTrdeg κg (Desingularization.restrict (normValuation Ω) (adjoinOverGround κg K)) = s at W hWR hWi ⊢
  obtain ⟨ζ, κ, Nn, m₀, H, hζF, hζn, hκS, hκn, hN, hm₀, hHhom, hHS, hHn, hclose⟩ := exists_mem_fieldRange_residue_eq_mul_eval_pow hB hT hG hL D hK
  have hWK : ∀ l, W l ∈ K := fun l => mem_of_mem_centerRing X.C₃ (hWR l)
  let wb : Fin s → centerSubring X.C₃ := fun l => ⟨⟨W l, hWK l⟩, hWR l⟩
  let W' : Fin (s + 1) → Ω := Fin.cons ζ fun l => D.Q₀ (wb l : K)
  let x' : Fin (s + 1) → Ω := Fin.cons (κ * (eval D.Y.s' H) ^ Nn) W
  have hz1 : ‖κ * (eval D.Y.s' H) ^ Nn‖ = 1 := by rw [norm_mul, norm_pow, hκn, hHn]; simp
  have hW'1 : ∀ i, ‖W' i‖ ≤ 1 := fun i => by
    refine Fin.cases ?_ (fun l => ?_) i
    · simpa [W'] using hζn
    · simpa [W'] using (norm_baseEmbedding_sub_lt_one_and_le_one D (wb l)).2
  have hx'1 : ∀ i, ‖x' i‖ ≤ 1 := fun i => by
    refine Fin.cases ?_ (fun l => ?_) i
    · simp [x', hz1]
    · simpa [x'] using norm_le_one_of_mem_centerRing X.C₃ (hWR l)
  have hcl : ∀ i, ‖W' i - x' i‖ < 1 := fun i => by
    refine Fin.cases ?_ (fun l => ?_) i
    · simpa [W', x'] using hclose
    · simpa [W', x'] using (norm_baseEmbedding_sub_lt_one_and_le_one D (wb l)).1
  have hres : Desingularization.AlgebraicIndependentResidues (movedGround κg D.Y.Q) (normValuation Ω) W' := by
    intro P₁ hP₁
    obtain ⟨P, rfl⟩ := map_surjective ((groundEquivMap D.Y.Q hκu).toRingHom) (groundEquivMap D.Y.Q hκu).surjective P₁
    have hP : P ≠ 0 := fun h => hP₁ (by rw [h, map_zero])
    have hPc : ‖aeval W' (map (groundEquivMap D.Y.Q hκu).toRingHom P) - aeval x' P‖ < 1 := by
      rw [aeval_def, eval₂_map, aeval_def]
      exact (norm_eval₂_sub_lt_one (A := κg) _ _ (fun c : κg => (norm_embedding_sub_lt_one_of_mem_ground D ⟨c, hκu c c.2⟩ c.2).2) (fun c : κg => hK.1.norm_le_one c c.2)
        (fun c : κg => (norm_embedding_sub_lt_one_of_mem_ground D ⟨c, hκu c c.2⟩ c.2).1) hW'1 hx'1 hcl P).2.2
    set F := finSuccEquiv κg s P with hFdef
    have hF0 : F ≠ 0 := fun h => hP ((finSuccEquiv κg s).injective (by rw [← hFdef, h, map_zero]))
    set G : Polynomial Ω := F.map ((aeval W : MvPolynomial (Fin s) κg →ₐ[κg] Ω) : MvPolynomial (Fin s) κg →+* Ω)
    have hx'P : aeval x' P = G.eval (κ * (eval D.Y.s' H) ^ Nn) := by
      rw [Polynomial.eval_map, ← aeval_cons_eq_eval₂_finSuccEquiv]
    have hres3 : ∀ Q : MvPolynomial (Fin s) κg, Q ≠ 0 → ‖aeval W Q‖ = 1 := fun Q hQ => by
      have := hWi Q hQ
      have h2 : ‖aeval W Q‖₊ = 1 := this
      rw [← coe_nnnorm, h2]; simp
    have hGc : ∀ j, G.coeff j = aeval W (F.coeff j) := fun j => by simp [G, Polynomial.coeff_map]
    have hGK : ∀ j, G.coeff j ∈ K := fun j => by
      rw [hGc]; exact (mem_adjoinOverGround_iff hK.1 _).1 (aeval_mem_of_forall_mem (K := adjoinOverGround κg K) (fun l => (mem_adjoinOverGround_iff hK.1 _).2 (hWK l)) _)
    have hG1 : ∀ j, G.coeff j ≠ 0 → ‖G.coeff j‖ = 1 := fun j hj => by
      rw [hGc] at hj ⊢
      refine hres3 _ fun h0 => hj (by rw [h0, map_zero])
    have hG0 : G ≠ 0 := by
      intro h0
      obtain ⟨j, hj⟩ : ∃ j, F.coeff j ≠ 0 := by
        by_contra hc; push Not at hc; exact hF0 (Polynomial.ext hc)
      have := hres3 _ hj
      rw [← hGc, h0, Polynomial.coeff_zero, norm_zero] at this
      exact zero_ne_one this
    have hs'G : IsGaussTupleOver (K.toSubfield : Set Ω) D.Y.s' 1 := by simpa using isGaussTupleOver_of_isGaussTuple (isGaussTuple_scaledParams D)
    have hval := norm_eval_mul_eval_pow_eq_one_of_isGaussTupleOver hG hs'G (fun i => (norm_scaledParams D i).le) H hm₀ hHhom hHS hHn hκS hκn hN G hGK hG1 hG0
    rw [← hx'P] at hval
    have h1 : ‖aeval W' (map (groundEquivMap D.Y.Q hκu).toRingHom P)‖ = 1 := by
      rw [← hval]; exact norm_eq_of_norm_sub_lt (by rw [hval]; exact hPc)
    show ‖aeval W' (map (groundEquivMap D.Y.Q hκu).toRingHom P)‖₊ = 1
    ext; simpa using h1
  have hmem : ∀ i, W' i ∈ D.Y.Q.fieldRange := fun i => by
    refine Fin.cases ?_ (fun l => ?_) i
    · simpa [W'] using hζF
    · simpa [W'] using baseEmbedding_mem_embedding_fieldRange D (wb l : K)
  exact le_residueTrdeg (isTrivialOn_of_isSmallFiniteTypeOverGround hQF) (abhyankarInequality_of_isTrivialOn (isTrivialOn_of_isSmallFiniteTypeOverGround hQF)) (essFiniteType_adjoinOverGround hQF) (fun i => (mem_adjoinOverGround_iff hQF _).2 (hmem i)) hres

end PushedPoint
end Desingularization.LogResolution.PushedBall
