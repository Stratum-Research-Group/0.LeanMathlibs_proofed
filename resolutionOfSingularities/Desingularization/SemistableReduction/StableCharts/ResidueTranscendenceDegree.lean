import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.FieldRangeApproximation
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {L : IntermediateField k Ω}

theorem residueTrdeg_add_one_le_fieldRange [CompleteSpace Ω] [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] (hB : LargeField k Ω) (hT : HenselianFunctionsAreRestrictedPowerSeries.{u})
    (hG : RestrictedPowerSeriesGaussNorm.{u}) (hL : HenselianValuesMemHenselization k Ω) (D : PushedEmbeddingData X L) (hK : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K)) :
    Desingularization.residueTrdeg k (Desingularization.restrict (normValuation Ω) K) + 1 ≤ Desingularization.residueTrdeg k (Desingularization.restrict (normValuation Ω) D.Y.Q.fieldRange) := by
  have hw := isTrivialOnBase_of_largeField hB
  have hA := ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw
  obtain ⟨ζ, κ, Nn, m₀, H, hζF, hζn, hκS, hκn, hN, hm₀, hHhom, hHS, hHn, hclose⟩ :=
    exists_mem_fieldRange_near_mul_eval_pow hB hT hG hL D hK
  have hWR : ∀ l, X.C₃.W l ∈ X.C₃.R := X.C₃.W_mem
  have hWK : ∀ l, X.C₃.W l ∈ K := fun l => mem_of_mem_localRing X.C₃ (hWR l)
  let wb : Fin X.C₃.s → chartSubring X.C₃ := fun l => ⟨⟨X.C₃.W l, hWK l⟩, hWR l⟩
  let W' : Fin (X.C₃.s + 1) → Ω := Fin.cons ζ fun l => D.Q₀ (wb l : K)
  let x' : Fin (X.C₃.s + 1) → Ω := Fin.cons (κ * (eval D.Y.s' H) ^ Nn) X.C₃.W
  have hz1 : ‖κ * (eval D.Y.s' H) ^ Nn‖ = 1 := by rw [norm_mul, norm_pow, hκn, hHn]; simp
  have hW'1 : ∀ i, ‖W' i‖ ≤ 1 := fun i => by
    refine Fin.cases ?_ (fun l => ?_) i
    · simpa [W'] using hζn
    · simpa [W'] using (norm_baseEmbedding_sub_lt_one_and_le_one D (wb l)).2
  have hx'1 : ∀ i, ‖x' i‖ ≤ 1 := fun i => by
    refine Fin.cases ?_ (fun l => ?_) i
    · simp [x', hz1]
    · simpa [x'] using norm_le_one_of_mem_localRing X.C₃ (hWR l)
  have hcl : ∀ i, ‖W' i - x' i‖ < 1 := fun i => by
    refine Fin.cases ?_ (fun l => ?_) i
    · simpa [W', x'] using hclose
    · simpa [W', x'] using (norm_baseEmbedding_sub_lt_one_and_le_one D (wb l)).1
  have hres : Desingularization.AlgebraicIndependentResidues k (normValuation Ω) W' := by
    intro P hP
    obtain ⟨-, -, hPc⟩ := norm_aeval_sub_aeval_lt_one hw hW'1 hx'1 hcl P
    set F := finSuccEquiv k X.C₃.s P with hFdef
    have hF0 : F ≠ 0 := fun h =>
      hP ((finSuccEquiv k X.C₃.s).injective (by rw [← hFdef, h, map_zero]))
    set G : Polynomial Ω := F.map ((aeval X.C₃.W : MvPolynomial (Fin X.C₃.s) k →ₐ[k] Ω) :
      MvPolynomial (Fin X.C₃.s) k →+* Ω)
    have hx'P : aeval x' P = G.eval (κ * (eval D.Y.s' H) ^ Nn) := by
      rw [Polynomial.eval_map, ← aeval_fin_cons]
    have hres3 : ∀ Q : MvPolynomial (Fin X.C₃.s) k, Q ≠ 0 → ‖aeval X.C₃.W Q‖ = 1 := fun Q hQ => by
      have := X.C₃.resIndep Q hQ
      have h2 : ‖aeval X.C₃.W Q‖₊ = 1 := this
      rw [← coe_nnnorm, h2]; simp
    have hGc : ∀ j, G.coeff j = aeval X.C₃.W (F.coeff j) := fun j => by
      simp [G, Polynomial.coeff_map]
    have hGK : ∀ j, G.coeff j ∈ K := fun j => by rw [hGc]; exact aeval_mem hWK _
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
    have hs'G : IsGaussTupleOver (K.toSubfield : Set Ω) D.Y.s' 1 := by
      simpa using isGaussTupleOver_of_isGaussTuple (isGaussTuple_pushVariables D)
    have hval := norm_eval_mul_pow_homogeneous_eq_one hG hs'G (fun i => (norm_pushVariables D i).le) H hm₀ hHhom hHS hHn hκS hκn hN
      G hGK hG1 hG0
    rw [← hx'P] at hval
    have h1 : ‖aeval W' P‖ = 1 := by
      rw [← hval]; exact norm_eq_of_norm_sub_lt (by rw [hval]; exact hPc)
    show ‖aeval W' P‖₊ = 1
    ext; simpa using h1
  have hmem : ∀ i, W' i ∈ D.Y.Q.fieldRange := fun i => by
    refine Fin.cases ?_ (fun l => ?_) i
    · simpa [W'] using hζF
    · simpa [W'] using baseEmbedding_mem_fieldRange_embedding D (wb l : K)
  have := le_resTrdeg_of_resIndep hw hA (essFiniteType_fieldRange_embedding D hK.1) hmem hres
  rw [X.C₃.s_eq] at this
  exact this

end PushedEmbedding
end Desingularization.SemistableReduction.FormalFlows
