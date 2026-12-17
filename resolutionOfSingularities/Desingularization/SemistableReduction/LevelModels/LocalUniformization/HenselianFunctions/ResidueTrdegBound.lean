import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.FieldRangeApproximation
open IntermediateField MvPolynomial Set Filter Topology
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem residueTrdeg_add_one_le [CompleteSpace Ω] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] (hB : IsLargeExtension k Ω) (hT : HenselianIsRestrictedPowerSeries.{u})
    (hG : GaussNormOfRestrictedSeries.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedEmbeddingData X L) (hK : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K)) :
    residueTrdeg k (restrictValuation (normValuation Ω) K) + 1 ≤ residueTrdeg k (restrictValuation (normValuation Ω) D.Y.Q.fieldRange) := by
  have hw := isAdmissibleBase_of_isLargeExtension hB
  have hA := HenselianValuations.HenselizationAndKrasner.abhyankarInequality hw
  obtain ⟨ζ, κ, Nn, m₀, H, hζF, hζn, hκS, hκn, hN, hm₀, hHhom, hHS, hHn, hclose⟩ :=
    exists_mem_fieldRange_near_mul_eval_pow hB hT hG hL D hK
  have hWR : ∀ l, X.C₃.W l ∈ X.C₃.R := X.C₃.W_mem
  have hWK : ∀ l, X.C₃.W l ∈ K := fun l => mem_of_mem_ring X.C₃ (hWR l)
  let wb : Fin X.C₃.s → chartSubring X.C₃ := fun l => ⟨⟨X.C₃.W l, hWK l⟩, hWR l⟩
  let W' : Fin (X.C₃.s + 1) → Ω := Fin.cons ζ fun l => D.Q₀ (wb l : K)
  let x' : Fin (X.C₃.s + 1) → Ω := Fin.cons (κ * (eval D.Y.s' H) ^ Nn) X.C₃.W
  have hz1 : ‖κ * (eval D.Y.s' H) ^ Nn‖ = 1 := by rw [norm_mul, norm_pow, hκn, hHn]; simp
  have hW'1 : ∀ i, ‖W' i‖ ≤ 1 := fun i => by
    refine Fin.cases ?_ (fun l => ?_) i
    · simpa [W'] using hζn
    · simpa [W'] using (norm_baseEmbedding_sub_lt_one D (wb l)).2
  have hx'1 : ∀ i, ‖x' i‖ ≤ 1 := fun i => by
    refine Fin.cases ?_ (fun l => ?_) i
    · simp [x', hz1]
    · simpa [x'] using norm_le_one_of_mem_ring X.C₃ (hWR l)
  have hcl : ∀ i, ‖W' i - x' i‖ < 1 := fun i => by
    refine Fin.cases ?_ (fun l => ?_) i
    · simpa [W', x'] using hclose
    · simpa [W', x'] using (norm_baseEmbedding_sub_lt_one D (wb l)).1
  have hres : ResiduesAlgebraicIndependent k (normValuation Ω) W' := by
    intro P hP hP'
    have hPn : ∀ d, ‖algebraMap k Ω (P.coeff d)‖ ≤ 1 := fun d => by
      have h : ‖algebraMap k Ω (P.coeff d)‖₊ ≤ 1 := hP d
      exact_mod_cast h
    obtain ⟨-, -, hPc⟩ := norm_aeval_le_one_and_sub_lt_one hW'1 hx'1 hcl P hPn
    set F := finSuccEquiv k X.C₃.s P with hFdef
    have hFc : ∀ j d, (F.coeff j).coeff d = P.coeff (d.cons j) :=
      fun j d => finSuccEquiv_coeff_coeff d P j
    set G : Polynomial Ω := F.map
      ((aeval X.C₃.W : MvPolynomial (Fin X.C₃.s) k →ₐ[k] Ω) : MvPolynomial (Fin X.C₃.s) k →+* Ω)
    have hx'P : aeval x' P = G.eval (κ * (eval D.Y.s' H) ^ Nn) := by
      rw [Polynomial.eval_map, ← aeval_cons_eq_eval₂_finSuccEquiv]
    have hW1 : ∀ l, ‖X.C₃.W l‖ ≤ 1 := fun l => norm_le_one_of_mem_ring X.C₃ (hWR l)
    have hGc : ∀ j, G.coeff j = aeval X.C₃.W (F.coeff j) := fun j => by
      simp [G, Polynomial.coeff_map]
    have hGK : ∀ j, G.coeff j ∈ K := fun j => by rw [hGc]; exact aeval_mem_of_forall_mem hWK _
    have hG1 : ∀ j, ‖G.coeff j‖ ≤ 1 := fun j => by
      rw [hGc]
      exact (norm_aeval_le_one_and_sub_lt_one hW1 hW1 (fun l => by simp) (F.coeff j) fun d => by
        rw [hFc]; exact hPn _).1
    have hG0 : ∃ j, ‖G.coeff j‖ = 1 := by
      obtain ⟨d₀, hd₀⟩ := hP'
      refine ⟨d₀ 0, ?_⟩
      rw [hGc]
      have := X.C₃.resIndep (F.coeff (d₀ 0)) (fun d => by rw [hFc]; exact hP _)
        ⟨d₀.tail, by rw [hFc, Finsupp.cons_tail]; exact hd₀⟩
      have h2 : ‖aeval X.C₃.W (F.coeff (d₀ 0))‖₊ = 1 := this
      rw [← coe_nnnorm, h2]; simp
    have hs'G : IsGaussOver (K.toSubfield : Set Ω) D.Y.s' 1 := by simpa using isGaussOver_of_isGaussTuple (isGaussTuple_shiftParams D)
    have hval := norm_eval_mul_eval_pow_eq_one_of_isHomogeneous hG hs'G (fun i => (norm_shiftParams D i).le) H hm₀ hHhom hHS hHn hκS hκn hN
      G hGK hG1 hG0
    rw [← hx'P] at hval
    have h1 : ‖aeval W' P‖ = 1 := by
      rw [← hval]; exact norm_eq_of_norm_sub_lt (by rw [hval]; exact hPc)
    show ‖aeval W' P‖₊ = 1
    ext; simpa using h1
  have hmem : ∀ i, W' i ∈ D.Y.Q.fieldRange := fun i => by
    refine Fin.cases ?_ (fun l => ?_) i
    · simpa [W'] using hζF
    · simpa [W'] using baseEmbedding_mem_embedding_fieldRange D (wb l : K)
  have := le_residueTrdeg hw hA (essFiniteType_embedding_fieldRange D hK.1) hmem hres
  rw [X.C₃.s_eq] at this
  exact this

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
