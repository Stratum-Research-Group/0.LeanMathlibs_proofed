import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.GaussVariable
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.Charts.GroundFieldLocalUniformization
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.StartingAction Desingularization.SemistableReduction.TerminalPresentations.AbsorbingWords.AppendedGaussTuple Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {L : IntermediateField k Ω}

theorem essFiniteType_adjoinParams (hK : Algebra.EssFiniteType k K) {m : ℕ} (b : Fin m → Ω) :
    Algebra.EssFiniteType k (adjoinParams K b) :=
  essFiniteType_iff.2 (fg_sup (essFiniteType_iff.1 hK) (fg_adjoin_of_finite (finite_range b)))

theorem essFiniteType_embedding_fieldRange (D : PushedEmbeddingData X L) (hK : Algebra.EssFiniteType k K) :
    Algebra.EssFiniteType k D.Y.Q.fieldRange :=
  have := essFiniteType_adjoinParams hK ![D.Y.u]
  Algebra.EssFiniteType.of_surjective (fieldRangeRestrict D.Y.Q) (fieldRangeRestrict_surjective D.Y.Q)

theorem logValue_eq_log_norm (z : Ω) : logValue (normValuation Ω) z = Real.log ‖z‖ := rfl

theorem baseEmbedding_mem_embedding_fieldRange (D : PushedEmbeddingData X L) (x : K) : D.Q₀ x ∈ D.Y.Q.fieldRange :=
  AlgHom.mem_fieldRange.2 ⟨_, D.pushedEmbedding_restrict_eq x⟩

theorem gaussVariable_mem_embedding_fieldRange (D : PushedEmbeddingData X L) : D.Y.u ∈ D.Y.Q.fieldRange :=
  AlgHom.mem_fieldRange.2 ⟨⟨D.Y.u, mem_adjoinParams K ![D.Y.u] 0⟩, D.Y.Q_u _ rfl⟩

theorem rationalRank_embedding_fieldRange_le_add_one [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] [CompleteSpace Ω] (hB : IsLargeExtension k Ω) (hT : HenselianIsRestrictedPowerSeries.{u})
    (hG : GaussNormOfRestrictedSeries.{u}) (hL : HenselianFunctionValuesMemHenselization k Ω) (D : PushedEmbeddingData X L) (hK : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K)) :
    rationalRank k (restrictValuation (normValuation Ω) D.Y.Q.fieldRange) ≤ rationalRank k (restrictValuation (normValuation Ω) K) + 1 := by
  have hw := isAdmissibleBase_of_isLargeExtension hB
  have hA := HenselianValuations.HenselizationAndKrasner.abhyankarInequality hw
  obtain ⟨y, hyF, hy⟩ := exists_valuesMulIndependent hw hA (essFiniteType_embedding_fieldRange D hK.1)
  obtain ⟨x0, hx0, hx0v⟩ := exists_valuesMulIndependent hw hA hK.1
  refine le_of_valuesMulIndependent_of_logValue_mem_span (Fin.snoc x0 D.Y.u : Fin (rationalRank k (restrictValuation (normValuation Ω) K) + 1) → Ω) hy (fun j => ?_)
  obtain ⟨f, hf⟩ := AlgHom.mem_fieldRange.1 (hyF j).1
  obtain ⟨h, hhK, hh0, m, hm⟩ := exists_norm_embedding_eq_mul_radius_zpow hT hG hL D f (by rw [hf]; exact hy.1 j)
  have hru : (0 : ℝ) < D.Y.ru := by exact_mod_cast D.Y.ru_pos
  have e : logValue (normValuation Ω) (y j) = logValue (normValuation Ω) h + ((m : ℚ) : ℝ) * logValue (normValuation Ω) D.Y.u := by
    rw [logValue_eq_log_norm, logValue_eq_log_norm, logValue_eq_log_norm, ← hf, hm, norm_gaussVariable D,
      Real.log_mul (norm_ne_zero_iff.2 hh0) (zpow_ne_zero _ hru.ne'), Real.log_zpow]
    push_cast; ring
  rw [e]
  have h1 : logValue (normValuation Ω) h ∈ Submodule.span ℚ (Set.range fun i => logValue (normValuation Ω) ((Fin.snoc x0 D.Y.u :
      Fin (rationalRank k (restrictValuation (normValuation Ω) K) + 1) → Ω) i)) ⊔ logValueSpan k (normValuation Ω) := by
    have hle : Submodule.span ℚ (Set.range fun i => logValue (normValuation Ω) (x0 i)) ≤
        Submodule.span ℚ (Set.range fun i =>
          logValue (normValuation Ω) ((Fin.snoc x0 D.Y.u : Fin (rationalRank k (restrictValuation (normValuation Ω) K) + 1) → Ω) i)) :=
      Submodule.span_mono ?_
    · exact (sup_le_sup_right hle (logValueSpan k (normValuation Ω)))
        (logValue_mem_span_sup_logValueSpan hw hA hK.1 (fun i => (hx0 i).1) hx0v hhK hh0)
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castSucc i, by simp⟩
  have h2 : logValue (normValuation Ω) D.Y.u ∈ Submodule.span ℚ (Set.range fun i => logValue (normValuation Ω) ((Fin.snoc x0 D.Y.u :
      Fin (rationalRank k (restrictValuation (normValuation Ω) K) + 1) → Ω) i)) ⊔ logValueSpan k (normValuation Ω) :=
    Submodule.mem_sup_left (Submodule.subset_span ⟨Fin.last _, by simp⟩)
  refine Submodule.add_mem _ h1 ?_
  have := Submodule.smul_mem _ (m : ℚ) h2
  rwa [Rat.smul_def] at this

theorem norm_baseEmbedding_boundaryCoord [CompleteSpace Ω] [IsAlgClosed Ω] (D : PushedEmbeddingData X L) (i : Fin X.C₃.r) (hx : X.C₃.x i ∈ K) :
    ‖D.Q₀ ⟨X.C₃.x i, hx⟩‖ = ‖X.C₃.x i‖ := by
  obtain ⟨hx', ε, hε, he⟩ := exists_baseEmbedding_boundaryCoord_eq_mul D i
  rw [he, norm_mul, norm_eq_of_norm_sub_lt (a := ε) (b := (1 : Ω)) (by simpa using hε), norm_one, mul_one]

theorem rationalRank_add_one_le_embedding_fieldRange [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] [IsAlgClosed Ω] [CompleteSpace Ω] (hB : IsLargeExtension k Ω) (D : PushedEmbeddingData X L)
    (hK : IsRankOneValuedFunctionField k (restrictValuation (normValuation Ω) K)) :
    rationalRank k (restrictValuation (normValuation Ω) K) + 1 ≤ rationalRank k (restrictValuation (normValuation Ω) D.Y.Q.fieldRange) := by
  have hw := isAdmissibleBase_of_isLargeExtension hB
  have hA := HenselianValuations.HenselizationAndKrasner.abhyankarInequality hw
  have hxK : ∀ i, X.C₃.x i ∈ K := fun i => mem_of_mem_ring X.C₃ (X.C₃.x_mem i).1
  let y : Fin (X.C₃.r + 1) → Ω := Fin.snoc (fun i => D.Q₀ ⟨X.C₃.x i, hxK i⟩) D.Y.u
  have hyF : ∀ j, y j ∈ D.Y.Q.fieldRange := fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [y] using gaussVariable_mem_embedding_fieldRange D
    · simpa [y] using baseEmbedding_mem_embedding_fieldRange D ⟨X.C₃.x i, hxK i⟩
  have hx0 : ∀ i, X.C₃.x i ≠ 0 := X.C₃.valIndep.1
  have hy0 : ∀ j, y j ≠ 0 := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [y] using gaussVariable_ne_zero D
    · simp only [y, Fin.snoc_castSucc]
      exact (map_ne_zero _).2 (fun h0 => hx0 i (congrArg Subtype.val h0))
  have hyv : ValuesMulIndependent k (normValuation Ω) y := by
    refine ⟨hy0, ?_⟩
    intro α γ hγ hα
    · rw [Fin.prod_univ_castSucc] at hα
      simp only [y, Fin.snoc_castSucc, Fin.snoc_last] at hα
      have hn : ∀ i, normValuation Ω (D.Q₀ ⟨X.C₃.x i, hxK i⟩) = normValuation Ω (X.C₃.x i) := fun i => by
        ext; simpa using norm_baseEmbedding_boundaryCoord D i (hxK i)
      simp only [hn] at hα
      have hun : normValuation Ω D.Y.u = D.Y.ru := by ext; simpa using norm_gaussVariable D
      rw [hun] at hα
      set P : Ω := ∏ i, X.C₃.x i ^ α (Fin.castSucc i) with hP
      have hPK : P ∈ K := prod_mem fun i _ => zpow_mem (hxK i) _
      have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0 i)
      have hwP : normValuation Ω P = ∏ i, normValuation Ω (X.C₃.x i) ^ α (Fin.castSucc i) := by
        simp [hP, map_prod, map_zpow₀]
      rw [← hwP] at hα
      have hc0 : algebraMap k Ω γ ≠ 0 := (map_ne_zero _).2 hγ
      replace hα : normValuation Ω P * D.Y.ru ^ α (Fin.last _) = normValuation Ω (algebraMap k Ω γ) := hα
      have hPcK : P * (algebraMap k Ω γ)⁻¹ ∈ K := mul_mem hPK (inv_mem (K.algebraMap_mem γ))
      have hα' : normValuation Ω (P * (algebraMap k Ω γ)⁻¹) * D.Y.ru ^ α (Fin.last _) = 1 := by
        rw [map_mul, map_inv₀, mul_right_comm, hα]
        exact mul_inv_cancel₀ ((Valuation.ne_zero_iff _).2 hc0)
      have hlast : α (Fin.last _) = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hl | hl
        · apply D.Y.indep (-α (Fin.last _)).toNat (by omega) _ hPcK
          have e : (((-α (Fin.last _)).toNat : ℕ) : ℤ) = -α (Fin.last _) :=
            Int.toNat_of_nonneg (by omega)
          rw [← zpow_natCast, e, zpow_neg]
          have : normValuation Ω (P * (algebraMap k Ω γ)⁻¹) = (D.Y.ru ^ α (Fin.last _))⁻¹ :=
            eq_inv_of_mul_eq_one_left hα'
          rw [← this]; rfl
        · apply D.Y.indep (α (Fin.last _)).toNat (by omega) _ (inv_mem hPcK)
          have e : (((α (Fin.last _)).toNat : ℕ) : ℤ) = α (Fin.last _) :=
            Int.toNat_of_nonneg (by omega)
          rw [← zpow_natCast, e]
          have : D.Y.ru ^ α (Fin.last _) = (normValuation Ω (P * (algebraMap k Ω γ)⁻¹))⁻¹ :=
            eq_inv_of_mul_eq_one_right hα'
          rw [this, ← map_inv₀]; rfl
      rw [hlast, zpow_zero, mul_one, hwP] at hα
      have h0 := X.C₃.valIndep.2 (fun i => α (Fin.castSucc i)) γ hγ hα
      funext j
      induction j using Fin.lastCases with
      | last => exact hlast
      | cast i => exact congrFun h0 i
  have := le_rationalRank hw hA (essFiniteType_embedding_fieldRange D hK.1) hyF hyv
  rw [X.C₃.r_eq] at this
  exact this

end PushedEmbedding
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
