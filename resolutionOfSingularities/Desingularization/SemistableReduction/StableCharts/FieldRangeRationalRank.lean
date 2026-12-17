import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.StableCharts.BaseEmbeddingValueGroup
import Desingularization.SemistableReduction.ChartsOfValuations.TrivialOnBaseAtlas
open IntermediateField MvPolynomial Set
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.EquivariantActions.ShiftAction Desingularization.SemistableReduction.EquivariantActions.GaussTupleAppend Desingularization.SemistableReduction.Charts.GaussExtensionInvariants
namespace PushedEmbedding
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {L : IntermediateField k Ω}

theorem essFiniteType_adjoinTuple (hK : Algebra.EssFiniteType k K) {m : ℕ} (b : Fin m → Ω) : Algebra.EssFiniteType k (adjoinTuple K b) :=
  essFiniteType_iff.2 (fg_sup (essFiniteType_iff.1 hK) (fg_adjoin_of_finite (finite_range b)))

theorem essFiniteType_fieldRange_embedding (D : PushedEmbeddingData X L) (hK : Algebra.EssFiniteType k K) : Algebra.EssFiniteType k D.Y.Q.fieldRange :=
  have := essFiniteType_adjoinTuple hK ![D.Y.u]
  Algebra.EssFiniteType.of_surjective (toFieldRange D.Y.Q) (toFieldRange_surjective D.Y.Q)

theorem logValue_normValuation_eq_log_norm (z : Ω) : logValue (normValuation Ω) z = Real.log ‖z‖ := rfl

theorem baseEmbedding_mem_fieldRange_embedding (D : PushedEmbeddingData X L) (x : K) : D.Q₀ x ∈ D.Y.Q.fieldRange :=
  AlgHom.mem_fieldRange.2 ⟨_, D.point_comp_inclusion x⟩

theorem parameter_mem_fieldRange_embedding (D : PushedEmbeddingData X L) : D.Y.u ∈ D.Y.Q.fieldRange :=
  AlgHom.mem_fieldRange.2 ⟨⟨D.Y.u, mem_adjoinTuple K ![D.Y.u] 0⟩, D.Y.Q_u _ rfl⟩

theorem rationalRank_fieldRange_embedding_le_add_one [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] [CompleteSpace Ω] (hB : LargeField k Ω) (hT : HenselianFunctionsAreRestrictedPowerSeries.{u})
    (hG : RestrictedPowerSeriesGaussNorm.{u}) (hL : HenselianValuesMemHenselization k Ω) (D : PushedEmbeddingData X L) (hK : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K)) :
    Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) D.Y.Q.fieldRange) ≤ Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K) + 1 := by
  have hw := isTrivialOnBase_of_largeField hB
  have hA := ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw
  obtain ⟨y, hyF, hy⟩ := exists_valIndep_fin_ratRank hw hA (essFiniteType_fieldRange_embedding D hK.1)
  obtain ⟨x0, hx0, hx0v⟩ := exists_valIndep_fin_ratRank hw hA hK.1
  refine card_le_of_valIndep_of_mem_span (Fin.snoc x0 D.Y.u : Fin (Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K) + 1) → Ω) hy (fun j => ?_)
  obtain ⟨f, hf⟩ := AlgHom.mem_fieldRange.1 (hyF j).1
  obtain ⟨h, hhK, hh0, m, hm⟩ := exists_norm_embedding_eq_mul_zpow hT hG hL D f (by rw [hf]; exact hy.1 j)
  have hru : (0 : ℝ) < D.Y.ru := by exact_mod_cast D.Y.ru_pos
  have e : logValue (normValuation Ω) (y j) = logValue (normValuation Ω) h + ((m : ℚ) : ℝ) * logValue (normValuation Ω) D.Y.u := by
    rw [logValue_normValuation_eq_log_norm, logValue_normValuation_eq_log_norm, logValue_normValuation_eq_log_norm, ← hf, hm, norm_parameter D, Real.log_mul (norm_ne_zero_iff.2 hh0) (zpow_ne_zero _ hru.ne'),
      Real.log_zpow]
    push_cast; ring
  rw [e]
  have h1 : logValue (normValuation Ω) h ∈ Submodule.span ℚ (Set.range fun i => logValue (normValuation Ω) ((Fin.snoc x0 D.Y.u :
      Fin (Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K) + 1) → Ω) i)) := by
    refine Submodule.span_mono ?_ (logValue_mem_span_of_abhyankarInequality hw hA hK.1 (fun i => (hx0 i).1) hx0v hhK hh0)
    rintro _ ⟨i, rfl⟩
    exact ⟨Fin.castSucc i, by simp⟩
  have h2 : logValue (normValuation Ω) D.Y.u ∈ Submodule.span ℚ (Set.range fun i => logValue (normValuation Ω) ((Fin.snoc x0 D.Y.u :
      Fin (Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K) + 1) → Ω) i)) :=
    Submodule.subset_span ⟨Fin.last _, by simp⟩
  refine Submodule.add_mem _ h1 ?_
  have := Submodule.smul_mem _ (m : ℚ) h2
  rwa [Rat.smul_def] at this

theorem norm_baseEmbedding_monomialCoordinates [CompleteSpace Ω] [IsAlgClosed Ω] (D : PushedEmbeddingData X L) (i : Fin X.C₃.r) (hx : X.C₃.x i ∈ K) :
    ‖D.Q₀ ⟨X.C₃.x i, hx⟩‖ = ‖X.C₃.x i‖ := by
  obtain ⟨hx', ε, hε, he⟩ := exists_baseEmbedding_monomialCoordinates_eq_mul D i
  rw [he, norm_mul, norm_eq_of_norm_sub_lt (a := ε) (b := (1 : Ω)) (by simpa using hε), norm_one, mul_one]

theorem add_one_le_rationalRank_fieldRange_embedding [Desingularization.PerfectBaseField k] [IsAlgClosed Ω] [CompleteSpace Ω] (hB : LargeField k Ω) (D : PushedEmbeddingData X L)
    (hK : Desingularization.IsRankOneFunctionFieldValuation k (Desingularization.restrict (normValuation Ω) K)) :
    Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K) + 1 ≤ Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) D.Y.Q.fieldRange) := by
  have hw := isTrivialOnBase_of_largeField hB
  have hA := ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw
  have hxK : ∀ i, X.C₃.x i ∈ K := fun i => mem_of_mem_localRing X.C₃ (X.C₃.x_mem i).1
  let y : Fin (X.C₃.r + 1) → Ω := Fin.snoc (fun i => D.Q₀ ⟨X.C₃.x i, hxK i⟩) D.Y.u
  have hyF : ∀ j, y j ∈ D.Y.Q.fieldRange := fun j => by
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [y] using parameter_mem_fieldRange_embedding D
    · simpa [y] using baseEmbedding_mem_fieldRange_embedding D ⟨X.C₃.x i, hxK i⟩
  have hx0 : ∀ i, X.C₃.x i ≠ 0 := X.C₃.valIndep.1
  have hy0 : ∀ j, y j ≠ 0 := by
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simpa [y] using parameter_ne_zero D
    · simp only [y, Fin.snoc_castSucc]
      exact (map_ne_zero _).2 (fun h0 => hx0 i (congrArg Subtype.val h0))
  have hyv : Desingularization.MultiplicativelyIndependentValues (normValuation Ω) y := by
    refine ⟨hy0, ?_⟩
    intro α hα
    · rw [Fin.prod_univ_castSucc] at hα
      simp only [y, Fin.snoc_castSucc, Fin.snoc_last] at hα
      have hn : ∀ i, normValuation Ω (D.Q₀ ⟨X.C₃.x i, hxK i⟩) = normValuation Ω (X.C₃.x i) := fun i => by
        ext; simpa using norm_baseEmbedding_monomialCoordinates D i (hxK i)
      simp only [hn] at hα
      have hun : normValuation Ω D.Y.u = D.Y.ru := by ext; simpa using norm_parameter D
      rw [hun] at hα
      set P : Ω := ∏ i, X.C₃.x i ^ α (Fin.castSucc i) with hP
      have hPK : P ∈ K := prod_mem fun i _ => zpow_mem (hxK i) _
      have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => zpow_ne_zero _ (hx0 i)
      have hwP : normValuation Ω P = ∏ i, normValuation Ω (X.C₃.x i) ^ α (Fin.castSucc i) := by simp [hP, map_prod, map_zpow₀]
      rw [← hwP] at hα
      have hlast : α (Fin.last _) = 0 := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hl | hl
        · apply D.Y.indep (-α (Fin.last _)).toNat (by omega) P hPK
          have e : (((-α (Fin.last _)).toNat : ℕ) : ℤ) = -α (Fin.last _) := Int.toNat_of_nonneg (by omega)
          rw [← zpow_natCast, e, zpow_neg]
          have : normValuation Ω P = (D.Y.ru ^ α (Fin.last _))⁻¹ := eq_inv_of_mul_eq_one_left hα
          rw [← this]; rfl
        · apply D.Y.indep (α (Fin.last _)).toNat (by omega) P⁻¹ (inv_mem hPK)
          have e : (((α (Fin.last _)).toNat : ℕ) : ℤ) = α (Fin.last _) := Int.toNat_of_nonneg (by omega)
          rw [← zpow_natCast, e]
          have : D.Y.ru ^ α (Fin.last _) = (normValuation Ω P)⁻¹ := eq_inv_of_mul_eq_one_right hα
          rw [this, ← map_inv₀]; rfl
      rw [hlast, zpow_zero, mul_one, hwP] at hα
      have h0 := X.C₃.valIndep.2 (fun i => α (Fin.castSucc i)) hα
      funext j
      induction j using Fin.lastCases with
      | last => exact hlast
      | cast i => exact congrFun h0 i
  have := le_ratRank_of_valIndep hw hA (essFiniteType_fieldRange_embedding D hK.1) hyF hyv
  rw [X.C₃.r_eq] at this
  exact this

end PushedEmbedding
end Desingularization.SemistableReduction.FormalFlows
