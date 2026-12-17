import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.LogValue
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.HenselianFunctions.EmbeddingNorms
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
open Desingularization.SemistableReduction.TerminalPresentations.ValuationChartsAndHenselization
namespace BallDynamics
namespace Specialization
namespace PushedChart
open Desingularization.SemistableReduction.TerminalPresentations.ValuationCharts.LogValues
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → ParameterFamily K a}
  {ℓA : Fin nA → EntireLetter k (restrictValuation (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationData X}

theorem rationalRank_le_numBoundaryCoord : RationalRankLeNumBoundaryCoord (X := X) (Y := Y) := by
  intro Z hZ
  obtain ⟨hB, hc, hΩ, hk, -⟩ := hZ
  have := hΩ; have := hk; have := hc
  have hw : HenselianValuations.IsAdmissibleBase k Ω (normValuation Ω) := Or.inr hB.ground
  have hA : AbhyankarInequality k Ω (normValuation Ω) := HenselianValuations.HenselizationAndKrasner.abhyankarInequality hw
  obtain ⟨B1, hB1, -⟩ := Z.R₁.aff
  have hE1 : Algebra.EssFiniteType k Z.Qb.fieldRange := IsAffineModel.essFiniteType hB1
  obtain ⟨x1, hx1⟩ := HenselianValuations.IndependentValuesResidues.exists_valuesMulIndependent_restrictValuation hw Z.Qb.fieldRange
  set V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range fun i => logValue (normValuation Ω) (x1 i : Ω)) ⊔ logValueSpan k (normValuation Ω) with hV
  have hx1' : ValuesMulIndependent k (normValuation Ω) (fun i => (x1 i : Ω)) := (HenselianValuations.ValuationResidueField.valuesMulIndependent_restrictValuation_iff _ _).1 hx1
  have inV : ∀ z ∈ Z.Qb.fieldRange, z ≠ 0 → logValue (normValuation Ω) z ∈ V := fun z hz h0 =>
    logValue_mem_span_sup_logValueSpan hw hA hE1 (fun i => (x1 i).2) hx1' hz h0
  obtain ⟨B3, hB3, -⟩ := X.C₃.aff
  have hE3 : Algebra.EssFiniteType k K := IsAffineModel.essFiniteType hB3
  set x3 : Fin (rationalRank k (restrictValuation (normValuation Ω) K)) → Ω := fun i => X.C₃.x (Fin.cast X.C₃.r_eq.symm i) with hx3def
  have hx3 : ValuesMulIndependent k (normValuation Ω) x3 := by
    have h := (valuesMulIndependent_iff_linearIndependent_mkQ _).1 X.C₃.valIndep
    rw [valuesMulIndependent_iff_linearIndependent_mkQ]
    exact ⟨fun i => h.1 _, h.2.comp _ (Fin.cast_injective _)⟩
  have hx3K : ∀ i, x3 i ∈ K := fun i => mem_of_mem_ring X.C₃ _ (X.C₃.x_mem _).1
  have hxV : ∀ j, logValue (normValuation Ω) (X.C₃.x j) ∈ V := by
    intro j
    have hxK : X.C₃.x j ∈ K := mem_of_mem_ring X.C₃ _ (X.C₃.x_mem j).1
    let b : chartSubring X.C₃ := ⟨⟨X.C₃.x j, hxK⟩, (X.C₃.x_mem j).1⟩
    have hmono : X.C₃.IsMonomial ((b : K) : Ω) := ⟨1, one_ne_zero, 1, one_mem _, by simp, Pi.single j 1, by
      simp [b, Pi.single_apply, Finset.prod_ite_eq']⟩
    let f : adjoinParams K ![Y.u] := ⟨X.C₃.x j, (le_sup_left : K ≤ adjoinParams K ![Y.u]) hxK⟩
    have hn := MonomialElements.norm_embedding_eq_of_isMonomial Y b hmono f rfl
    let f' : adjoinParams (adjoinParams K ![Y.u]) Z.b := ⟨X.C₃.x j, (le_sup_left : adjoinParams K ![Y.u] ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b) f.2⟩
    have hq : Z.Qb f' = Y.Q f := Z.Qb_Q f f' rfl
    have h0 : Y.Q f ≠ 0 := by
      intro h; rw [h, norm_zero] at hn; exact X.C₃.valIndep.1 j (norm_eq_zero.1 hn.symm)
    have hm : Y.Q f ∈ Z.Qb.fieldRange := AlgHom.mem_fieldRange.2 ⟨f', hq⟩
    have := inV (Y.Q f) hm h0
    rw [logValue_normValuation_eq_log_norm] at this ⊢
    rwa [hn] at this
  have hKV : ∀ f ∈ K, f ≠ 0 → logValue (normValuation Ω) f ∈ V := by
    intro f hf h0
    have := logValue_mem_span_sup_logValueSpan hw hA hE3 hx3K hx3 hf h0
    have hle : Submodule.span ℚ (Set.range fun i => logValue (normValuation Ω) (x3 i)) ⊔ logValueSpan k (normValuation Ω) ≤ V := by
      refine sup_le (Submodule.span_le.2 ?_) le_sup_right
      rintro _ ⟨i, rfl⟩
      exact hxV _
    exact hle this
  have hu0 : Y.u ≠ 0 := by
    intro h
    have h2 : ‖Y.u‖₊ = Y.ru := (MonomialElements.nnnorm_distinguishedVar_and_letterVar Y).1
    rw [h, nnnorm_zero] at h2
    exact (ne_of_lt Y.ru_pos) h2
  have huV : logValue (normValuation Ω) Y.u ∈ V := by
    have huK : Y.u ∈ adjoinParams K ![Y.u] := (le_sup_right : IntermediateField.adjoin k (Set.range ![Y.u]) ≤ adjoinParams K ![Y.u])
      (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
    let f : adjoinParams K ![Y.u] := ⟨Y.u, huK⟩
    let f' : adjoinParams (adjoinParams K ![Y.u]) Z.b := ⟨Y.u, (le_sup_left : adjoinParams K ![Y.u] ≤ adjoinParams (adjoinParams K ![Y.u]) Z.b) huK⟩
    have hq : Z.Qb f' = Y.u := by rw [Z.Qb_Q f f' rfl]; exact Y.Q_u f rfl
    have hm : Y.u ∈ Z.Qb.fieldRange := AlgHom.mem_fieldRange.2 ⟨f', hq⟩
    exact inV Y.u hm hu0
  have hbV : ∀ i, logValue (normValuation Ω) (Z.b i) ∈ V := by
    intro i
    have hbi : Z.b i ∈ adjoinParams (adjoinParams K ![Y.u]) Z.b := (le_sup_right : IntermediateField.adjoin k (Set.range Z.b) ≤ _)
      (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
    have hq : Z.Qb ⟨Z.b i, hbi⟩ = Z.b i := Z.Qb_b i _ rfl
    have h0 : Z.b i ≠ 0 := by
      intro h; have h1 := Z.gauss.1 i; rw [h, map_zero] at h1; exact (ne_of_gt (Z.r_mem i).1) h1.symm
    have hm : Z.b i ∈ Z.Qb.fieldRange := AlgHom.mem_fieldRange.2 ⟨_, hq⟩
    exact inV (Z.b i) hm h0
  have htV : ∀ j, logValue (normValuation Ω) (Fin.append ![Y.u] (Fin.append Y.s' Y.c) j) ∈ V := by
    intro j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · have : Fin.append ![Y.u] (Fin.append Y.s' Y.c) (Fin.castAdd _ i) = Y.u := by
        rw [Fin.append_left]; exact Matrix.cons_val_fin_one _ _ i
      rw [this]; exact huV
    · have h1 := Y.gauss.1 (Fin.natAdd 1 i)
      simp only [Fin.append_right, Pi.one_apply] at h1
      unfold logValue; rw [Fin.append_right, h1]; simp
  have hKu : ∀ z ∈ adjoinParams K ![Y.u], z ≠ 0 → logValue (normValuation Ω) z ∈ V := by
    intro z hz h0
    have hsub : adjoinParams K ![Y.u] ≤ adjoinParams K (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) := by
      refine sup_le_sup_left (IntermediateField.adjoin.mono _ _ _ ?_) K
      rintro _ ⟨i, rfl⟩
      exact ⟨Fin.castAdd _ i, by rw [Fin.append_left]⟩
    exact logValue_adjoin_mem_of_isGaussTuple_of_le (le_sup_left : K ≤ adjoinParams K a) Y.gauss V hKV htV z (hsub hz) h0
  have hFG : adjoinParams K ![Y.u] ≤ adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    refine le_trans ?_ le_sup_left
    refine sup_le (le_trans le_sup_left le_sup_left) ?_
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinParams (adjoinParams K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)))
      (IntermediateField.subset_adjoin k _ ⟨Fin.castAdd _ i, by rw [Fin.append_left]⟩)
  have hLogValueMem := logValue_adjoin_mem_of_isGaussTuple_of_le hFG Z.gauss V hKu hbV
  unfold rationalRank
  apply csSup_le (show Set.Nonempty {m | ∃ x : Fin m → adjoinParams (adjoinParams K ![Y.u]) Z.b,
      ValuesMulIndependent k (restrictValuation (normValuation Ω) (adjoinParams (adjoinParams K ![Y.u]) Z.b)) x} from
    ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun _ _ _ _ => funext fun i => i.elim0⟩⟩)
  rintro m ⟨y, hy⟩
  have hy' := (HenselianValuations.ValuationResidueField.valuesMulIndependent_restrictValuation_iff _ y).1 hy
  have := le_of_valuesMulIndependent_of_logValue_mem_span (fun i => (x1 i : Ω)) hy' (fun j => hLogValueMem _ (y j).2 (hy'.1 j))
  rw [Z.R₁.r_eq]; exact this

theorem rationalRank_image_eq : RationalRankImageEq (X := X) (Y := Y) := rationalRankImageEq_of_le_numBoundaryCoord rationalRank_le_numBoundaryCoord

theorem existsChartAtCenterOfImage_of_isRegular_of_memHenselization (hG : ImageRingIsRegularAtCenter (X := X) (Y := Y)) (hL : MemHenselizationPushedChart (X := X) (Y := Y)) : ExistsChartAtCenterOfImage (X := X) (Y := Y) :=
  existsChartAtCenterOfImage_of_rationalRankImageEq rationalRank_image_eq hG hL

end PushedChart
end Specialization
end BallDynamics
end Desingularization.SemistableReduction.TerminalPresentations.ValuationAtlases
