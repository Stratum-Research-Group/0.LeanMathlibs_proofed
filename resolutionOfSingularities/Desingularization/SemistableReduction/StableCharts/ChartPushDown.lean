import Desingularization.SemistableReduction.StableCharts.LogValueGroup
import Desingularization.SemistableReduction.StableCharts.PushedVariableNorms
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
open Desingularization.SemistableReduction.Charts.GaussExtensionInvariants
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem ratRankAdjoinLe : RatRankAdjoinLe (X := X) (Y := Y) := by
  intro Z hZ
  obtain ⟨hB, hc, hΩ, hk, -⟩ := hZ
  have := hΩ; have := hk; have := hc
  have hw : ImmediateExtensions.IsTrivialOnBase k Ω (normValuation Ω) := NormValuation.isTrivialOnBase_of_largeField hB
  have hA : AbhyankarInequality k Ω (normValuation Ω) := ImmediateExtensions.HenselizationPropositions.abhyankarInequality hw
  obtain ⟨B1, hB1, -⟩ := Z.R₁.aff
  have hE1 : Algebra.EssFiniteType k Z.Qb.fieldRange := IsAffineModel.essFiniteType hB1
  obtain ⟨x1, hx1⟩ := ImmediateExtensions.AbhyankarIndependence.exists_multiplicativelyIndependentValues_restrict hw Z.Qb.fieldRange
  set V : Submodule ℚ ℝ := Submodule.span ℚ (Set.range fun i => logValue (normValuation Ω) (x1 i : Ω)) with hV
  have hx1' : Desingularization.MultiplicativelyIndependentValues (normValuation Ω) (fun i => (x1 i : Ω)) := (ImmediateExtensions.ValuationSubalgebraRanks.multiplicativelyIndependentValues_restrict_iff _ _).1 hx1
  have inV : ∀ z ∈ Z.Qb.fieldRange, z ≠ 0 → logValue (normValuation Ω) z ∈ V := fun z hz h0 =>
    logValue_mem_span_of_abhyankarInequality hw hA hE1 (fun i => (x1 i).2) hx1' hz h0
  obtain ⟨B3, hB3, -⟩ := X.C₃.aff
  have hE3 : Algebra.EssFiniteType k K := IsAffineModel.essFiniteType hB3
  set x3 : Fin (Desingularization.rationalRank (Desingularization.restrict (normValuation Ω) K)) → Ω := fun i => X.C₃.x (Fin.cast X.C₃.r_eq.symm i) with hx3def
  have hx3 : Desingularization.MultiplicativelyIndependentValues (normValuation Ω) x3 := by
    have h := (valIndep_iff_linearIndependent_logValue _).1 X.C₃.valIndep
    rw [valIndep_iff_linearIndependent_logValue]
    exact ⟨fun i => h.1 _, h.2.comp _ (Fin.cast_injective _)⟩
  have hx3K : ∀ i, x3 i ∈ K := fun i => mem_of_mem_localRing X.C₃ _ (X.C₃.x_mem _).1
  have hxV : ∀ j, logValue (normValuation Ω) (X.C₃.x j) ∈ V := by
    intro j
    have hxK : X.C₃.x j ∈ K := mem_of_mem_localRing X.C₃ _ (X.C₃.x_mem j).1
    let b : chartSubring X.C₃ := ⟨⟨X.C₃.x j, hxK⟩, (X.C₃.x_mem j).1⟩
    have hmono : X.C₃.IsMonomial ((b : K) : Ω) := ⟨1, one_mem _, by simp, Pi.single j 1, by
      simp [b, Pi.single_apply, Finset.prod_ite_eq']⟩
    let f : adjoinTuple K ![Y.u] := ⟨X.C₃.x j, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hxK⟩
    have hn := MonomialElements.norm_embedding_eq_of_isMonomial Y b hmono f rfl
    let f' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨X.C₃.x j, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) f.2⟩
    have hq : Z.Qb f' = Y.Q f := Z.Qb_Q f f' rfl
    have h0 : Y.Q f ≠ 0 := by
      intro h; rw [h, norm_zero] at hn; exact X.C₃.valIndep.1 j (norm_eq_zero.1 hn.symm)
    have hm : Y.Q f ∈ Z.Qb.fieldRange := AlgHom.mem_fieldRange.2 ⟨f', hq⟩
    have := inV (Y.Q f) hm h0
    rw [logValue_normValuation_eq_log] at this ⊢
    rwa [hn] at this
  have hKV : ∀ f ∈ K, f ≠ 0 → logValue (normValuation Ω) f ∈ V := by
    intro f hf h0
    have := logValue_mem_span_of_abhyankarInequality hw hA hE3 hx3K hx3 hf h0
    refine Submodule.span_le.2 ?_ this
    rintro _ ⟨i, rfl⟩
    exact hxV _
  have hu0 : Y.u ≠ 0 := by
    intro h
    have h2 : ‖Y.u‖₊ = Y.ru := (MonomialElements.nnnorm_parameter_and_nnnorm_pushVariables Y).1
    rw [h, nnnorm_zero] at h2
    exact (ne_of_lt Y.ru_pos) h2
  have huV : logValue (normValuation Ω) Y.u ∈ V := by
    have huK : Y.u ∈ adjoinTuple K ![Y.u] := (le_sup_right : IntermediateField.adjoin k (Set.range ![Y.u]) ≤ adjoinTuple K ![Y.u])
      (IntermediateField.subset_adjoin k _ ⟨0, rfl⟩)
    let f : adjoinTuple K ![Y.u] := ⟨Y.u, huK⟩
    let f' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨Y.u, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) huK⟩
    have hq : Z.Qb f' = Y.u := by rw [Z.Qb_Q f f' rfl]; exact Y.Q_u f rfl
    have hm : Y.u ∈ Z.Qb.fieldRange := AlgHom.mem_fieldRange.2 ⟨f', hq⟩
    exact inV Y.u hm hu0
  have hbV : ∀ i, logValue (normValuation Ω) (Z.b i) ∈ V := by
    intro i
    have hbi : Z.b i ∈ adjoinTuple (adjoinTuple K ![Y.u]) Z.b := (le_sup_right : IntermediateField.adjoin k (Set.range Z.b) ≤ _)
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
  have hKu : ∀ z ∈ adjoinTuple K ![Y.u], z ≠ 0 → logValue (normValuation Ω) z ∈ V := by
    intro z hz h0
    have hsub : adjoinTuple K ![Y.u] ≤ adjoinTuple K (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) := by
      refine sup_le_sup_left (IntermediateField.adjoin.mono _ _ _ ?_) K
      rintro _ ⟨i, rfl⟩
      exact ⟨Fin.castAdd _ i, by rw [Fin.append_left]⟩
    exact logValue_mem_of_mem_adjoinTuple (le_sup_left : K ≤ adjoinTuple K a) Y.gauss V hKV htV z (hsub hz) h0
  have hFG : adjoinTuple K ![Y.u] ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)) ⊔ Y.Q.fieldRange := by
    refine le_trans ?_ le_sup_left
    refine sup_le (le_trans le_sup_left le_sup_left) ?_
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    refine (le_sup_right : IntermediateField.adjoin k _ ≤ adjoinTuple (adjoinTuple K a) (Fin.append ![Y.u] (Fin.append Y.s' Y.c)))
      (IntermediateField.subset_adjoin k _ ⟨Fin.castAdd _ i, by rw [Fin.append_left]⟩)
  have hLogValueMem := logValue_mem_of_mem_adjoinTuple hFG Z.gauss V hKu hbV
  unfold Desingularization.rationalRank
  apply csSup_le (show Set.Nonempty {m | ∃ x : Fin m → adjoinTuple (adjoinTuple K ![Y.u]) Z.b,
      Desingularization.MultiplicativelyIndependentValues (Desingularization.restrict (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)) x} from
    ⟨0, Fin.elim0, ⟨fun i => i.elim0, fun _ _ => funext fun i => i.elim0⟩⟩)
  rintro m ⟨y, hy⟩
  have hy' := (ImmediateExtensions.ValuationSubalgebraRanks.multiplicativelyIndependentValues_restrict_iff _ y).1 hy
  have := card_le_of_valIndep_of_mem_span (fun i => (x1 i : Ω)) hy' (fun j => hLogValueMem _ (y j).2 (hy'.1 j))
  rw [Z.R₁.r_eq]; exact this

theorem ratRankEq : RatRankEq (X := X) (Y := Y) := ratRankEq_of_ratRankAdjoinLe ratRankAdjoinLe

theorem existsChartPushDown_of_existsRegularParameters (hG : ExistsRegularParameters (X := X) (Y := Y)) (hL : ProductChartMemLocalHenselization (X := X) (Y := Y)) : ExistsChartPushDown (X := X) (Y := Y) :=
  existsChartPushDown_of_ratRankEq_of_existsRegularParameters ratRankEq hG hL

end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
