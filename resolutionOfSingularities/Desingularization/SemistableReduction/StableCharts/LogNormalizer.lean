import Desingularization.SemistableReduction.StableCharts.ProductChartLocalRing
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace MonomialElements
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

section
variable {L : IntermediateField k Ω}

theorem isMonomial_monomialCoordinates (C : MonomialChart (normValuation Ω) L) (i : Fin C.r) : C.IsMonomial (C.x i) := by
  refine ⟨1, one_mem _, by simp, Pi.single i 1, ?_⟩
  rw [one_mul, Finset.prod_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

theorem isMonomial_logNormalizer (C : MonomialChart (normValuation Ω) L) (i : C.CoordinateIndex) : C.IsMonomial (C.logNormalizer i) := by
  rcases i with i | i
  · exact isMonomial_monomialCoordinates C i
  · exact isMonomial_of_nnnorm_eq_one C (one_mem _) (by simp [MonomialChart.logNormalizer])

theorem logNormalizer_mem_localRing (C : MonomialChart (normValuation Ω) L) (i : C.CoordinateIndex) : C.logNormalizer i ∈ C.R := by
  rcases i with i | i
  · exact (C.x_mem i).1
  · exact one_mem _
end

variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem firstChart_localRing_le_thirdChart_localRing (X : ChartTowerData p K a FF ℓA) : X.C₁.R ≤ X.C₃.R :=
  fun _ hx => (X.h₃ true).le.1.1 ((X.h₂ true).le.1.1 hx)

theorem isMonomial_thirdChart_of_isMonomial_firstChart (X : ChartTowerData p K a FF ℓA) {f : Ω} (hf : X.C₁.IsMonomial f) : X.C₃.IsMonomial f :=
  isMonomial_of_isDominatedBy (X.h₃ true).le (isMonomial_of_isDominatedBy (X.h₂ true).le hf)

theorem norm_extendedEmbedding_logNormalizer [CompleteSpace Ω] (Z : LaterGaussExtension Y) (i : X.C₁.CoordinateIndex) (g' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b)
    (hg' : (g' : Ω) = X.C₁.logNormalizer i) : ‖Z.Qb g'‖ = ‖X.C₁.logNormalizer i‖ := by
  have hn := logNormalizer_mem_localRing X.C₁ i
  have hK : X.C₁.logNormalizer i ∈ K := mem_of_mem_localRing X.C₁ hn
  let g'' : adjoinTuple K ![Y.u] := ⟨X.C₁.logNormalizer i, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hK⟩
  rw [Z.Qb_Q g'' g' hg'.symm]
  exact norm_embedding_eq_of_isMonomial Y ⟨⟨X.C₁.logNormalizer i, hK⟩, firstChart_localRing_le_thirdChart_localRing X hn⟩ (isMonomial_thirdChart_of_isMonomial_firstChart X (isMonomial_logNormalizer _ i)) g'' rfl

theorem parameter_mem_fieldRange (Z : LaterGaussExtension Y) : Y.u ∈ Z.Qb.fieldRange := by
  let fu : adjoinTuple K ![Y.u] :=
    ⟨Y.u, (le_sup_right : adjoin k _ ≤ adjoinTuple K ![Y.u]) (subset_adjoin k _ ⟨0, rfl⟩)⟩
  let fu' : adjoinTuple (adjoinTuple K ![Y.u]) Z.b := ⟨Y.u, (le_sup_left : adjoinTuple K ![Y.u] ≤ adjoinTuple _ Z.b) fu.2⟩
  exact ⟨fu', (Z.Qb_Q fu fu' rfl).trans (Y.Q_u fu rfl)⟩

theorem gaussVariables_mem_fieldRange (Z : LaterGaussExtension Y) (i : Fin Z.m) : Z.b i ∈ Z.Qb.fieldRange := by
  let fb : adjoinTuple (adjoinTuple K ![Y.u]) Z.b :=
    ⟨Z.b i, (le_sup_right : adjoin k _ ≤ adjoinTuple (adjoinTuple K ![Y.u]) Z.b) (subset_adjoin k _ ⟨i, rfl⟩)⟩
  exact ⟨fb, Z.Qb_b i fb rfl⟩

end MonomialElements
end Desingularization.SemistableReduction.FormalFlows
