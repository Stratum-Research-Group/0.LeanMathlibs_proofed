import Desingularization.SemistableReduction.StableCharts.SecondChartPoints
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace GenericShiftDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem eq_comp_inclusion_of_forall_mem_equalizerSubalgebra {A B : Subalgebra k Ω} (h : A ≤ B) (Q₀ : A →ₐ[k] Ω) (π₂ : B →ₐ[k] Ω)
    (H : ∀ z ∈ A, z ∈ equalizerSubalgebra Q₀ (π₂.comp (Subalgebra.inclusion h))) : Q₀ = π₂.comp (Subalgebra.inclusion h) := by
  ext z
  obtain ⟨_, e⟩ := (mem_equalizerSubalgebra _ _).1 (H z z.2)
  exact e

theorem secondChartAdjoinPoint_of_mem_localRing (Z : LaterGaussExtension Y) (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (π : productChartRing Z.R₁ a →ₐ[k] Ω) (f : Ω) (hf : f ∈ X.C₂.R) :
    secondChartAdjoinPoint Z hGaussTupleAdjoin π ⟨f, (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) hf⟩ =
      π (Subalgebra.inclusion (chart_le_productChartRing Z) (secondToFirstChart Z ⟨f, hf⟩)) := by
  rw [secondChartAdjoinPoint_eq_eval₂ Z hGaussTupleAdjoin π _ (MvPolynomial.C ⟨f, hf⟩) (by simp)]
  simp [secondChartPoint]

theorem secondChartAdjoinPoint_apply_param (Z : LaterGaussExtension Y) (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (π : productChartRing Z.R₁ a →ₐ[k] Ω) (i : Fin N) (h : a i ∈ secondChartAdjoinParams X) :
    secondChartAdjoinPoint Z hGaussTupleAdjoin π ⟨a i, h⟩ = π ⟨a i, tuple_mem_productChartRing Z.R₁ i⟩ := by
  rw [secondChartAdjoinPoint_eq_eval₂ Z hGaussTupleAdjoin π _ (MvPolynomial.X i) (by simp)]
  simp [paramValues]

theorem thirdChart_isMonomial_secondChart_monomialCoordinates (X : ChartTowerData p K a FF ℓA) (i : Fin X.C₂.r) : X.C₃.IsMonomial (X.C₂.x i) :=
  MonomialElements.isMonomial_of_isDominatedBy (X.h₃ true).le (MonomialElements.isMonomial_monomialCoordinates X.C₂ i)

theorem norm_secondToFirstChart_monomialCoordinates [CompleteSpace Ω] (Z : LaterGaussExtension Y) (i : Fin X.C₂.r) :
    ‖((secondToFirstChart Z ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩ : Z.R₁.R) : Ω)‖ = ‖X.C₂.x i‖ := by
  have h3 : X.C₂.x i ∈ X.C₃.R := secondChart_le_thirdChart X (X.C₂.x_mem i).1
  have hK : X.C₂.x i ∈ K := MonomialElements.mem_of_mem_localRing X.C₃ h3
  let f : adjoinTuple K ![Y.u] := ⟨X.C₂.x i, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hK⟩
  rw [coe_secondToFirstChart, Z.Qb_Q f _ rfl]
  exact MonomialElements.norm_embedding_eq_of_isMonomial Y (⟨⟨X.C₂.x i, hK⟩, h3⟩ : chartSubring X.C₃) (thirdChart_isMonomial_secondChart_monomialCoordinates X i) f rfl

theorem norm_secondChartLocPoint_of_eq_monomialCoordinates [CompleteSpace Ω] (hB : LargeField k Ω) (Z : LaterGaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : productChartRing Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π) (i : Fin X.C₂.r) (f : productChartRing X.C₂ a)
    (hf : (f : Ω) = X.C₂.x i) : ‖secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π f‖ = ‖X.C₂.x i‖ := by
  have hS : (f : Ω) ∈ secondChartAdjoinParams X := by
    rw [hf]; exact (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) (X.C₂.x_mem i).1
  rw [secondChartLocPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ π f hS]
  have e : (⟨f, hS⟩ : secondChartAdjoinParams X) = ⟨X.C₂.x i,
      (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) (X.C₂.x_mem i).1⟩ :=
    Subtype.ext hf
  rw [e, secondChartAdjoinPoint_of_mem_localRing Z hGaussTupleAdjoin π _ (X.C₂.x_mem i).1, ← norm_secondToFirstChart_monomialCoordinates Z i]
  have hm : Z.R₁.IsMonomial ((Subalgebra.inclusion (chart_le_productChartRing Z) (secondToFirstChart Z ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩) : productChartRing Z.R₁ a) : Ω) :=
    (Z.above ⟨X.C₂.x i, mem_adjoinTuple_of_mem_thirdChart Z (secondChart_le_thirdChart X (X.C₂.x_mem i).1)⟩ (secondChart_le_thirdChart X (X.C₂.x_mem i).1)).2.2 (thirdChart_isMonomial_secondChart_monomialCoordinates X i)
  exact norm_apply_eq_of_isMonomial Z.R₁ (chart_le_productChartRing Z) (inv_mem_productChartRing Z.R₁) π (fun f => (hπ.1 f).1) hπ.2 _ hm

theorem isCentredPoint_secondChartLocPoint [CompleteSpace Ω] (hB : LargeField k Ω) (Z : LaterGaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : productChartRing Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (productChartRing Z.R₁ a) Z.R₁.x π) : IsCentredPoint (productChartRing X.C₂ a) X.C₂.x (secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π) :=
  ⟨norm_secondChartLocPoint_le_one_and_lt hB Z hGaussTupleAdjoin hGQ π hπ, fun i f hf => norm_secondChartLocPoint_of_eq_monomialCoordinates hB Z hGaussTupleAdjoin hGQ π hπ i f hf⟩

theorem eq_secondChartLocPoint_comp_of_isPointUnder [CompleteSpace Ω] (hB : LargeField k Ω) (Z : LaterGaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : productChartRing Z.R₁ a →ₐ[k] Ω) (Q₀ : productChartRing X.C₁ a →ₐ[k] Ω) (hU : Z.IsPointUnder π Q₀) :
    Q₀ = (secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π).comp (Subalgebra.inclusion productChartRing_firstChart_le_secondChart) := by
  apply eq_comp_inclusion_of_forall_mem_equalizerSubalgebra
  refine mem_equalizerSubalgebra_of_eq_centerSubalgebra _ _ rfl (sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_))
  · refine (mem_equalizerSubalgebra _ _).2 ⟨firstChart_le_productChartRing X hf, ?_⟩
    have h2 : f ∈ X.C₂.R := firstChart_le_secondChart X hf
    have hS : f ∈ secondChartAdjoinParams X := (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) h2
    have l := hU.1 ⟨f, mem_adjoinTuple_of_mem_thirdChart Z (secondChart_le_thirdChart X h2)⟩ ⟨f, firstChart_le_productChartRing X hf⟩ ⟨_, chart_le_productChartRing Z (extendedEmbedding_mem_chart_localRing Z (secondChart_le_thirdChart X h2))⟩ hf rfl rfl
    rw [l]
    show _ = secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π ⟨f, productChartRing_firstChart_le_secondChart (firstChart_le_productChartRing X hf)⟩
    rw [secondChartLocPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ π _ hS, secondChartAdjoinPoint_of_mem_localRing Z hGaussTupleAdjoin π f h2]
    rfl
  · rintro _ ⟨i, rfl⟩
    refine (mem_equalizerSubalgebra _ _).2 ⟨tuple_mem_productChartRing X.C₁ i, ?_⟩
    have hS : a i ∈ secondChartAdjoinParams X := (le_sup_right (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a)))
      (Algebra.subset_adjoin ⟨i, rfl⟩)
    rw [hU.2 i ⟨a i, tuple_mem_productChartRing X.C₁ i⟩ ⟨a i, tuple_mem_productChartRing Z.R₁ i⟩ rfl rfl]
    show _ = secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π ⟨a i, productChartRing_firstChart_le_secondChart (tuple_mem_productChartRing X.C₁ i)⟩
    rw [secondChartLocPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ π _ hS, secondChartAdjoinPoint_apply_param Z hGaussTupleAdjoin π i hS]

theorem underPointInLevelSix_of_isGaussTuple [CompleteSpace Ω] (hB : LargeField k Ω) (Z : LaterGaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1) :
    UnderPointInLevelSix Z := by
  intro π Q₀ hπ hU
  rw [eq_secondChartLocPoint_comp_of_isPointUnder hB Z hGaussTupleAdjoin hGQ π Q₀ hU]
  exact X.lev_top productChartRing_firstChart_le_secondChart _ (isCentredPoint_secondChartLocPoint hB Z hGaussTupleAdjoin hGQ π hπ)

end
end GenericShiftDynamics
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
