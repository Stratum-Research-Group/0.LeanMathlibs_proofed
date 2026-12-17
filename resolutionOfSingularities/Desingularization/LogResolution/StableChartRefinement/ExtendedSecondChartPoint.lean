import Desingularization.LogResolution.StableChartRefinement.SecondChartAdjoinPoint
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace GaussStableDynamics
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → AutomorphismFamily κg K a}
  {ℓA : Fin nA → ParametrizedPointMap k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTower p K a FF ℓA} {Y : PushedValuationWithFamilies X}

theorem eq_comp_inclusion_of_forall_mem_equalizerSubalgebra {A B : Subalgebra k Ω} (h : A ≤ B) (Q₀ : A →ₐ[k] Ω) (π₂ : B →ₐ[k] Ω)
    (H : ∀ z ∈ A, z ∈ equalizerSubalgebra Q₀ (π₂.comp (Subalgebra.inclusion h))) : Q₀ = π₂.comp (Subalgebra.inclusion h) := by
  ext z
  obtain ⟨hz, e⟩ := (mem_equalizerSubalgebra _ _).1 (H z z.2)
  exact e

theorem secondChartAdjoinPoint_of_mem_centerRing (Z : GaussExtension Y) (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (f : Ω) (hf : f ∈ X.C₂.R) :
    secondChartAdjoinPoint Z hGaussTupleAdjoin π ⟨f, (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) hf⟩ =
      π (Subalgebra.inclusion (centerRing_chart_le_centerSubalgebraAdjoin Z) (secondChartToFirstChartRing Z ⟨f, hf⟩)) := by
  rw [secondChartAdjoinPoint_eq_eval₂ Z hGaussTupleAdjoin π _ (MvPolynomial.C ⟨f, hf⟩) (by simp)]
  simp [secondChartPoint]

theorem secondChartAdjoinPoint_tuple (Z : GaussExtension Y) (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (i : Fin N) (h : a i ∈ secondChartAdjoin X) :
    secondChartAdjoinPoint Z hGaussTupleAdjoin π ⟨a i, h⟩ = π ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩ := by
  rw [secondChartAdjoinPoint_eq_eval₂ Z hGaussTupleAdjoin π _ (MvPolynomial.X i) (by simp)]
  simp [valuesAt]

theorem thirdChart_isMonomial_secondChart_monomialCoords (X : ChartTower p K a FF ℓA) (i : Fin X.C₂.r) : X.C₃.IsMonomial (X.C₂.x i) :=
  MonomialElements.isMonomial_of_isDominatedBy (X.h₃ true).le (MonomialElements.isMonomial_monomialCoords X.C₂ i)

theorem norm_secondChartToFirstChartRing_monomialCoords [CompleteSpace Ω] (Z : GaussExtension Y) (i : Fin X.C₂.r) :
    ‖((secondChartToFirstChartRing Z ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩ : Z.R₁.R) : Ω)‖ = ‖X.C₂.x i‖ := by
  have h3 : X.C₂.x i ∈ X.C₃.R := centerRing_secondChart_le_thirdChart X (X.C₂.x_mem i).1
  have hK : X.C₂.x i ∈ K := MonomialElements.mem_of_mem_centerRing X.C₃ h3
  let f : adjoinTuple K ![Y.u] := ⟨X.C₂.x i, (le_sup_left : K ≤ adjoinTuple K ![Y.u]) hK⟩
  rw [coe_secondChartToFirstChartRing, Z.Qb_Q f _ rfl]
  exact MonomialElements.norm_embedding_eq_of_isMonomial Y (⟨⟨X.C₂.x i, hK⟩, h3⟩ : centerSubring X.C₃) (thirdChart_isMonomial_secondChart_monomialCoords X i) f rfl

theorem norm_extendedSecondChartPoint_monomialCoords [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π) (i : Fin X.C₂.r) (f : centerSubalgebraSupAdjoin X.C₂ a)
    (hf : (f : Ω) = X.C₂.x i) : ‖extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π f‖ = ‖X.C₂.x i‖ := by
  have hS : (f : Ω) ∈ secondChartAdjoin X := by
    rw [hf]; exact (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) (X.C₂.x_mem i).1
  rw [extendedSecondChartPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ π f hS]
  have e : (⟨f, hS⟩ : secondChartAdjoin X) = ⟨X.C₂.x i,
      (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) (X.C₂.x_mem i).1⟩ :=
    Subtype.ext hf
  rw [e, secondChartAdjoinPoint_of_mem_centerRing Z hGaussTupleAdjoin π _ (X.C₂.x_mem i).1, ← norm_secondChartToFirstChartRing_monomialCoords Z i]
  have hm : Z.R₁.IsMonomial ((Subalgebra.inclusion (centerRing_chart_le_centerSubalgebraAdjoin Z) (secondChartToFirstChartRing Z ⟨X.C₂.x i, (X.C₂.x_mem i).1⟩) : centerSubalgebraSupAdjoin Z.R₁ a) : Ω) :=
    (Z.above ⟨X.C₂.x i, mem_adjoinTuple_of_mem_thirdChart Z (centerRing_secondChart_le_thirdChart X (X.C₂.x_mem i).1)⟩ (centerRing_secondChart_le_thirdChart X (X.C₂.x_mem i).1)).2.2 (thirdChart_isMonomial_secondChart_monomialCoords X i)
  exact norm_map_eq_of_isMonomial Z.R₁ (centerRing_chart_le_centerSubalgebraAdjoin Z) (inv_mem_centerSubalgebraAdjoin Z.R₁) π (fun f => (hπ.1 f).1) hπ.2 _ hm

theorem isCentredPoint_extendedSecondChartPoint [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (hπ : IsCentredPoint (centerSubalgebraSupAdjoin Z.R₁ a) Z.R₁.x π) : IsCentredPoint (centerSubalgebraSupAdjoin X.C₂ a) X.C₂.x (extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π) :=
  ⟨norm_extendedSecondChartPoint_le_one_and_lt_one hB Z hGaussTupleAdjoin hGQ π hπ, fun i f hf => norm_extendedSecondChartPoint_monomialCoords hB Z hGaussTupleAdjoin hGQ π hπ i f hf⟩

theorem eq_extendedSecondChartPoint_comp_of_liesUnder [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1)
    (π : centerSubalgebraSupAdjoin Z.R₁ a →ₐ[k] Ω) (Q₀ : centerSubalgebraSupAdjoin X.C₁ a →ₐ[k] Ω) (hU : Z.LiesUnder π Q₀) :
    Q₀ = (extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π).comp (Subalgebra.inclusion centerSubalgebraAdjoin_firstChart_le_secondChart) := by
  apply eq_comp_inclusion_of_forall_mem_equalizerSubalgebra
  refine mem_equalizerSubalgebra_of_centerSubalgebra _ _ rfl (sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_))
  · refine (mem_equalizerSubalgebra _ _).2 ⟨centerRing_firstChart_le_centerSubalgebraAdjoin X hf, ?_⟩
    have h2 : f ∈ X.C₂.R := centerRing_firstChart_le_secondChart X hf
    have hS : f ∈ secondChartAdjoin X := (le_sup_left (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a))) h2
    have l := hU.1 ⟨f, mem_adjoinTuple_of_mem_thirdChart Z (centerRing_secondChart_le_thirdChart X h2)⟩ ⟨f, centerRing_firstChart_le_centerSubalgebraAdjoin X hf⟩ ⟨_, centerRing_chart_le_centerSubalgebraAdjoin Z (extendedPoint_mem_centerRing_chart Z (centerRing_secondChart_le_thirdChart X h2))⟩ hf rfl rfl
    rw [l]
    show _ = extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π ⟨f, centerSubalgebraAdjoin_firstChart_le_secondChart (centerRing_firstChart_le_centerSubalgebraAdjoin X hf)⟩
    rw [extendedSecondChartPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ π _ hS, secondChartAdjoinPoint_of_mem_centerRing Z hGaussTupleAdjoin π f h2]
    rfl
  · rintro _ ⟨i, rfl⟩
    refine (mem_equalizerSubalgebra _ _).2 ⟨apply_mem_centerSubalgebraAdjoin X.C₁ i, ?_⟩
    have hS : a i ∈ secondChartAdjoin X := (le_sup_right (a := X.C₂.R) (b := Algebra.adjoin k (Set.range a)))
      (Algebra.subset_adjoin ⟨i, rfl⟩)
    rw [hU.2 i ⟨a i, apply_mem_centerSubalgebraAdjoin X.C₁ i⟩ ⟨a i, apply_mem_centerSubalgebraAdjoin Z.R₁ i⟩ rfl rfl]
    show _ = extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π ⟨a i, centerSubalgebraAdjoin_firstChart_le_secondChart (apply_mem_centerSubalgebraAdjoin X.C₁ i)⟩
    rw [extendedSecondChartPoint_eq_secondChartAdjoinPoint hB Z hGaussTupleAdjoin hGQ π _ hS, secondChartAdjoinPoint_tuple Z hGaussTupleAdjoin π i hS]

theorem underPointMemLevelSix [CompleteSpace Ω] (hB : IsLargeHahnField k Ω) (Z : GaussExtension Y)
    (hGaussTupleAdjoin : IsGaussTuple (normValuation Ω) (adjoinTuple (adjoinTuple K ![Y.u]) Z.b).val a 1) (hGQ : IsGaussTuple (normValuation Ω) Z.Qb.fieldRange.val a 1) :
    UnderPointMemLevelSix Z := by
  intro π Q₀ hπ hU
  rw [eq_extendedSecondChartPoint_comp_of_liesUnder hB Z hGaussTupleAdjoin hGQ π Q₀ hU]
  exact X.lev_top centerSubalgebraAdjoin_firstChart_le_secondChart _ (isCentredPoint_extendedSecondChartPoint hB Z hGaussTupleAdjoin hGQ π hπ)

end
end GaussStableDynamics
end ChartDynamics
end Desingularization.LogResolution.PushedBall
