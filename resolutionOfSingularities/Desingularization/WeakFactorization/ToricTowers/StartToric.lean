import Desingularization.WeakFactorization.ToricCharts.InitialChart.Coordinates.ToricChartData
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.ToricTowers
open Desingularization.SemistableReduction.BallPresentations Desingularization.WeakFactorization Desingularization.WeakFactorization.ToricCharts.InitialChart

universe u

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem dominates_trans_of_dominates {A B C : Subalgebra k K} (h1 : _root_.Desingularization.LogRegularModels.Dominates A B) (h2 : _root_.Desingularization.LogRegularModels.Dominates B C) : _root_.Desingularization.LogRegularModels.Dominates A C := by
  exact ⟨h2.1.trans h1.1, h2.2.trans h1.2⟩

theorem exists_dominated_of_mem_blowup {W : _root_.Desingularization.LogRegularModels.Model k K} {J : _root_.Desingularization.LogRegularModels.IdealSheaf k K} {R : Subalgebra k K} (h : R ∈ _root_.Desingularization.LogRegularModels.normalizedBlowup W J) :
    ∃ R0 ∈ W, _root_.Desingularization.LogRegularModels.Dominates R R0 := by
  obtain ⟨R0, hR0, -, -, -, -, -, -, hdom⟩ := h
  exact ⟨R0, hR0, hdom⟩

theorem unitProjection_mem_closure_of_weight_zero {C : ToricChart k K} {R : Subalgebra k K} {D : _root_.Desingularization.LogRegularModels.IdealSheaf k K} (T : ToricPoint C R D)
    (hG : ∀ m, C.weight m = 0 → m ∈ AddSubgroup.closure C.zeroWeightCone) :
    ∀ m, C.weight m = 0 → unitProjection T m ∈ AddSubgroup.closure (T.faceMonoid : Set (Fin C.dim → ℤ)) := by
  have hface : ∀ y ∈ C.zeroWeightCone,
      unitProjection T y ∈ AddSubgroup.closure (T.faceMonoid : Set (Fin C.dim → ℤ)) := by
    intro y hy
    obtain ⟨a, ha, b, hb, rfl⟩ := AddSubmonoid.mem_sup.mp (T.zeroWeightCone_subset hy)
    rw [map_add, (unitProjection_eq_zero_of_mem_closure T hb).1, add_zero,
      unitProjection_of_apply_eq_zero T (T.faceMonoid_apply_freeCoords a ha)]
    exact AddSubgroup.subset_closure ha
  have hle : AddSubgroup.closure C.zeroWeightCone ≤
      (AddSubgroup.closure (T.faceMonoid : Set (Fin C.dim → ℤ))).comap (unitProjection T) :=
    (AddSubgroup.closure_le _).mpr hface
  intro m hm
  exact hle (hG m hm)

end

private lemma isLocalSubalgebra_localizationAt_of_isPrime {k K : Type u} [Field k] [Field K] [Algebra k K]
    (A : Subalgebra k K) (p : Ideal A) (hp : p.IsPrime) :
    SemistableReduction.BirationalAlgebra.IsLocalSubalgebra (LogRegularModels.localizationAt A p) := by
  have hone : (1 : A) ∉ p := p.ne_top_iff_one.mp hp.ne_top
  have hne : ∀ s : A, s ∉ p → (s : K) ≠ 0 := by
    intro s hs h0
    apply hs
    have : s = 0 := Subtype.ext h0
    rw [this]
    exact p.zero_mem
  have hA : ∀ a : A, (a : K) ∈ LogRegularModels.localizationAt A p := fun a =>
    Algebra.subset_adjoin (Or.inl a.2)
  have hinv : ∀ s : A, s ∉ p → (s : K)⁻¹ ∈ LogRegularModels.localizationAt A p := fun s hs =>
    Algebra.subset_adjoin (Or.inr ⟨s, hs, rfl⟩)
  have hfrac : ∀ x ∈ LogRegularModels.localizationAt A p, ∃ a s : A, s ∉ p ∧ x = a / s := by
    intro x hx
    unfold LogRegularModels.localizationAt at hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with hx | ⟨b, hb, rfl⟩
      · exact ⟨⟨x, hx⟩, 1, hone, by simp⟩
      · exact ⟨1, b, hb, by simp⟩
    | algebraMap r =>
      exact ⟨algebraMap k A r, 1, hone, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, s, hs, rfl⟩ := hx
      obtain ⟨a', s', hs', rfl⟩ := hy
      refine ⟨a * s' + s * a', s * s', fun h => (hp.mem_or_mem h).elim hs hs', ?_⟩
      rw [div_add_div _ _ (hne s hs) (hne s' hs')]
      norm_cast
    | mul x y _ _ hx hy =>
      obtain ⟨a, s, hs, rfl⟩ := hx
      obtain ⟨a', s', hs', rfl⟩ := hy
      refine ⟨a * a', s * s', fun h => (hp.mem_or_mem h).elim hs hs', ?_⟩
      rw [div_mul_div_comm]
      norm_cast
  unfold SemistableReduction.BirationalAlgebra.IsLocalSubalgebra LogRegularModels.IsUnitIn
  intro x hx
  obtain ⟨a, s, hs, rfl⟩ := hfrac x hx
  by_cases ha : a ∈ p
  · right
    have hsa : s - a ∉ p := fun h => hs (by simpa using p.add_mem h ha)
    have h1 : (1 : K) - a / s = ((s - a : A) : K) / s := by
      push_cast
      rw [sub_div, div_self (hne s hs)]
    rw [h1]
    refine ⟨?_, div_ne_zero (hne _ hsa) (hne s hs), ?_⟩
    · rw [div_eq_mul_inv]
      exact mul_mem (hA _) (hinv s hs)
    · rw [inv_div, div_eq_mul_inv]
      exact mul_mem (hA s) (hinv _ hsa)
  · left
    refine ⟨?_, div_ne_zero (hne a ha) (hne s hs), ?_⟩
    · rw [div_eq_mul_inv]
      exact mul_mem (hA a) (hinv s hs)
    · rw [inv_div, div_eq_mul_inv]
      exact mul_mem (hA s) (hinv a ha)

theorem start_toric (k : Type u) [Field k] [PerfectField k] (hA : WeightIdealLocal' k) (hG : ChartGeneration k) :
    InitialToric k := by
  intro K L _ _ _ _ S hS
  have hS0 := hS
  unfold WallSideData.Admissible at hS
  obtain ⟨hsign, -, -, hchart, hcham, hres, -⟩ := hS
  unfold IsChamberResolution at hres
  obtain ⟨-, -, -, -, ⟨J, -, hY, -⟩, -, hpts⟩ := hres
  unfold WallSideData.LiesOver WallSideData.ToricEverywhere
  refine ⟨fun R hR => ?_, fun x hx R hR hRx => ?_⟩
  · rw [hY] at hR
    obtain ⟨R0, hR0, hd⟩ := exists_dominated_of_mem_blowup hR
    obtain ⟨x, hx, hd'⟩ := hcham R0 hR0
    exact ⟨x, hx, dominates_trans_of_dominates hd hd'⟩
  · obtain ⟨hC, hN, -⟩ := hchart x hx
    have hW : S.wallSpace.minus = S.chamber ∨ S.wallSpace.plus = S.chamber := by
      unfold WallSideData.chamber
      split_ifs <;> simp
    have hs : S.sign = 1 ∧ S.wallSpace.plus = S.chamber ∨ S.sign = -1 ∧ S.wallSpace.minus = S.chamber := by
      unfold WallSideData.chamber
      rcases hsign with h | h
      · exact Or.inl ⟨h, by rw [if_pos h]⟩
      · exact Or.inr ⟨h, by rw [if_neg (by rw [h]; decide)]⟩
    obtain ⟨T, ⟨a, b, e, he⟩, hT⟩ := hpts _ _ S.wallSpace hW R hR x hx hRx (S.chamberIndex x) hC
    obtain ⟨κ, hκ, hfree, hcone, ⟨j0, hj0, hunit⟩, hideal, -⟩ := hT S.sign hs
    have hC' := hC
    unfold ToricChart.IsChartAt at hC'
    obtain ⟨-, -, -, hwa, -⟩ := hC'
    unfold ToricChart.WeightsAdmissible at hwa
    obtain ⟨-, ⟨c, hc⟩, -⟩ := hwa
    unfold ToricChart.IsNormalized at hN
    obtain ⟨-, -, hN⟩ := hN
    have hgen := hG K L S.fieldMap _ _ S.wallSpace x (S.chamberIndex x) hx hC
    have hspec := T.mem_spec
    have hspec' := hspec
    unfold LogRegularModels.spec at hspec'
    obtain ⟨p, hp, hRp⟩ := hspec'
    have hle : (S.chamberIndex x).adjoinMonomials
        ↑(T.faceMonoid ⊔ AddSubmonoid.closure (T.freeGenerator '' ↑T.freeCoords)) ≤ R := by
      intro y hy
      rw [hRp]
      exact Algebra.subset_adjoin (Or.inl hy)
    have hloc : SemistableReduction.BirationalAlgebra.IsLocalSubalgebra R := by
      rw [hRp]
      exact isLocalSubalgebra_localizationAt_of_isPrime _ p hp
    have hch := hA K L S hS0 x hx R hloc hRx (S.sign * S.bound)
    have hideal' : chartWeightIdeal (S.chamberIndex x) (S.sign * ↑S.bound) R =
        LogRegularModels.spanIn R {(S.chamberIndex x).monomial (S.sign • κ)} := hch.symm.trans hideal
    exact ⟨Coordinates.toToricChartData
      (Coordinates.mk T a b e he c hc (unitProjection_mem_closure_of_weight_zero T hgen))
      hspec hle S.bound S.sign hsign κ hκ hfree hcone j0 hj0 (fun h => (hN j0 h).1) hunit hideal'⟩

end Desingularization.WeakFactorization.ToricTowers
