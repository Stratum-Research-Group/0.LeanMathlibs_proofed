import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.LogResolution.PushedValuations.PushedParameterConditions
import Desingularization.LogResolution.StableChartRefinement.GaussExtensionOfAdjoinTuple
import Desingularization.LogResolution.StableChartRefinement.InductionLevelAppend
import Desingularization.LogResolution.StableChartRefinement.CenterSubalgebraSupAdjoin
import Desingularization.LogResolution.StableChartRefinement.FieldRangeEquiv
import Desingularization.LogResolution.StableChartRefinement.MovedGround
import Desingularization.LogResolution.StableChartRefinement.FlowConfigurationAppend
import Desingularization.LogResolution.StableChartRefinement.PushedParameterNorms
import Desingularization.LogResolution.StableChartRefinement.GaussTupleSubtuple
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.ThickLocalMonomialization
import Desingularization.LogResolution.FFiniteResolution.HenselFunctions.GaussTuples.GaussVariableCorank
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.LogResolution.PushedBall.ChartCast Desingularization.LogResolution.PushedBall.PushedRefinement
namespace AdjoinGaussTuple
variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {κg : Subfield Ω}

theorem corank_adjoinTuple_of_isGaussTuple [Desingularization.LogResolution.IsPerfectPrimeField k] [IsAlgClosed Ω] (hB : IsLargeHahnField k Ω) :
    ∀ (m : ℕ) (K : IntermediateField k Ω) (b : Fin m → Ω) (r : Fin m → ℝ≥0), (∀ i, r i ≠ 0) →
      IsGaussTuple (normValuation Ω) K.val b r → IsSmallFiniteTypeOverGround κg K → HasLocalMonomialization κg (normValuation Ω) K →
      corank κg (adjoinTuple K b) = corank κg K := by
  intro m
  induction m with
  | zero =>
    intro K b r _ _ _ _
    rw [ChartCast.adjoinTuple_zero]
  | succ m ih =>
    intro K b r hr hG hE hU
    have hT := WeightedGaussTupleHead.isGaussTuple_tail hG
    have h2 := ih K (Fin.tail b) (Fin.tail r) (fun i => hr i.succ) hT hE hU
    obtain ⟨h1, h1u, -⟩ := ChartCast.isSmallFiniteTypeOverGround_adjoinTuple_of_isGaussTuple (κg := κg) (normValuation_algebraMap_eq_one hB) m K (Fin.tail b) (Fin.tail r)
      (fun i => hr i.succ) hT hE hU
    have hg : IsGaussVariable (normValuation Ω) (adjoinTuple K (Fin.tail b)) (b 0) := WeightedGaussTupleHead.isGaussVariable_head_of_ne_zero hG (hr 0)
    rw [ChartCast.adjoinTuple_succ, corank_sup_adjoin_eq_of_isGaussVariable h1 h1u hg, h2]

theorem algebraicIndependent_append_of_isGaussTuple {K₀ L : IntermediateField k Ω} {j m : ℕ} {T₀ : Fin j → Ω} {b : Fin m → Ω}
    {r : Fin m → ℝ≥0} (hadj : adjoinTuple K₀ T₀ = L) (hAI : AlgebraicIndependent K₀ T₀) (hb : IsGaussTuple (normValuation Ω) L.val b r)
    (hr : ∀ i, 0 < r i) : AlgebraicIndependent K₀ (Fin.append T₀ b) := by
  have hR : ∀ z : Algebra.adjoin K₀ (Set.range T₀),
      algebraMap (Algebra.adjoin K₀ (Set.range T₀)) Ω z ∈ L := by
    rintro ⟨z, hz⟩
    show z ∈ L
    rw [← hadj]
    induction hz using Algebra.adjoin_induction with
    | mem x hx => obtain ⟨i, rfl⟩ := hx; exact ChartCast.apply_mem_adjoinTuple K₀ T₀ i
    | algebraMap c => exact ChartCast.mem_adjoinTuple_of_mem K₀ T₀ c.2
    | add x y _ _ hx hy => exact add_mem hx hy
    | mul x y _ _ hx hy => exact mul_mem hx hy
  have hy : AlgebraicIndependent (Algebra.adjoin K₀ (Set.range T₀)) b :=
    Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization.algebraicIndependent_of_isGaussTuple L hR Subtype.val_injective hb hr
  have hs := hAI.sumElim hy
  refine (algebraicIndependent_equiv' (finSumFinEquiv.symm.trans (Equiv.sumComm _ _)) ?_).2 hs
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp

theorem isSmall_sup_adjoinTuple {M₀ F L : IntermediateField k Ω} (hM : IsSmall M₀)
    (hF : IsSmall F) (hL : IsSmall L) {N e : ℕ} (a : Fin N → Ω) (x : Fin e → Ω) :
    IsSmall (M₀ ⊔ adjoinTuple (adjoinTuple F a) x ⊔ L : IntermediateField k Ω) :=
  (hM.sup ((hF.adjoinTuple a).adjoinTuple x)).sup hL

theorem centerSubalgebra_sup_adjoin_range_eq (S : Set Ω) (u : Ω) {m : ℕ} (b : Fin m → Ω) (Sg : Subalgebra k Ω)
    (h : (Sg : Set Ω) = centerSubalgebra (normValuation Ω) (Algebra.adjoin k S ⊔ Algebra.adjoin k {u})) :
    (centerSubalgebra (normValuation Ω) (Sg ⊔ Algebra.adjoin k (Set.range b)) : Set Ω) =
      centerSubalgebra (normValuation Ω) (Algebra.adjoin k S ⊔ Algebra.adjoin k (insert u (Set.range b))) := by
  rw [StabilizingChartTheoremCorankSucc.centerSubalgebraSupAdjoin Sg _ h (Set.range b), sup_assoc, ← Algebra.adjoin_union, ← Set.insert_eq]
  rfl

theorem exists_flowConfiguration_of_eq_adjoinTuple {K₀' F : IntermediateField k Ω} {J N' n₁ m : ℕ} {T₁ : Fin J → Ω} {a' : Fin N' → Ω}
    (h : adjoinTuple K₀' T₁ = F)
    (FF : Fin n₁ → AutomorphismFamily κg F a') (grp : ∀ t, (FF t).HasGroupLaw) (tori : ∀ i, ∃ t, (FF t).IsTorusAction K₀' T₁ i)
    (Ax : Fin m → FormalFlow F) (var : Fin m → Fin J) (fam : Fin m → Fin n₁) (par : Fin m → Fin N')
    (isAx : ∀ l, IsFlowFamily (Ax l) (T₁ (var l)) (par l) (FF (fam l))) (var_norm : ∀ l, ‖T₁ (var l)‖₊ = (Ax l).radius)
    (V : Set (Fin J)) (var_mem : ∀ l, var l ∈ V)
    (fix_vars : ∀ l, ∀ i ∈ V, ∀ f : F, (f : Ω) = T₁ i → (Ax l).τ f = PowerSeries.C f)
    (semi : ∀ t, ∀ i ∈ V, (FF t).IsSemiInvariant (T₁ i)) (axG : ∀ l, (Ax l).IsAffineOver κg) :
    ∃ (St : FlowConfiguration κg K₀' J T₁ N' a' n₁) (em : Fin St.m ≃ Fin m), (∀ t, (St.family t).g = (FF t).g) ∧
      (∀ l, St.var l = var (em l) ∧ (St.Ax l).cap = (Ax (em l)).cap ∧ (St.Ax l).radius = (Ax (em l)).radius ∧
        (St.Ax l).Sg = (Ax (em l)).Sg ∧
        (∀ e (f : F) (f' : adjoinTuple K₀' T₁), (f : Ω) = f' → (St.Ax l).coeff e f' = (Ax (em l)).coeff e f) ∧
        (∀ (f : F) (f' : adjoinTuple K₀' T₁), (f : Ω) = f' → (Ax (em l)).τ f = PowerSeries.C f →
          (St.Ax l).τ f' = PowerSeries.C f')) ∧ (∀ l, ¬ St.rigid l) ∧ St.V = V := by
  subst h
  refine ⟨⟨FF, grp, tori, m, Ax, var, fam, par, isAx, var_norm, V, var_mem, fix_vars, semi,
     fun _ => False, fun _ h => h.elim, axG⟩, Equiv.refl _, fun _ => rfl,
     fun l => ⟨rfl, rfl, rfl, rfl, fun e f f' hf => ?_, fun f f' hf hτ => ?_⟩, fun _ h => h, rfl⟩
  · obtain rfl : f = f' := Subtype.ext hf
    rfl
  · obtain rfl : f = f' := Subtype.ext hf
    exact hτ

end AdjoinGaussTuple
end Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.GaussTupleMonomialization
