import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.BaseChangeToTensorQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.ToricChartBaseChangeRelations
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.RegularDescent.AdicCompletionNoetherian
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.CompletedBaseChangeChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.SubalgebraToricChart
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.LogLiftBalls.StrictChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToroidalChart
universe u
open scoped TensorProduct BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace ToricBaseChange
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization

section
variable {r : ℕ}

def restrictAddZero (v : Fin (r + 0) → ℤ) : Fin r → ℤ := fun i => v (Fin.castAdd 0 i)

theorem restrictAddZero_appendZeroAddHom (a : Fin r → ℤ) : restrictAddZero (LaurentLocalization.appendZeroAddHom r 0 a) = a := by
  funext i
  show Fin.append a (0 : Fin 0 → ℤ) (Fin.castAdd 0 i) = a i
  exact Fin.append_left a 0 i

theorem appendZeroAddHom_restrictAddZero (v : Fin (r + 0) → ℤ) : LaurentLocalization.appendZeroAddHom r 0 (restrictAddZero v) = v := by
  rw [appendZeroAddHom_apply]
  have h := append_castAdd_natAdd (l := 0) v
  have h0 : (fun j : Fin 0 => v (Fin.natAdd r j)) = 0 := funext fun j => j.elim0
  rw [h0] at h
  exact h

theorem restrictAddZero_nsmul (n : ℕ) (v : Fin (r + 0) → ℤ) : restrictAddZero (n • v) = n • restrictAddZero v := rfl

variable (Q' : AddSubmonoid (Fin r → ℤ))

theorem mem_map_appendZeroAddHom_iff (v : Fin (r + 0) → ℤ) : v ∈ Q'.map (LaurentLocalization.appendZeroAddHom r 0) ↔ restrictAddZero v ∈ Q' := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    rw [restrictAddZero_appendZeroAddHom]
    exact hq
  · intro h
    exact ⟨_, h, appendZeroAddHom_restrictAddZero v⟩

theorem isToric_map_appendZeroAddHom (hQ'T : IsToric Q') : IsToric (Q'.map (LaurentLocalization.appendZeroAddHom r 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · exact hQ'T.1.map (LaurentLocalization.appendZeroAddHom r 0)
  · intro a n hn ha
    rw [mem_map_appendZeroAddHom_iff] at ha ⊢
    rw [restrictAddZero_nsmul] at ha
    exact hQ'T.2.1 _ n hn ha
  · rw [eq_top_iff]
    intro v _
    rw [← appendZeroAddHom_restrictAddZero v]
    have h1 : restrictAddZero v ∈ AddSubgroup.closure (Q' : Set (Fin r → ℤ)) := by
      rw [hQ'T.2.2]
      exact AddSubgroup.mem_top _
    have h2 := AddSubgroup.mem_map_of_mem (LaurentLocalization.appendZeroAddHom r 0) h1
    rw [AddMonoidHom.map_closure] at h2
    exact h2

theorem isInterior_map_appendZeroAddHom {α : Fin r → ℤ} (hα' : IsInterior Q' α) : IsInterior (Q'.map (LaurentLocalization.appendZeroAddHom r 0)) (Fin.append α 0) := by
  refine ⟨⟨α, hα'.1, rfl⟩, ?_⟩
  rintro a ⟨q0, hq0, rfl⟩
  obtain ⟨n, hn⟩ := hα'.2 q0 hq0
  exact ⟨n, ⟨n • α - q0, hn, by rw [map_sub, map_nsmul]; rfl⟩⟩

def restrictAddZeroSubmonoidHom : Q'.map (LaurentLocalization.appendZeroAddHom r 0) →+ Q' where
  toFun v := ⟨restrictAddZero (v : Fin (r + 0) → ℤ), (mem_map_appendZeroAddHom_iff Q' _).mp v.2⟩
  map_zero' := rfl
  map_add' _ _ := rfl

end

open Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.ToricBaseChange Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.LaurentLocalization in
theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts.toricChartBaseChangeRelations (Λ : Type u) [CommRing Λ] [IsLocalRing Λ] (hL : FlatOfFlatModRegularElement.{u})
    (hRP : ∀ (p : ℕ) [Fact p.Prime], FormallyEtaleOfRelativelyPerfect.{u, u} p) (hCR : ∀ (p : ℕ) [Fact p.Prime], AdicCompletionIsRelativelyPerfect.{u} p)
    (hFL : FormallyEtaleOfFormallyEtaleModNilpotent.{u, u, u}) : ToricChartBaseChangeRelations Λ := by
  intro p _ κ _ _ red ee mm sb t ph hB K _ _ _ A r Q Q' e α hpu T hQ'T hQQ' hα' W _ θ χ hc s a hrel
  classical
  set Q'' := Q'.map (LaurentLocalization.appendZeroAddHom r 0) with hQ''
  have hQ : ∀ q ∈ Q, Fin.append q 0 ∈ Q'' := fun q hq => ⟨q, hQQ' hq, rfl⟩
  let tt : Fin 0 → Kˣ := fun i => i.elim0
  have ht : AlgebraicIndependent K (fun i => (tt i : K)) := algebraicIndependent_empty_type
  let emb : Q' → Q'' := fun q => ⟨LaurentLocalization.appendZeroAddHom r 0 q, q, q.2, rfl⟩
  let x : TensorSubalgebra T hQ := ∑ q ∈ s, tensorIncludeLeft T hQ (AddMonoidAlgebra.single (emb q) 1) * tensorIncludeRight T hQ (a q)
  have hmu : tensorToField T hQ tt x = 0 := by
    rw [map_sum, ← hrel]
    refine Finset.sum_congr rfl (fun q _ => ?_)
    rw [map_mul, tensorToField_tensorIncludeLeft, tensorToField_tensorIncludeRight, monoidAlgebraLift_single, extendedFieldMonomial_ofAdd]
    show unitMonomial (appendUnits e tt) (Fin.append (q : Fin r → ℤ) 0) * _ = _
    rw [unitMonomial_appendUnits_append_zero]
    rfl
  have hx : x = 0 := eq_zero_of_tensorToField_eq_zero T hQ (isToric_map_appendZeroAddHom Q' hQ'T) (isInterior_map_appendZeroAddHom Q' hα') tt (toricFPairFlatOverMonoidAlgebra hL)
    adicCompletionNoetherian (hRP p) (hCR p) hFL ht x hmu
  let χ2 : Multiplicative Q'' →* W := χ.comp (AddMonoidHom.toMultiplicative (restrictAddZeroSubmonoidHom Q'))
  have hχ2 : ∀ q : Q', χ2 (Multiplicative.ofAdd (emb q)) = χ (Multiplicative.ofAdd q) := by
    intro q
    show χ (Multiplicative.ofAdd (restrictAddZeroSubmonoidHom Q' (emb q))) = _
    congr 2
    exact Subtype.ext (restrictAddZero_appendZeroAddHom _)
  let L := tensorLift T hQ (monoidAlgebraLift χ2) θ (fun q => by
    rw [monoidAlgebraLift_single]
    show χ (Multiplicative.ofAdd (restrictAddZeroSubmonoidHom Q' (appendZeroSubmonoidHom hQ q))) = θ (subalgebraMonomial T (Multiplicative.ofAdd q))
    have e1 : restrictAddZeroSubmonoidHom Q' (appendZeroSubmonoidHom hQ q) = ⟨(q : Fin r → ℤ), hQQ' q.2⟩ := Subtype.ext (restrictAddZero_appendZeroAddHom _)
    rw [e1]
    exact hc q q.2 _)
  have h1 := congrArg L hx
  rw [map_zero, map_sum] at h1
  rw [← h1]
  refine Finset.sum_congr rfl (fun q _ => ?_)
  rw [map_mul, tensorLift_tensorIncludeLeft, tensorLift_tensorIncludeRight, monoidAlgebraLift_single, hχ2]

end ToricBaseChange
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
