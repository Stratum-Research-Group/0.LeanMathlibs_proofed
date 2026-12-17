import Desingularization.SemistableReduction.LevelSubgroups.FreeActionTrace
import Desingularization.HahnEmbedding.HahnSeriesAlgClosed
open MvPolynomial

universe u
noncomputable section
namespace Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
open Desingularization.SemistableReduction.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.SemistableReduction.AlgClosedValuedFields.UnipotentFrames Desingularization.SemistableReduction.AnalyticFrames

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {j : ℕ}
  (U : FrameSetting k p η j)

def ofBaseFieldHom : U.K' →+* U.AA where
  toFun := ofBaseField U
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

lemma norm_baseCoords_le_one (m : Fin j) : ‖((U.u m : U.K') : P)‖ ≤ 1 := by
  have hp := (Fact.out : p.Prime).pos
  exact (U.opb.2 (fun _ => 0) (fun _ => ⟨0, hp⟩)).2 m

variable (E : Subgroup (U.AA ≃+* U.AA)) (hE : (E : Set (U.AA ≃+* U.AA)).Finite)
  (hiso : ∀ δ ∈ E, IsIsometry U δ) (hm : ∀ δ ∈ E, IsCloseToIdentityOnBaseField U δ)
include hiso hm

theorem exists_invariant_ringHom_of_sumOverAutomorphisms_eq_one (hUU : Desingularization.SemistableReduction.UniversalPolydiscs.TaylorMapUniquenessDisplacement.{u} p) (hTay : Desingularization.SemistableReduction.UniversalPolydiscs.ExistsUniqueTaylorMap.{u} p) {χ : U.AA} (hχ1 : ‖(χ : P)‖ ≤ 1)
    (hχ : sumOverAutomorphisms U E hE χ = 1) : ∃ φ : U.K' →+* U.AA, (∀ δ ∈ E, ∀ g, δ (φ g) = φ g) ∧
      ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ g : U.K', ‖(φ g : P) - g‖ ≤ c * ‖(g : P)‖ := by
  classical
  haveI : CompleteSpace P := Desingularization.AbsorbingWords.HahnSeriesApproximation.completeSpace_of_sphericallyComplete U.big.sph
  haveI : CompleteSpace U.AA := U.aff.2.1.completeSpace_coe
  obtain ⟨c, hc0, hc1, hc⟩ := exists_uniform_bound_of_isCloseToIdentityOnBaseField U (automorphismFinset U E hE) (fun δ hδ => hm δ ((mem_automorphismFinset U E hE).1 hδ))
  have hι0 : ∀ x, ‖ofBaseFieldHom U x‖ ≤ ‖x‖ := fun x => le_rfl
  obtain ⟨-, hdisp⟩ := hUU ↥U.K' (Fin j) U.u U.opb ↥U.AA (ofBaseFieldHom U) hι0
  obtain ⟨T, hT, -⟩ := hTay ↥U.K' (Fin j) U.u U.opb
  let z : Fin j → U.AA := fun m => sumOverAutomorphisms U E hE (χ * ofBaseFieldHom U (U.u m)) - ofBaseFieldHom U (U.u m)
  have hz : ∀ m, ‖z m‖ ≤ c := by
    intro m
    have e : z m = ∑ δ ∈ automorphismFinset U E hE, δ χ * (δ (ofBaseFieldHom U (U.u m)) - ofBaseFieldHom U (U.u m)) := by
      calc z m = ∑ δ ∈ automorphismFinset U E hE, δ χ * δ (ofBaseFieldHom U (U.u m)) -
            ∑ δ ∈ automorphismFinset U E hE, δ χ * ofBaseFieldHom U (U.u m) := by
            simp only [z, sumOverAutomorphisms, map_mul]
            congr 1
            rw [← Finset.sum_mul]
            change _ = sumOverAutomorphisms U E hE χ * _
            rw [hχ, one_mul]
        _ = _ := by rw [← Finset.sum_sub_distrib]; simp only [mul_sub]
    rw [e]
    refine norm_sum_le_of_forall_le_of_nonneg _ _ hc0 fun δ hδ => ?_
    change ‖((δ χ * (δ (ofBaseFieldHom U (U.u m)) - ofBaseFieldHom U (U.u m)) : U.AA) : P)‖ ≤ c
    push_cast
    rw [norm_mul, hiso δ ((mem_automorphismFinset U E hE).1 hδ)]
    have h2 := (hc δ hδ (ofBaseFieldHom U (U.u m)) (U.u m).2).2
    calc ‖(χ : P)‖ * ‖((δ (ofBaseFieldHom U (U.u m)) : U.AA) : P) - ((ofBaseFieldHom U (U.u m) : U.AA) : P)‖
        ≤ 1 * (c * 1) := mul_le_mul hχ1 (h2.trans (mul_le_mul_of_nonneg_left (norm_baseCoords_le_one U m) hc0))
          (norm_nonneg _) zero_le_one
      _ = c := by ring
  obtain ⟨φ, hφu, hφc, -⟩ := hdisp inferInstance T hT z c hc0 hc1 hz
  have hφle : ∀ x, ‖φ x‖ ≤ ‖x‖ := by
    intro x
    have e : φ x = ofBaseFieldHom U x + (φ x - ofBaseFieldHom U x) := by ring
    rw [e]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl ?_)
    exact (hφc x).trans (mul_le_of_le_one_left (norm_nonneg _) hc1.le)
  obtain ⟨huniq, -⟩ := hUU ↥U.K' (Fin j) U.u U.opb ↥U.AA φ hφle
  refine ⟨φ, fun δ hδ => ?_, c, hc0, hc1, fun g => hφc g⟩
  have hδE : δ ∈ automorphismFinset U E hE := (mem_automorphismFinset U E hE).2 hδ
  have key := huniq ((δ : U.AA →+* U.AA).comp φ) c hc1 (by
    intro x
    change ‖δ (φ x) - φ x‖ ≤ c * ‖x‖
    have e : δ (φ x) - φ x = δ (φ x - ofBaseFieldHom U x) + (δ (ofBaseFieldHom U x) - ofBaseFieldHom U x) + -(φ x - ofBaseFieldHom U x) := by
      rw [map_sub]; ring
    rw [e]
    have h1 : ‖δ (φ x - ofBaseFieldHom U x)‖ ≤ c * ‖x‖ := by
      change ‖((δ (φ x - ofBaseFieldHom U x) : U.AA) : P)‖ ≤ _
      rw [hiso δ hδ]; exact hφc x
    have h2 : ‖δ (ofBaseFieldHom U x) - ofBaseFieldHom U x‖ ≤ c * ‖x‖ := (hc δ hδE (ofBaseFieldHom U x) x.2).2
    have h3 : ‖-(φ x - ofBaseFieldHom U x)‖ ≤ c * ‖x‖ := by rw [norm_neg]; exact hφc x
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le
      ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 h2)) h3)) (by
    intro m
    change δ (φ (U.u m)) = φ (U.u m)
    have : φ (U.u m) = sumOverAutomorphisms U E hE (χ * ofBaseFieldHom U (U.u m)) := by rw [hφu m]; simp [z]
    rw [this, map_sumOverAutomorphisms_of_mem U E hE hδ])
  intro g
  exact RingHom.congr_fun key g

end

end Desingularization.SemistableReduction.AnalyticFrames.InvariantSubringReduction
end
