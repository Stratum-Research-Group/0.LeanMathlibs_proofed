import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.CompositeValuationRing
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization
universe u

variable {Λ : Type u} [CommRing Λ]

theorem snoc_zero_zero (n : ℕ) : (Fin.snoc (α := fun _ => ℤ) (0 : Fin n → ℤ) 0 : Fin (n + 1) → ℤ) = 0 := by
  ext i; refine Fin.lastCases ?_ (fun a => ?_) i <;> simp

theorem snoc_single_zero_eq_single_castSucc {n : ℕ} (a : Fin n) :
    (Fin.snoc (α := fun _ => ℤ) (Pi.single a (1 : ℤ)) 0 : Fin (n + 1) → ℤ) = Pi.single a.castSucc 1 := by
  ext i; refine Fin.lastCases ?_ (fun b => ?_) i
  · simp [Fin.castSucc_ne_last]
  · simp [Pi.single_apply, Fin.castSucc_inj]

theorem snoc_zero_one_eq_single_last (n : ℕ) :
    (Fin.snoc (α := fun _ => ℤ) (0 : Fin n → ℤ) 1 : Fin (n + 1) → ℤ) = Pi.single (Fin.last n) 1 := by
  ext i; refine Fin.lastCases ?_ (fun b => ?_) i
  · simp
  · simp [Fin.castSucc_ne_last]

theorem mem_piece_zero_of_rank_zero {K : Type u} [Field K] [Algebra Λ K] (G : TorusGrading Λ K 0) (x : K) : x ∈ G.pc 0 := by
  obtain ⟨a, ha, b, hb, -, rfl⟩ := G.frac x
  have e : ∀ l : Fin 0 → ℤ, l = 0 := fun l => funext (fun i => i.elim0)
  have hsup : (⨆ l, G.pc l) = G.pc 0 := by
    apply le_antisymm
    · exact iSup_le (fun l => by rw [e l])
    · exact le_iSup G.pc 0
  rw [hsup] at ha hb
  have := G.mul _ _ _ _ ha (G.inv _ _ hb)
  rw [div_eq_mul_inv]; simpa using this

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.TorusGradingExtension
