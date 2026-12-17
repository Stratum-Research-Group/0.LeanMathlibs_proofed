import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ToricChartIdealNorm
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TubeSupremum
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GradedPieceMonomials
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSeminorm Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u

section
variable {k K' : Type u} [CommRing k] [Field K'] [Algebra k K']

theorem pow_mem_piece_nsmul {j : ℕ} (G : TorusGrading k K' j) {l : Fin j → ℤ} {x : K'} (hx : x ∈ G.pc l) (n : ℕ) :
    x ^ n ∈ G.pc (n • l) := by
  induction n with
  | zero => simpa using G.one
  | succ n ih => rw [pow_succ, succ_nsmul]; exact G.mul _ _ _ _ ih hx

theorem prod_mem_piece_zero {j : ℕ} (G : TorusGrading k K' j) {ι : Type*} (s : Finset ι) (f : ι → K')
    (hf : ∀ i ∈ s, f i ∈ G.pc 0) : ∏ i ∈ s, f i ∈ G.pc 0 :=
  Finset.prod_induction f (fun x => x ∈ G.pc 0) (fun a b ha hb => by simpa using G.mul 0 0 a b ha hb) G.one hf

theorem zpow_mem_piece_zero {j : ℕ} (G : TorusGrading k K' j) {x : K'} (hx : x ∈ G.pc 0) (n : ℤ) : x ^ n ∈ G.pc 0 := by
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; simpa using pow_mem_piece_nsmul G hx m
  · rw [zpow_neg, zpow_natCast]; simpa using G.inv _ _ (pow_mem_piece_nsmul G hx m)

theorem biSup_eq_of_le_of_exists_ge {T : Finset K'} (g : K' → ℝ) {x : ℝ} (hx : 0 ≤ x) (h1 : ∀ f ∈ T, g f ≤ x)
    (h2 : ∃ f ∈ T, x ≤ g f) : (⨆ f ∈ T, g f) = x := by
  have hin : ∀ f, (⨆ (_ : f ∈ T), g f) ≤ x := fun f => Real.iSup_le (fun hf => h1 f hf) hx
  apply le_antisymm (Real.iSup_le hin hx)
  obtain ⟨f, hf, hle⟩ := h2
  refine hle.trans (le_ciSup_of_le ⟨x, ?_⟩ f (le_ciSup_of_le ⟨g f, ?_⟩ hf le_rfl))
  · rintro _ ⟨f', rfl⟩; exact hin f'
  · rintro _ ⟨-, rfl⟩; exact le_rfl
end

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ToricChartSupNorm
