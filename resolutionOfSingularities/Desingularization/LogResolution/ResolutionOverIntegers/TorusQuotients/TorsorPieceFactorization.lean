import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CenterIdeal
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.GradedPieceMonomials
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

theorem localSeminorm_ext {k L : Type u} [CommRing k] [Field L] [Algebra k L] {w₁ w₂ : LocalSeminorm k L} (h1 : w₁.R = w₂.R)
    (h2 : ∀ f, w₁.v f = w₂.v f) : w₁ = w₂ := by
  cases w₁
  cases w₂
  simp only at h1
  subst h1
  have : ∀ a b : L → ℝ, (∀ f, a f = b f) → a = b := fun a b h => funext h
  cases this _ _ h2
  rfl

theorem isCentredAt_of_dominates {k L : Type u} [CommRing k] [Field L] [Algebra k L] {w : LocalSeminorm k L} {R R0 : Subalgebra k L}
    (hc : w.IsCentredAt R) (hd : Dominates R R0) : w.IsCentredAt R0 :=
  ⟨le_trans hd.1 hc.1, fun f hf => ⟨(hc.2 f (hd.1 hf)).1,
    ⟨fun hlt hu => (hc.2 f (hd.1 hf)).2.mp hlt ⟨hd.1 hu.1, hu.2.1, hd.1 hu.2.2⟩,
     fun hnu => (hc.2 f (hd.1 hf)).2.mpr (hd.2 ⟨hf, hnu⟩).2⟩⟩⟩

section
variable {k K K' K'' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [Field K''] [Algebra k K''] [Algebra K K''] [Algebra K' K''] [IsScalarTower k K K'']
  [IsScalarTower k K' K''] [IsScalarTower K K' K'']

theorem exists_eq_mul_pow_of_mem_piece {F₀ : EquivariantBoundaryVariety k K 0} {l : ℕ} (X' : FrameOverBase F₀ l K') (X'' : FrameOverBase F₀ (l + 1) K'') {T : K''}
    (hv : X''.v = Fin.snoc (fun i => algebraMap K' K'' (X'.v i)) T) (hT0 : T ≠ 0) {e : Fin (l + 1) → ℤ}
    {x : K''} (hx : x ∈ X''.F.G.pc e) :
    ∃ (g : K') (n : ℕ), x = algebraMap K' K'' g * T ^ n ∨ x * T ^ n = algebraMap K' K'' g := by
  obtain ⟨h, hh⟩ := GradedPieceMonomials.exists_eq_algebraMap_mul_prod_var_of_mem_piece X'' hx
  rw [hv, Fin.prod_univ_castSucc] at hh
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hh
  set g : K' := algebraMap K K' h * ∏ i : Fin l, X'.v i ^ e (Fin.castSucc i)
  have hg : algebraMap K' K'' g =
      algebraMap K K'' h * ∏ i : Fin l, algebraMap K' K'' (X'.v i) ^ e (Fin.castSucc i) := by
    simp only [g, map_mul, map_prod, map_zpow₀, ← IsScalarTower.algebraMap_apply]
  rw [← mul_assoc, ← hg] at hh
  obtain ⟨n, hn | hn⟩ := Int.eq_nat_or_neg (e (Fin.last l))
  · refine ⟨g, n, Or.inl ?_⟩
    rw [hh, hn, zpow_natCast]
  · refine ⟨g, n, Or.inr ?_⟩
    rw [hh, hn, zpow_neg, zpow_natCast, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hT0), mul_one]
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TranscendentalExtension
