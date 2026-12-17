import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.GradingPieces
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BaseRestriction
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.NormSphereAxioms Set
open Classical
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {j : ℕ}

theorem zpow_mem_piece (G : TorusGrading k K j) {l} {x : K} (hx : x ∈ G.pc l) (n : ℤ) : x ^ n ∈ G.pc (n • l) := by
  have hN : ∀ n : ℕ, x ^ n ∈ G.pc (n • l) := by
    intro n
    induction n with
    | zero => simpa using G.one
    | succ n ih =>
      have := G.mul _ _ _ _ ih hx
      rwa [pow_succ, succ_nsmul]
  cases n with
  | ofNat n => simpa using hN n
  | negSucc n =>
    have := G.inv _ _ (hN (n+1))
    rw [zpow_negSucc]
    convert this using 2
    rw [negSucc_zsmul]
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] {j : ℕ}

theorem snoc_init_add_smul_eq (m : Fin (j + 1) → ℤ) :
    Fin.snoc (Fin.init m) 0 + m (Fin.last j) • (Fin.snoc (0 : Fin j → ℤ) 1 : Fin (j+1) → ℤ) = m := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp
  · simp [Fin.init]

theorem extendedGradingPiece_le (G : TorusGrading k K j) (μ : K') (G' : TorusGrading k K' (j + 1))
    (hG : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0)) (hμ : μ ∈ G'.pc (Fin.snoc 0 1))
    (m : Fin (j + 1) → ℤ) : extendedGradingPiece G μ m ≤ G'.pc m := by
  intro y hy
  simp only [extendedGradingPiece, Submodule.mem_map] at hy
  obtain ⟨z, ⟨f, hf, rfl⟩, rfl⟩ := hy
  have h1 := hG _ f hf
  have h2 := zpow_mem_piece G' hμ (m (Fin.last j))
  have := G'.mul _ _ _ _ h2 h1
  rw [(add_comm _ _).trans (snoc_init_add_smul_eq m)] at this
  simpa [IsScalarTower.coe_toAlgHom'] using this
end

end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.BaseRestriction
