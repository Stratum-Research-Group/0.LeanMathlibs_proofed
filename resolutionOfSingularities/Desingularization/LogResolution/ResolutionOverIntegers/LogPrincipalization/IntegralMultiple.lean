import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.ProjectiveChart
import Desingularization.LogResolution.ResolutionOverIntegers.LogPrincipalization.BlowupFrameLogPrincipalization
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalizedBlowupCharts
namespace Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.QuasiProjectiveNormalizedBlowup
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Polynomial
universe u

section
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem exists_mul_isIntegral {A A' : Subalgebra k K} (E : Submonoid K) (hE : ∀ e ∈ E, e ∈ A)
    (hA' : ∀ c ∈ A', ∃ e ∈ E, e * c ∈ A) {x : K} (hx : IsIntegral A' x) : ∃ e ∈ E, IsIntegral A (e * x) := by
  classical
  obtain ⟨p, hpm, hp⟩ := hx
  have hc : ∀ i, ∃ e ∈ E, e * ((p.coeff i : A') : K) ∈ A := fun i => hA' _ (p.coeff i).2
  choose ee hee hmem using hc
  set n := p.natDegree
  set e : K := ∏ i ∈ Finset.range n, ee i with he_def
  have heE : e ∈ E := Submonoid.prod_mem _ (fun i _ => hee i)
  set pK : K[X] := p.map (algebraMap A' K)
  have hpKm : pK.Monic := hpm.map _
  have hnK : pK.natDegree = n := hpm.natDegree_map _
  have hlc : pK.coeff n = 1 := by
    have := hpKm.leadingCoeff
    rwa [leadingCoeff, hnK] at this
  have hroot : eval₂ (RingHom.id K) x pK = 0 := by
    rw [eval₂_map]
    simpa [aeval_def] using hp
  set q := scaleRoots pK e
  have hq0 : eval₂ (RingHom.id K) (e * x) q = 0 := by
    have := scaleRoots_eval₂_eq_zero (RingHom.id K) (s := e) hroot
    simpa using this
  have hqm : q.Monic := by
    rw [Monic, leadingCoeff, natDegree_scaleRoots, coeff_scaleRoots, hnK, Nat.sub_self, pow_zero,
      mul_one]
    exact hlc
  have hlift : q ∈ lifts (algebraMap A K) := by
    rw [lifts_iff_coeff_lifts]
    intro i
    rw [coeff_scaleRoots, hnK]
    rcases lt_trichotomy i n with h | h | h
    · have hsplit : e = ee i * ∏ j ∈ (Finset.range n).erase i, ee j := by
        rw [he_def, ← Finset.mul_prod_erase _ _ (Finset.mem_range.2 h)]
      have hni : n - i = (n - i - 1) + 1 := by omega
      have key : pK.coeff i * e ^ (n - i) =
          (ee i * ((p.coeff i : A') : K)) * (∏ j ∈ (Finset.range n).erase i, ee j) *
            e ^ (n - i - 1) := by
        rw [hni, pow_succ, hsplit]
        simp only [pK, coeff_map]
        simp [Subalgebra.algebraMap_eq]
        ring
      rw [key]
      exact ⟨⟨_, A.mul_mem (A.mul_mem (hmem i) (A.prod_mem fun j _ => hE _ (hee j)))
        (A.pow_mem (hE _ heE) _)⟩, rfl⟩
    · subst h
      rw [hlc, Nat.sub_self, pow_zero, mul_one]
      exact ⟨1, by simp⟩
    · rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
      exact ⟨0, by simp⟩
  obtain ⟨q', hq'map, -, hq'm⟩ := lifts_and_natDegree_eq_and_monic hlift hqm
  refine ⟨e, heE, q', hq'm, ?_⟩
  have h2 : eval₂ (algebraMap A K) (e * x) q' =
      eval₂ (RingHom.id K) (e * x) (q'.map (algebraMap A K)) := by
    rw [eval₂_map]
    rfl
  rw [h2, hq'map]
  exact hq0

end
end Desingularization.LogResolution.ExistenceOfResolution.LogPrincipalization.QuasiProjectiveNormalizedBlowup
