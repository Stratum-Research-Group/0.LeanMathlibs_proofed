import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ExtendedGrading
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeSliceGeometry
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CubeDescentConditions
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.CommonCentersOfLogBlowups
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
namespace ExtendedTorusGrading
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.ExtendedGrading
universe u

section
variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']
variable {j : ℕ} {G : TorusGrading k K j} {G' : TorusGrading k K' (j + 1)} {T : K'}

theorem init_add (a b : Fin (j + 1) → ℤ) : Fin.init (a + b) = Fin.init a + Fin.init b := by
  ext i; simp [Fin.init]

theorem piece_le_extendedGradingPiece (hup : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0))
    (hTd : T ∈ G'.pc (Fin.snoc 0 1)) (hT0 : T ≠ 0) (hTa : IntermediateField.adjoin K {T} = ⊤)
    (e : Fin (j + 1) → ℤ) : G'.pc e ≤ extendedGradingPiece G T e := by
  classical
  intro x hx
  obtain ⟨z, hz, hz0, hy⟩ := exists_ne_zero_mul_mem_extendedGradedSum (G := G) hT0 hTa x
  obtain ⟨fz, hfz, hfzs⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hz
  obtain ⟨fy, hfy, hfys⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hy
  set s := fz.support.image (· + e) ∪ fy.support with hs
  have hv : ∀ m ∈ s, x * fz (m - e) ∈ G'.pc m ∧ fy m ∈ G'.pc m := by
    intro m _
    refine ⟨?_, extendedGradingPiece_le hup hTd _ (hfy m)⟩
    have h := G'.mul _ _ _ _ hx (extendedGradingPiece_le hup hTd _ (hfz (m - e)))
    have e2 : e + (m - e) = m := by abel
    rwa [e2] at h
  have h1 : ∑ m ∈ s, fz (m - e) = z := by
    rw [← hfzs, Finsupp.sum]
    rw [← Finset.sum_subset Finset.subset_union_left (fun m _ hm => ?_)]
    · rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
      simp
    · have : m - e ∉ fz.support := fun h => hm (Finset.mem_image.2 ⟨m - e, h, by abel⟩)
      simpa using this
  have h2 : ∑ m ∈ s, fy m = x * z := by
    rw [← hfys, Finsupp.sum]
    exact (Finset.sum_subset Finset.subset_union_right (fun m _ hm => by simpa using hm)).symm
  have hsum : ∑ m ∈ s, x * fz (m - e) = ∑ m ∈ s, fy m := by rw [← Finset.mul_sum, h1, h2]
  have heq := (iSupIndep_iff_finsetSum_eq_imp_eq G'.pc).1 G'.indep s _ _ hv hsum
  obtain ⟨m', hm'⟩ : ∃ m', fz m' ≠ 0 := by
    by_contra h
    push Not at h
    apply hz0
    rw [← hfzs, Finsupp.sum]
    exact Finset.sum_eq_zero fun m _ => h m
  have hm's : m' + e ∈ s :=
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.2 hm'))
  have key := heq _ hm's
  rw [add_sub_cancel_right] at key
  obtain ⟨ζ, hζm, hζ⟩ := (CubeExtension.mem_extendedGradingPiece G T).1 (hfz m')
  obtain ⟨η, hηm, hη⟩ := (CubeExtension.mem_extendedGradingPiece G T).1 (hfy (m' + e))
  rw [← hζ, ← hη] at key
  have hT' : T ^ (m' (Fin.last j)) ≠ 0 := zpow_ne_zero _ hT0
  have hζ0 : algebraMap K K' ζ ≠ 0 := by intro h; apply hm'; rw [← hζ, h, mul_zero]
  refine (CubeExtension.mem_extendedGradingPiece G T).2 ⟨η * ζ⁻¹, ?_, ?_⟩
  · have h := G.mul _ _ _ _ hηm (G.inv _ _ hζm)
    rwa [init_add, add_neg_cancel_comm] at h
  · have hl : (m' + e) (Fin.last j) = m' (Fin.last j) + e (Fin.last j) := rfl
    rw [hl, zpow_add₀ hT0] at key
    have hxz : x * algebraMap K K' ζ = T ^ e (Fin.last j) * algebraMap K K' η :=
      mul_left_cancel₀ hT' (by linear_combination key)
    rw [map_mul, map_inv₀]
    calc T ^ e (Fin.last j) * (algebraMap K K' η * (algebraMap K K' ζ)⁻¹)
        = (T ^ e (Fin.last j) * algebraMap K K' η) * (algebraMap K K' ζ)⁻¹ := by ring
      _ = (x * algebraMap K K' ζ) * (algebraMap K K' ζ)⁻¹ := by rw [hxz]
      _ = x := by rw [mul_assoc, mul_inv_cancel₀ hζ0, mul_one]

theorem piece_eq_extendedGradingPiece (hup : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G'.pc (Fin.snoc l 0))
    (hTd : T ∈ G'.pc (Fin.snoc 0 1)) (hTt : Transcendental K T) (hTa : IntermediateField.adjoin K {T} = ⊤) :
    G'.pc = extendedGradingPiece G T := by
  have hT0 : T ≠ 0 := fun h => hTt (h ▸ isAlgebraic_zero)
  funext e
  exact le_antisymm (piece_le_extendedGradingPiece hup hTd hT0 hTa e) (extendedGradingPiece_le hup hTd e)

theorem torusGrading_ext {G₁ G₂ : TorusGrading k K' (j + 1)} (h : G₁.pc = G₂.pc) : G₁ = G₂ := by
  cases G₁; cases G₂; cases h; rfl

theorem torusGrading_eq_of_extends_of_transcendental {G₁ G₂ : TorusGrading k K' (j + 1)}
    (hup₁ : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G₁.pc (Fin.snoc l 0)) (hT₁ : T ∈ G₁.pc (Fin.snoc 0 1))
    (hup₂ : ∀ l f, f ∈ G.pc l → algebraMap K K' f ∈ G₂.pc (Fin.snoc l 0)) (hT₂ : T ∈ G₂.pc (Fin.snoc 0 1))
    (hTt : Transcendental K T) (hTa : IntermediateField.adjoin K {T} = ⊤) : G₁ = G₂ :=
  torusGrading_ext ((piece_eq_extendedGradingPiece hup₁ hT₁ hTt hTa).trans (piece_eq_extendedGradingPiece hup₂ hT₂ hTt hTa).symm)
end

end ExtendedTorusGrading
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
