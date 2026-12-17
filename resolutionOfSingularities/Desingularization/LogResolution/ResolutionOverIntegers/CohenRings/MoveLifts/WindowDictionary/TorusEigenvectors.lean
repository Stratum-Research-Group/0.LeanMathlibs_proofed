import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.WindowDictionary.GaussNormOfWords
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer

open MvPowerSeries Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas

universe u

namespace TorusGaussNorm

section
variable {k K : Type u} [Field k] [Field K] [Algebra k K]

def IsTorusEigenvector (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation k K) (x : K) : Prop := ∃ c : MvPowerSeries (Fin q.N) ℤ, q.τ x = C x * map (Int.castRingHom K) c

def CoeffIsTorusEigenvectorOfMixedPresentation (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k] : Prop :=
  ∀ (K : Type u) [Field K] [Algebra k K] {j : ℕ} (F : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusVarietyWithBoundary k K j) (D : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.MixedChartData F) (i : D.ι)
    (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation k K), (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (D.CA i) D.T q ∨ Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.IsMixedTaylorPresentation (D.CB i) D.T q) →
    ∀ f : K, IsTorusEigenvector D.tor f → ∀ d, IsTorusEigenvector D.tor (coeff d (q.τ f))

theorem isTorusEigenvector_of_mem_component {j : ℕ} (G : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.TorusGrading k K j) (q : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.LocalPresentation k K) (hq : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.IsTorusPresentation G q)
    {l : Fin j → ℤ} {g : K} (hg : g ∈ G.pc l) :
    IsTorusEigenvector q g := by
  obtain ⟨-, -, h, hτ⟩ := hq
  set Pm : MvPowerSeries (Fin q.N) ℤ := ∏ i : Fin q.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat
  set Pp : MvPowerSeries (Fin q.N) ℤ := ∏ i : Fin q.N, (1 + X i) ^ (l (Fin.cast h i)).toNat
  have hc0 : constantCoeff Pm = ((1 : ℤˣ) : ℤ) := by simp [Pm, map_prod]
  refine ⟨Pp * invOfUnit Pm 1, ?_⟩
  have hm : map (Int.castRingHom K) Pm * map (Int.castRingHom K) (invOfUnit Pm 1) = 1 := by
    rw [← map_mul, mul_invOfUnit Pm 1 hc0, map_one]
  have e1 : map (Int.castRingHom K) Pm = ∏ i : Fin q.N, (1 + X i) ^ (-l (Fin.cast h i)).toNat := by
    simp [Pm, map_prod]
  have e2 : map (Int.castRingHom K) Pp = ∏ i : Fin q.N, (1 + X i) ^ (l (Fin.cast h i)).toNat := by
    simp [Pp, map_prod]
  have key := hτ l g hg
  rw [← e1, ← e2] at key
  calc q.τ g = q.τ g * (map (Int.castRingHom K) Pm * map (Int.castRingHom K) (invOfUnit Pm 1)) := by
        rw [hm, mul_one]
    _ = C g * map (Int.castRingHom K) Pp * map (Int.castRingHom K) (invOfUnit Pm 1) := by
        rw [← mul_assoc, key]
    _ = C g * map (Int.castRingHom K) (Pp * invOfUnit Pm 1) := by rw [map_mul, mul_assoc]

theorem toFun_zero (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint k K) : w.v 0 = 0 :=
  (w.supp 0 w.R.zero_mem).2 (fun h => h.2.1 rfl)

theorem toFun_mul_intCast_le (w : Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations.SeminormPoint k K) (g : K) (n : ℤ) : w.v (g * (n : K)) ≤ w.v g := by
  have hn : (n : K) = algebraMap k K (n : k) := by simp
  by_cases hg : g ∈ w.R
  · have hnR : (n : K) ∈ w.R := by rw [hn]; exact w.R.algebraMap_mem _
    rw [w.mul g hg _ hnR]
    have h1 : w.v (n : K) ≤ 1 := by rw [hn]; exact w.triv _
    calc w.v g * w.v (n : K) ≤ w.v g * 1 := mul_le_mul_of_nonneg_left h1 (w.nonneg g)
      _ = w.v g := mul_one _
  · by_cases h0 : (n : K) = 0
    · rw [h0, mul_zero, toFun_zero]; exact w.nonneg g
    · have hnot : g * (n : K) ∉ w.R := by
        intro hm
        apply hg
        have hinv : (n : K)⁻¹ ∈ w.R := by
          rw [hn, ← map_inv₀]; exact w.R.algebraMap_mem _
        have := w.R.mul_mem hm hinv
        rwa [mul_assoc, mul_inv_cancel₀ h0, mul_one] at this
      rw [w.junk _ hnot]; exact w.nonneg g

end

end TorusGaussNorm

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltIdealTransfer
