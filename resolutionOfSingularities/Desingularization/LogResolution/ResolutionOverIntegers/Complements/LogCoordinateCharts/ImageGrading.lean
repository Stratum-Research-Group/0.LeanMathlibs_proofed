import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.HomogeneousNonUnitsClosure
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LocalizationAtPoint
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousDecomposition
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {k K L : Type u} [CommRing k] [Field K] [Algebra k K] [Field L] [Algebra k L] {n : ℕ} (G : TorusGrading k K n)
  (η : Subalgebra k K) (ρ : η →ₐ[k] L)

def imagePiece (l : Fin n → ℤ) : Submodule k L :=
  ((G.pc l).comap η.val.toLinearMap).map ρ.toLinearMap

theorem mem_imagePiece {l : Fin n → ℤ} {z : L} : z ∈ imagePiece G η ρ l ↔ ∃ x : η, (x : K) ∈ G.pc l ∧ ρ x = z := by
  simp [imagePiece, Submodule.mem_map, Submodule.mem_comap]

theorem map_mem_iSup_imagePiece {A : Subalgebra k K} (hAη : A ≤ η) (hInv : G.IsHomogeneous A) (a : η) (ha : (a : K) ∈ A) :
    ρ a ∈ ⨆ l, imagePiece G η ρ l := by
  classical
  obtain ⟨w, hw, hsum⟩ := exists_homogeneous_decomposition G hInv ha
  have e : a = ∑ d ∈ w.support, (⟨w d, hAη (hw d).2⟩ : η) := Subtype.ext (by
    rw [← hsum]; simp [Finsupp.sum])
  rw [e, map_sum]
  exact Submodule.sum_mem _ (fun d _ => Submodule.mem_iSup_of_mem d ((mem_imagePiece G η ρ).2 ⟨_, (hw d).1, rfl⟩))

variable {G η ρ}

noncomputable def imageGrading {A : Subalgebra k K} {f : K} (hm : nonUnitsIn η = spanIn η {f}) (hA : IsLocalizationOf A η)
    (hInv : G.IsHomogeneous A)
    (hhom : ∀ a ∈ A, a ∈ nonUnitsIn η → a ∈ AddSubmonoid.closure {x | x ∈ A ∧ x ∈ nonUnitsIn η ∧ ∃ l, x ∈ G.pc l})
    (hsurj : Function.Surjective ρ) (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : K)) : TorusGrading k L n where
  pc := imagePiece G η ρ
  one := (mem_imagePiece G η ρ).2 ⟨1, by simpa using G.one, map_one ρ⟩
  mul := by
    intro l l' x y hx hy
    obtain ⟨a, ha, rfl⟩ := (mem_imagePiece G η ρ).1 hx
    obtain ⟨b, hb, rfl⟩ := (mem_imagePiece G η ρ).1 hy
    exact (mem_imagePiece G η ρ).2 ⟨a * b, by simpa using G.mul _ _ _ _ ha hb, map_mul ρ a b⟩
  inv := by
    intro l x hx
    obtain ⟨a, ha, rfl⟩ := (mem_imagePiece G η ρ).1 hx
    by_cases h0 : ρ a = 0
    · rw [h0, inv_zero]; exact Submodule.zero_mem _
    · have hu : IsUnitIn η (a : K) := by simpa using mt (hker a).2 h0
      let b : η := ⟨(a : K)⁻¹, hu.2.2⟩
      have hab : a * b = 1 := Subtype.ext (by simp [b, mul_inv_cancel₀ hu.2.1])
      have hρ : ρ a * ρ b = 1 := by rw [← map_mul, hab, map_one]
      rw [← eq_inv_of_mul_eq_one_right hρ]
      exact (mem_imagePiece G η ρ).2 ⟨b, G.inv _ _ ha, rfl⟩
  indep := by
    classical
    rw [iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero]
    intro s v hv hsum
    have hpre : ∀ i ∈ s, ∃ x : η, (x : K) ∈ G.pc i ∧ ρ x = v i := fun i hi => (mem_imagePiece G η ρ).1 (hv i hi)
    choose! x hx hxv using hpre
    have hρs : ρ (∑ i ∈ s, x i) = 0 := by
      rw [map_sum, ← hsum]; exact Finset.sum_congr rfl (fun i hi => hxv i hi)
    have hN : ((∑ i ∈ s, x i : η) : K) ∈ nonUnitsIn η := ⟨Subtype.prop _, (hker _).1 hρs⟩
    rw [show ((∑ i ∈ s, x i : η) : K) = ∑ i ∈ s, (x i : K) by simp] at hN
    have key := mem_nonUnitsIn_of_sum_mem_nonUnitsIn G hm hA hInv hhom s (fun i => (x i : K)) (fun i hi => ⟨(x i).2, hx i hi⟩) hN
    intro i hi
    rw [← hxv i hi]
    exact (hker _).2 (key i hi).2
  frac := by
    intro z
    obtain ⟨x, rfl⟩ := hsurj z
    obtain ⟨a, ha, s, hs, hsu, hxe⟩ := hA.2 x x.2
    let a' : η := ⟨a, hA.1 ha⟩
    let s' : η := ⟨s, hA.1 hs⟩
    have hs0 : ρ s' ≠ 0 := fun h => (hker s').1 h hsu
    have hxs : x * s' = a' := Subtype.ext (by
      show (x : K) * s = a
      rw [hxe, div_mul_cancel₀ a hsu.2.1])
    refine ⟨ρ a', map_mem_iSup_imagePiece G η ρ hA.1 hInv a' ha, ρ s', map_mem_iSup_imagePiece G η ρ hA.1 hInv s' hs, hs0, ?_⟩
    rw [eq_div_iff hs0, ← map_mul, hxs]

theorem imageGrading_piece {A : Subalgebra k K} {f : K} (hm : nonUnitsIn η = spanIn η {f}) (hA : IsLocalizationOf A η)
    (hInv : G.IsHomogeneous A)
    (hhom : ∀ a ∈ A, a ∈ nonUnitsIn η → a ∈ AddSubmonoid.closure {x | x ∈ A ∧ x ∈ nonUnitsIn η ∧ ∃ l, x ∈ G.pc l})
    (hsurj : Function.Surjective ρ) (hker : ∀ x : η, ρ x = 0 ↔ ¬ IsUnitIn η (x : K)) (l : Fin n → ℤ) :
    (imageGrading hm hA hInv hhom hsurj hker).pc l = imagePiece G η ρ l := rfl

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousDecomposition
