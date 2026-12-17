import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousDecomposition
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] {n : ℕ} (G : TorusGrading k K n)

theorem eq_apply_add_of_sum_eq_sum (σ : Fin n → ℤ) {s : Finset (Fin n → ℤ)} {c : (Fin n → ℤ) → K}
    (hc : ∀ l ∈ s, c l ∈ G.pc (l + σ)) (w : (Fin n → ℤ) →₀ K) (hw : ∀ d, w d ∈ G.pc d)
    (h : ∑ l ∈ s, c l = w.sum (fun _ x => x)) : ∀ l ∈ s, c l = w (l + σ) := by
  classical
  have hI : iSupIndep (G.pc ∘ fun l => l + σ) := G.indep.comp (add_left_injective σ)
  set U := s ∪ w.support.image (fun d => d - σ) with hU
  have e1 : ∑ l ∈ U, (if l ∈ s then c l else 0) = ∑ l ∈ s, c l := by
    rw [Finset.sum_ite_mem, hU, Finset.union_inter_cancel_left]
  have e3 : ∑ l ∈ w.support.image (fun d => d - σ), w (l + σ) = ∑ l ∈ U, w (l + σ) := by
    apply Finset.sum_subset Finset.subset_union_right
    intro l _ hl
    by_contra hne
    exact hl (Finset.mem_image.2 ⟨l + σ, Finsupp.mem_support_iff.2 hne, by simp⟩)
  have e2 : ∑ l ∈ U, w (l + σ) = w.sum (fun _ x => x) := by
    rw [← e3, Finset.sum_image]
    · simp [Finsupp.sum]
    · intro x _ y _ hxy
      simpa using hxy
  have key := (iSupIndep_iff_finsetSum_eq_imp_eq _).1 hI U (fun l => if l ∈ s then c l else 0)
    (fun l => w (l + σ)) (fun l _ => ⟨by
      by_cases hl : l ∈ s
      · simpa [hl] using hc l hl
      · simp only [hl, if_false]
        exact Submodule.zero_mem _, hw _⟩) (by rw [e1, e2, h])
  intro l hl
  simpa [hl] using key l (Finset.mem_union_left _ hl)

section
variable {η : Subalgebra k K} {f : K}

theorem zero_mem_nonUnitsIn : (0 : K) ∈ nonUnitsIn η := ⟨η.zero_mem, fun h => h.2.1 rfl⟩

theorem add_mem_nonUnitsIn (hm : nonUnitsIn η = spanIn η {f}) {x y : K} (hx : x ∈ nonUnitsIn η) (hy : y ∈ nonUnitsIn η) :
    x + y ∈ nonUnitsIn η := by
  rw [hm] at hx hy ⊢
  exact Submodule.add_mem _ hx hy

theorem mul_mem_nonUnitsIn (hm : nonUnitsIn η = spanIn η {f}) {r x : K} (hr : r ∈ η) (hx : x ∈ nonUnitsIn η) :
    r * x ∈ nonUnitsIn η := by
  rw [hm] at hx ⊢
  have := Submodule.smul_mem (Submodule.span η {f}) (⟨r, hr⟩ : η) hx
  exact (by simpa [Subalgebra.smul_def] using this : r * x ∈ Submodule.span η {f})

theorem isUnitIn_mul {a b : K} (ha : IsUnitIn η a) (hb : IsUnitIn η b) : IsUnitIn η (a * b) :=
  ⟨η.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact η.mul_mem ha.2.2 hb.2.2⟩

theorem sum_mem_nonUnitsIn (hm : nonUnitsIn η = spanIn η {f}) {ι : Type*} (s : Finset ι) (g : ι → K)
    (h : ∀ i ∈ s, g i ∈ nonUnitsIn η) : ∑ i ∈ s, g i ∈ nonUnitsIn η :=
  Finset.sum_induction _ (· ∈ nonUnitsIn η) (fun _ _ => add_mem_nonUnitsIn hm) zero_mem_nonUnitsIn h

end

theorem exists_homogeneous_decomposition {A : Subalgebra k K} (hInv : G.IsHomogeneous A) {x : K} (hx : x ∈ A) :
    ∃ w : (Fin n → ℤ) →₀ K, (∀ d, w d ∈ G.pc d ∧ w d ∈ A) ∧ w.sum (fun _ x => x) = x := by
  have := hInv (show x ∈ Subalgebra.toSubmodule A from hx)
  obtain ⟨w, hw, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 this
  exact ⟨w, fun d => Submodule.mem_inf.1 (hw d), hsum⟩

theorem exists_homogeneous_unit_denominator {η A : Subalgebra k K} {f : K} (hm : nonUnitsIn η = spanIn η {f}) (hA : IsLocalizationOf A η) (hInv : G.IsHomogeneous A)
    {b : K} (hb : b ∈ η) {m : Fin n → ℤ} (hbm : b ∈ G.pc m) :
    ∃ s ∈ A, (∃ e, s ∈ G.pc e) ∧ IsUnitIn η s ∧ b * s ∈ A := by
  obtain ⟨a, ha, s, hs, hsu, rfl⟩ := hA.2 b hb
  obtain ⟨ws, hws, hss⟩ := exists_homogeneous_decomposition G hInv hs
  obtain ⟨wa, hwa, has⟩ := exists_homogeneous_decomposition G hInv ha
  simp only [Finsupp.sum] at hss has
  have hex : ∃ l ∈ ws.support, IsUnitIn η (ws l) := by
    by_contra hno
    push Not at hno
    have : s ∈ nonUnitsIn η := by
      rw [← hss]
      exact sum_mem_nonUnitsIn hm _ _ (fun l hl => ⟨hA.1 (hws l).2, hno l hl⟩)
    exact this.2 hsu
  obtain ⟨l0, hl0, hu⟩ := hex
  have hshift := eq_apply_add_of_sum_eq_sum G m (s := ws.support) (c := fun l => a / s * ws l)
    (fun l _ => by
      show a / s * ws l ∈ G.pc (l + m)
      rw [add_comm]
      exact G.mul _ _ _ _ hbm (hws l).1) wa (fun d => (hwa d).1)
    (by
      simp only [Finsupp.sum]
      rw [← Finset.mul_sum, hss, has, div_mul_cancel₀ a hsu.2.1]) l0 hl0
  refine ⟨ws l0, (hws l0).2, ⟨l0, (hws l0).1⟩, hu, ?_⟩
  rw [show a / s * ws l0 = wa (l0 + m) from hshift]
  exact (hwa _).2

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.HomogeneousDecomposition
