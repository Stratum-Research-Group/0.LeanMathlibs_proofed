import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.TorsorBlowups.LaurentMonomialsOfDegree
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.BihomogeneousDegreePieces
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm
universe u

theorem zpow_mem_piece_snoc {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] {j : ℕ} {G' : TorusGrading k K' (j + 1)} {T : K'}
    (hTd : T ∈ G'.pc (Fin.snoc 0 1)) (n : ℤ) : T ^ n ∈ G'.pc (Fin.snoc 0 n) := by
  have hN : ∀ m : ℕ, T ^ m ∈ G'.pc (Fin.snoc 0 (m : ℤ)) := by
    intro m
    induction m with
    | zero => rw [pow_zero, Nat.cast_zero, snoc_zero_zero]; exact G'.one
    | succ m ih =>
      have := G'.mul _ _ _ _ ih hTd
      rw [snoc_add_snoc, add_zero] at this
      rw [pow_succ, Nat.cast_succ]; exact this
  rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
  · rw [zpow_natCast]; exact hN m
  · have := G'.inv _ _ (hN m)
    rw [neg_snoc, neg_zero] at this
    rw [zpow_neg, zpow_natCast]; exact this

variable (k : Type u) [CommRing k]

theorem weightIdealMonomialOfMonomialsOfLe : WeightIdealMonomialOfMonomialsOfLe k := by
  intro K K' _ _ _ _ _ _ _ _ j G G' T π' R₀ R' Gh hT hTa hup hTd hPt hGh hTm hB hML l
  classical
  have hT0 : T ≠ 0 := fun h => hT (h ▸ isAlgebraic_zero)
  set S : Set K' := (algebraMap K K') '' Gh ∪ {T} with hSdef
  set B₀ : Subalgebra k K' := mapToExtensionField (K' := K') R₀ with hB₀
  have hBK : ∀ b ∈ B₀, b ∈ degreePiece (K := K) T 0 := by
    intro b hb
    obtain ⟨a, -, rfl⟩ := Subalgebra.mem_map.1 hb
    exact ⟨a, by simp⟩
  have hS : ∀ χ ∈ laurentMonomials S, ∃ a, χ ∈ degreePiece (K := K) T a := fun χ hχ => by
    obtain ⟨-, ⟨a, ha, -⟩, -⟩ := ne_zero_and_isBihomogeneous_of_mem_laurentMonomials (G := G) hT0 hup hTd hGh hTm hχ
    exact ⟨a, ha⟩
  have hLoc : IsLocalSubalgebra R' := by
    obtain ⟨A, -, hR⟩ := hPt
    exact (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_spec_iff.1 hR).1
  have hNU : ∀ (s : Finset ℤ) (x : ℤ → K'), (∀ n ∈ s, x n ∈ nonUnitsIn R') → ∑ n ∈ s, x n ∈ nonUnitsIn R' := by
    intro s x hx
    rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.spanIn_nonUnitsIn_eq hLoc]
    change _ ∈ Submodule.span R' (nonUnitsIn R')
    exact Submodule.sum_mem _ fun n hn => Submodule.subset_span (hx n hn)
  have hMdNU : ∀ m, ∀ y ∈ spanLaurentMonomialsOfDegree K T S R' B₀ m, (∀ χ ∈ laurentMonomialsOfDegree K T S R' m, χ ∈ nonUnitsIn R') → y ∈ nonUnitsIn R' := by
    intro m y hy hall
    rw [← Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.spanIn_nonUnitsIn_eq hLoc]
    change y ∈ Submodule.span R' (nonUnitsIn R')
    induction hy using Submodule.span_induction with
    | mem x hx => exact Submodule.subset_span (hall x hx)
    | zero => exact Submodule.zero_mem _
    | add a b _ _ ha hb => exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      rw [Subalgebra.smul_def, smul_eq_mul]
      exact Submodule.smul_mem _ (⟨(c : K'), hB c.2⟩ : R') ha
  refine Set.Subset.antisymm ?_ ?_
  swap
  · intro x hx
    exact (Submodule.span_le.2 (by intro y hy; exact hy.1)) hx
  intro x hx
  refine (Submodule.span_le (p := Submodule.span R' (weightIdeal G' l R' ∩ boundaryMonoid π' R'))).2 ?_ hx
  rintro f ⟨hfR, d, hfd⟩
  have hfl : f ∈ degreePiece (K := K) T l := by
    have h1 := G'.mul _ _ _ _ hfd (zpow_mem_piece_snoc hTd (-l))
    rw [snoc_add_snoc, add_zero, add_neg_cancel] at h1
    obtain ⟨c, hc⟩ := gradingWeightZeroMemRange k K K' j G G' T hT hTa hup hTd d _ h1
    refine ⟨c, ?_⟩
    rw [hc, mul_assoc, ← zpow_add₀ hT0, neg_add_cancel, zpow_zero, mul_one]
  obtain ⟨s, hs, t, ht, htU, hfst⟩ := hML.1 f hfR
  obtain ⟨ft, hft, hfts⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (mem_iSup_spanLaurentMonomialsOfDegree_of_mem_adjoin hT0 hS ht)
  obtain ⟨fs, hfs, hfss⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 (mem_iSup_spanLaurentMonomialsOfDegree_of_mem_adjoin hT0 hS hs)
  have hft_eq : f * t = s := by rw [hfst, div_mul_cancel₀ _ htU.2.1]
  have hcomp : ∀ n, f * ft n = fs (n + l) := by
    set U := ft.support.image (· + l) ∪ fs.support with hU
    have hx : ∀ m ∈ U, f * ft (m - l) - fs m ∈ degreePiece (K := K) T m := by
      intro m _
      obtain ⟨c, hc⟩ := mul_mem_degreePiece_add hT0 hfl (mem_degreePiece_of_mem_spanLaurentMonomialsOfDegree hT0 hBK (hft (m - l)))
      obtain ⟨c', hc'⟩ := mem_degreePiece_of_mem_spanLaurentMonomialsOfDegree hT0 hBK (hfs m)
      refine ⟨c - c', ?_⟩
      rw [hc, hc', map_sub, sub_mul, show l + (m - l) = m by ring]
    have hsum : ∑ m ∈ U, (f * ft (m - l) - fs m) = 0 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h1 : ∑ m ∈ U, ft (m - l) = t := by
        rw [← hfts, Finsupp.sum]
        rw [← Finset.sum_subset Finset.subset_union_left (fun m _ hm => ?_)]
        · rw [Finset.sum_image (fun a _ b _ h => by simpa using h)]
          simp
        · have : m - l ∉ ft.support := fun h => hm (Finset.mem_image.2 ⟨m - l, h, by abel⟩)
          simpa using this
      have h2 : ∑ m ∈ U, fs m = s := by
        rw [← hfss, Finsupp.sum]
        exact (Finset.sum_subset Finset.subset_union_right (fun m _ hm => by simpa using hm)).symm
      rw [h1, h2, hft_eq, sub_self]
    intro n
    by_cases hn : n + l ∈ U
    · have := eq_zero_of_sum_mem_degreePiece_eq_zero hT U (fun m => f * ft (m - l) - fs m) hx hsum (n + l) hn
      simp only [add_sub_cancel_right, sub_eq_zero] at this
      exact this
    · have h1 : ft n = 0 := by
        by_contra h
        exact hn (Finset.mem_union_left _ (Finset.mem_image.2 ⟨n, Finsupp.mem_support_iff.2 h, rfl⟩))
      have h2 : fs (n + l) = 0 := by
        by_contra h
        exact hn (Finset.mem_union_right _ (Finsupp.mem_support_iff.2 h))
      rw [h1, h2, mul_zero]
  have hftR : ∀ n, ft n ∈ R' := fun n => mem_of_mem_spanLaurentMonomialsOfDegree hB (hft n)
  obtain ⟨n, hnU⟩ : ∃ n, IsUnitIn R' (ft n) := by
    by_contra h
    have h' : ∀ n, ¬ IsUnitIn R' (ft n) := fun n hn => h ⟨n, hn⟩
    have : t ∈ nonUnitsIn R' := by
      rw [← hfts, Finsupp.sum]
      exact hNU _ _ fun n _ => ⟨hftR n, h' n⟩
    exact this.2 htU
  obtain ⟨ν, hνL, hνU⟩ : ∃ ν ∈ laurentMonomialsOfDegree K T S R' n, IsUnitIn R' ν := by
    by_contra h
    have h' : ∀ χ ∈ laurentMonomialsOfDegree K T S R' n, ¬ IsUnitIn R' χ := fun χ hχ hU => h ⟨χ, hχ, hU⟩
    exact (hMdNU n _ (hft n) fun χ hχ => ⟨hχ.2.1, h' χ hχ⟩).2 hnU
  have hfeq : f = fs (n + l) * (ft n)⁻¹ := by
    rw [← hcomp n, mul_assoc, mul_inv_cancel₀ hnU.2.1, mul_one]
  rw [hfeq]
  have hν0 : ν ≠ 0 := hνU.2.1
  have htn0 : ft n ≠ 0 := hnU.2.1
  have hc : ν * (ft n)⁻¹ ∈ R' := mul_mem hνU.1 hnU.2.2
  have key : ∀ y ∈ spanLaurentMonomialsOfDegree K T S R' B₀ (n + l), y * (ft n)⁻¹ ∈ Submodule.span R' (weightIdeal G' l R' ∩ boundaryMonoid π' R') := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem χ hχ =>
      have hq : χ / ν ∈ weightIdeal G' l R' ∩ boundaryMonoid π' R' := by
        have hqR : χ / ν ∈ R' := by rw [div_eq_mul_inv]; exact mul_mem hχ.2.1 hνU.2.2
        have hqL : χ / ν ∈ laurentMonomials S := div_mem_laurentMonomials hχ.1 hνL.1 hν0
        obtain ⟨hq0, ⟨a, ha, d', hd'⟩, hqM⟩ := ne_zero_and_isBihomogeneous_of_mem_laurentMonomials (G := G) hT0 hup hTd hGh hTm hqL
        have hql : χ / ν ∈ degreePiece (K := K) T l := by
          have := mul_mem_degreePiece_add hT0 hχ.2.2 (inv_mem_degreePiece_neg hT0 hνL.2.2)
          rwa [← div_eq_mul_inv, show n + l + -n = l by ring] at this
        have hal := eq_of_mem_degreePiece_of_mem_degreePiece hT hq0 ha hql
        rw [hal] at hd'
        exact ⟨Submodule.subset_span ⟨hqR, d', hd'⟩, hqM hqR⟩
      have e1 : χ * (ft n)⁻¹ = ν * (ft n)⁻¹ * (χ / ν) := by field_simp
      rw [e1]
      exact Submodule.smul_mem _ (⟨ν * (ft n)⁻¹, hc⟩ : R') (Submodule.subset_span hq)
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha =>
      rw [Subalgebra.smul_def, smul_eq_mul, mul_assoc]
      exact Submodule.smul_mem _ (⟨(c : K'), hB c.2⟩ : R') ha
  exact key _ (hfs (n + l))

end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.TorsorBlowupToricForm.BihomogeneousDegreePieces
