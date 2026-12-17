import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.HomogeneousOutside
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] {j : ℕ}

theorem exists_isHomogeneousOutside_of_mem_piece {G : TorusGrading Λ K j} {A : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime) (hA : G.IsHomogeneous A)
    {y : K} {d : Fin j → ℤ} (hy : y ∈ G.pc d) (hyR : y ∈ localizationAt A P) : ∃ s, IsHomogeneousOutside G A P s ∧ y ∈ adjoinInverse A s := by
  classical
  obtain ⟨a, b, hb, hab⟩ := (mem_localizationAt_iff hP).1 hyR
  obtain ⟨S, c, hc, -, hbS⟩ := exists_homogeneous_decomposition_of_mem_homogeneousPart G (P := Subalgebra.toSubmodule A) (hA b.2)
  have hyc : ∀ l ∈ S, y * c l ∈ A := by
    have key := mem_of_sum_mem_of_le_homogeneousPart G (N := Subalgebra.toSubmodule A) hA (S.map (addRightEmbedding d))
      (fun m => y * c (m - d))
      (fun m => by
        have h := G.mul d (m - d) y (c (m - d)) hy (hc _).1
        rwa [show d + (m - d) = m by abel] at h)
      (by
        rw [Finset.sum_map]
        simp only [addRightEmbedding_apply, add_sub_cancel_right]
        rw [← Finset.mul_sum, ← hbS, hab, div_mul_cancel₀ _ (coe_ne_zero_of_not_mem hb)]
        exact a.2)
    intro l hl
    have := key (l + d) (Finset.mem_map_of_mem _ hl)
    simpa using this
  have hex : ∃ l ∈ S, ∃ h : c l ∈ A, (⟨c l, h⟩ : A) ∉ P := by
    by_contra hno
    push Not at hno
    apply hb
    have : b = ∑ l ∈ S, (⟨c l, (hc l).2⟩ : A) := Subtype.ext (by rw [hbS]; simp)
    rw [this]
    exact Ideal.sum_mem _ fun l hl => hno l hl _
  obtain ⟨l, hl, hcA, hcP⟩ := hex
  refine ⟨c l, ⟨hcA, hcP, l, (hc l).1⟩, ?_⟩
  have h0 : c l ≠ 0 := coe_ne_zero_of_not_mem hcP
  have : y = (y * c l) * (c l)⁻¹ := by field_simp
  rw [this]
  exact mul_mem (le_adjoinInverse _ _ (hyc l hl)) (inv_mem_adjoinInverse _ _)

theorem exists_isHomogeneousOutside_of_mem_of_le {G : TorusGrading Λ K j} {A A' : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime)
    (hA : G.IsHomogeneous A) (hA' : G.IsHomogeneous A') (hle : A' ≤ localizationAt A P) {x : K} (hx : x ∈ A') :
    ∃ s, IsHomogeneousOutside G A P s ∧ x ∈ adjoinInverse A s := by
  refine Submodule.iSup_induction (motive := fun x => ∃ s, IsHomogeneousOutside G A P s ∧ x ∈ adjoinInverse A s) _ (hA' hx) ?_
    ⟨1, isHomogeneousOutside_one hP, zero_mem _⟩ ?_
  · intro l y hy
    obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hy
    exact exists_isHomogeneousOutside_of_mem_piece hP hA h1 (hle h2)
  · rintro x y ⟨s, hs, hxs⟩ ⟨t, ht, hyt⟩
    have hst : s * t ≠ 0 := mul_ne_zero hs.ne_zero ht.ne_zero
    exact ⟨s * t, hs.mul hP ht, add_mem (adjoinInverse_le_adjoinInverse_mul_of_mem_right ht.1 hst hxs) (adjoinInverse_le_adjoinInverse_mul_of_mem_left hs.1 hst hyt)⟩

theorem exists_isHomogeneousOutside_forall_mem_finset {G : TorusGrading Λ K j} {A : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime) (T : Finset K)
    (hT : ∀ x ∈ T, ∃ s, IsHomogeneousOutside G A P s ∧ x ∈ adjoinInverse A s) : ∃ s, IsHomogeneousOutside G A P s ∧ ∀ x ∈ T, x ∈ adjoinInverse A s := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, isHomogeneousOutside_one hP, by simp⟩
  | insert x T _ ih =>
    obtain ⟨s, hs, hTs⟩ := ih fun y hy => hT y (Finset.mem_insert_of_mem hy)
    obtain ⟨t, ht, hxt⟩ := hT x (Finset.mem_insert_self _ _)
    have hst : s * t ≠ 0 := mul_ne_zero hs.ne_zero ht.ne_zero
    refine ⟨s * t, hs.mul hP ht, fun y hy => ?_⟩
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact adjoinInverse_le_adjoinInverse_mul_of_mem_left hs.1 hst hxt
    · exact adjoinInverse_le_adjoinInverse_mul_of_mem_right ht.1 hst (hTs y hy)

theorem exists_isHomogeneousOutside_le_adjoinInverse {G : TorusGrading Λ K j} {A A' : Subalgebra Λ K} {P : Ideal A} (hP : P.IsPrime)
    (hA : G.IsHomogeneous A) (hA'c : IsNormalAffineChart A') (hA' : G.IsHomogeneous A') (hle : A' ≤ localizationAt A P) :
    ∃ s, IsHomogeneousOutside G A P s ∧ A' ≤ adjoinInverse A s := by
  obtain ⟨T, hT⟩ := hA'c.1
  have hTA : ∀ x ∈ T, x ∈ A' := fun x hx => hT ▸ Algebra.subset_adjoin hx
  obtain ⟨s, hs, hTs⟩ := exists_isHomogeneousOutside_forall_mem_finset hP T fun x hx => exists_isHomogeneousOutside_of_mem_of_le hP hA hA' hle (hTA x hx)
  exact ⟨s, hs, hT ▸ Algebra.adjoin_le fun x hx => hTs x hx⟩

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.HomogeneousOutside
