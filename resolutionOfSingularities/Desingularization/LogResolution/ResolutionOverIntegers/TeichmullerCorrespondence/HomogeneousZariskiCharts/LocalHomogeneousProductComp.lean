import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.LocalHomogeneousProduct
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalHomogeneousProduct
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart
universe u

section
variable {Λ K K' K'' : Type u} [CommRing Λ] [Field K] [Field K'] [Field K''] [Algebra Λ K] [Algebra Λ K']
  [Algebra Λ K''] [Algebra K' K''] [IsScalarTower Λ K' K'']

theorem isLocalHomogeneousProductAt_comp [FaithfulSMul Λ K'] {j j' j'' : ℕ} {G : TorusGrading Λ K j} {G' : TorusGrading Λ K' j'}
    {G'' : TorusGrading Λ K'' j''} {ι : K →ₐ[Λ] K'} {X : PointSpace Λ K} {X' : PointSpace Λ K'} {X'' : PointSpace Λ K''}
    (φ : (Fin j → ℤ) → (Fin j' → ℤ)) (φ' : (Fin j' → ℤ) → (Fin j'' → ℤ))
    (hφ : ∀ l x, x ∈ G.pc l → ι x ∈ G'.pc (φ l))
    (hφ' : ∀ l x, x ∈ G'.pc l → algebraMap K' K'' x ∈ G''.pc (φ' l))
    {A' : Subalgebra Λ K'} (hA' : IsNormalAffineChart A') (hX' : X' = spec A')
    (hLocTrivial : IsLocallyTrivialOverEveryChart G' G'' X' X'') {R' : Subalgebra Λ K'} {R'' : Subalgebra Λ K''} (hR'' : R'' ∈ X'')
    (hdom : Dominates (comapBase R'') R') (hH : IsLocalHomogeneousProductAt G G' ι X X' R') :
    IsLocalHomogeneousProductAt G G'' ((IsScalarTower.toAlgHom Λ K' K'').comp ι) X X'' R'' := by
  obtain ⟨Ach, e₁, e₂, z, h, hAch, hInvA, hAX, hind, hzh, hhB, hh0, hhg, hR'E, hEX⟩ := hH
  have hEc : IsNormalAffineChart (mixedLaurentExtensionAway ι Ach z h) := isNormalAffineChart_of_spec_subset (mixedLaurentExtensionAway_fg ι hAch.1 z h) hA' (hX' ▸ hEX) hR'E
  have hEi : G'.IsHomogeneous (mixedLaurentExtensionAway ι Ach z h) := mixedLaurentExtensionAway_isHomogeneous G G' φ ι hφ hInvA hzh hhg
  obtain ⟨h₂, l₂, e₁', e₂', z₂, hh₂E, hh₂l, hh₂0, -, hind₂, hz₂h, hR''P, hPeq⟩ :=
    hLocTrivial R'' hR'' (mixedLaurentExtensionAway ι Ach z h) R' hEc hEi hEX hR'E hdom
  obtain ⟨c, hc, n, hcn⟩ := exists_eq_mul_inv_pow_of_mem_adjoin hhB hh0 ((mixedLaurentExtensionAway_eq_adjoin ι Ach z h) ▸ hh₂E)
  set f := IsScalarTower.toAlgHom Λ K' K'' with hf
  set E := mixedLaurentExtensionAway ι Ach z h with hE
  have hc0 : c ≠ 0 := by rintro rfl; exact hh₂0 (by rw [hcn, zero_mul])
  have hch : c = h₂ * h ^ n := by rw [hcn, inv_pow]; field_simp
  set z'' : Fin ((e₁ + e₁') + (e₂ + e₂')) → K'' := Sum.elim z₂ (algebraMap K' K'' ∘ z) ∘ finAddAddEquivSumSwap e₁ e₂ e₁' e₂'
    with hz''
  set h'' : K'' := algebraMap K' K'' (h * c) with hh''
  have hzcc : ∀ i, z'' (Fin.castAdd (e₂ + e₂') (Fin.castAdd e₁' i)) = algebraMap K' K'' (z (Fin.castAdd e₂ i)) := by
    intro i; simp [hz'']
  have hzcn : ∀ i, z'' (Fin.castAdd (e₂ + e₂') (Fin.natAdd e₁ i)) = z₂ (Fin.castAdd e₂' i) := by
    intro i; simp [hz'']
  have hzl : ∀ i, z'' ((finAddAddEquivSumSwap e₁ e₂ e₁' e₂').symm (Sum.inl i)) = z₂ i := by intro i; simp [hz'']
  have hzr : ∀ i, z'' ((finAddAddEquivSumSwap e₁ e₂ e₁' e₂').symm (Sum.inr i)) = algebraMap K' K'' (z i) := by intro i; simp [hz'']
  have hB'' : ∀ x ∈ mixedLaurentExtension ι Ach z, f x ∈ mixedLaurentExtension (f.comp ι) Ach z'' := by
    intro x hx
    have hle : (mixedLaurentExtension ι Ach z).map f ≤ mixedLaurentExtension (f.comp ι) Ach z'' := by
      rw [mixedLaurentExtension, AlgHom.map_adjoin]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨t, ((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩), rfl⟩
      · exact Algebra.subset_adjoin (Or.inl (Or.inl ⟨a, ha, rfl⟩))
      · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨_, hzr i⟩))
      · refine Algebra.subset_adjoin (Or.inr ⟨Fin.castAdd e₁' i, ?_⟩)
        rw [hzcc, map_inv₀]; rfl
    exact hle ⟨x, hx, rfl⟩
  have hAdjoinInverseMapsInto : ∀ x ∈ adjoinInverse E h₂, algebraMap K' K'' x ∈ awayMixedLaurentExtension E h₂ z₂ :=
    fun x hx => Algebra.subset_adjoin (Or.inl (Or.inl ⟨x, hx, rfl⟩))
  have hEL : ∀ x ∈ E, x ∈ adjoinInverse E h₂ := fun x hx => Algebra.subset_adjoin (Or.inl hx)
  have hh₂inv : h₂⁻¹ ∈ adjoinInverse E h₂ := Algebra.subset_adjoin (Or.inr rfl)
  have hhinvE : h⁻¹ ∈ E := Algebra.subset_adjoin (Or.inr rfl)
  have hcinv : (h * c)⁻¹ ∈ adjoinInverse E h₂ := by
    rw [hch, mul_inv, mul_inv, ← inv_pow]
    exact (adjoinInverse E h₂).mul_mem (hEL _ hhinvE) ((adjoinInverse E h₂).mul_mem hh₂inv ((adjoinInverse E h₂).pow_mem (hEL _ hhinvE) _))
  have hQP : mixedLaurentExtensionAway (f.comp ι) Ach z'' h'' ≤ awayMixedLaurentExtension E h₂ z₂ := by
    refine Algebra.adjoin_le ?_
    rintro s (((⟨a, ha, rfl⟩ | ⟨k, rfl⟩) | ⟨a, rfl⟩) | hs)
    · exact hAdjoinInverseMapsInto _ (hEL _ (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))))
    · rcases hk : finAddAddEquivSumSwap e₁ e₂ e₁' e₂' k with i | i
      · have : z'' k = z₂ i := by simp [hz'', hk]
        rw [this]; exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))
      · have : z'' k = algebraMap K' K'' (z i) := by simp [hz'', hk]
        rw [this]; exact hAdjoinInverseMapsInto _ (hEL _ (Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨i, rfl⟩)))))
    · induction a using Fin.addCases with
      | left i =>
        rw [hzcc, ← map_inv₀]
        exact hAdjoinInverseMapsInto _ (hEL _ (Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, rfl⟩))))
      | right i =>
        rw [hzcn]; exact Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩)
    · rw [Set.mem_singleton_iff.1 hs, hh'', ← map_inv₀]
      exact hAdjoinInverseMapsInto _ hcinv
  have hEQ : ∀ t ∈ E, f t ∈ mixedLaurentExtensionAway (f.comp ι) Ach z'' h'' := by
    intro t ht
    have hle : E.map f ≤ mixedLaurentExtensionAway (f.comp ι) Ach z'' h'' := by
      rw [hE, mixedLaurentExtensionAway, AlgHom.map_adjoin]
      refine Algebra.adjoin_le ?_
      rintro _ ⟨t, (((⟨a, ha, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ht), rfl⟩
      · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inl ⟨a, ha, rfl⟩)))
      · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨_, hzr i⟩)))
      · refine Algebra.subset_adjoin (Or.inl (Or.inr ⟨Fin.castAdd e₁' i, ?_⟩))
        rw [hzcc, map_inv₀]; rfl
      · rw [Set.mem_singleton_iff.1 ht]
        have e : h⁻¹ = c * (h * c)⁻¹ := by field_simp
        rw [e, map_mul]
        refine Subalgebra.mul_mem _ (mixedLaurentExtension_le_away _ _ _ _ (hB'' c hc)) (Algebra.subset_adjoin (Or.inr ?_))
        rw [map_inv₀]; rfl
    exact hle ⟨t, ht, rfl⟩
  have hPQ : awayMixedLaurentExtension E h₂ z₂ ≤ mixedLaurentExtensionAway (f.comp ι) Ach z'' h'' := by
    refine Algebra.adjoin_le ?_
    rintro s ((⟨x, hx, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · have hle : (adjoinInverse E h₂).map f ≤ mixedLaurentExtensionAway (f.comp ι) Ach z'' h'' := by
        rw [adjoinInverse, AlgHom.map_adjoin]
        refine Algebra.adjoin_le ?_
        rintro _ ⟨t, ht | ht, rfl⟩
        · exact hEQ t ht
        · rw [Set.mem_singleton_iff.1 ht]
          have e : h₂⁻¹ = h ^ (n + 1) * (h * c)⁻¹ := by rw [hch]; field_simp; ring
          rw [e, map_mul, map_pow]
          refine Subalgebra.mul_mem _ (Subalgebra.pow_mem _ (mixedLaurentExtension_le_away _ _ _ _ (hB'' h hhB)) _)
            (Algebra.subset_adjoin (Or.inr ?_))
          rw [map_inv₀]; rfl
      exact hle ⟨x, hx, rfl⟩
    · exact Algebra.subset_adjoin (Or.inl (Or.inl (Or.inr ⟨_, hzl i⟩)))
    · exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨Fin.natAdd e₁ i, by rw [hzcn]⟩))
  have hkey : mixedLaurentExtensionAway (f.comp ι) Ach z'' h'' = awayMixedLaurentExtension E h₂ z₂ := le_antisymm hQP hPQ
  refine ⟨Ach, e₁ + e₁', e₂ + e₂', z'', h'', hAch, hInvA, hAX, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · letI : Algebra K K' := ι.toRingHom.toAlgebra
    letI : Algebra K K'' := (f.comp ι).toRingHom.toAlgebra
    haveI : IsScalarTower K K' K'' := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    have hx : AlgebraicIndependent K z := by
      rw [algebraicIndependent_iff]
      intro P hP
      exact hind P (by rw [MvPolynomial.aeval_def] at hP; exact hP)
    have h2 := (hx.sumElim_comp hind₂).comp _ (finAddAddEquivSumSwap e₁ e₂ e₁' e₂').injective
    intro P hP
    exact (algebraicIndependent_iff.1 h2) P (by rw [MvPolynomial.aeval_def]; exact hP)
  · intro k
    rcases hk : finAddAddEquivSumSwap e₁ e₂ e₁' e₂' k with i | i
    · have : z'' k = z₂ i := by simp [hz'', hk]
      rw [this]; exact hz₂h i
    · have : z'' k = algebraMap K' K'' (z i) := by simp [hz'', hk]
      obtain ⟨g, hg⟩ := hzh i
      rw [this]; exact ⟨φ' g, hφ' _ _ hg⟩
  · exact hB'' _ ((mixedLaurentExtension ι Ach z).mul_mem hhB hc)
  · rw [hh'']
    exact (map_ne_zero (algebraMap K' K'')).2 (mul_ne_zero hh0 hc0)
  · obtain ⟨g, hg⟩ := hhg
    have hcg : c ∈ G'.pc (l₂ + n • g) := by rw [hch]; exact G'.mul _ _ _ _ hh₂l (HomogeneousAdjoin.pow_mem_piece G' hg n)
    exact ⟨φ' (g + (l₂ + n • g)), hφ' _ _ (G'.mul _ _ _ _ hg hcg)⟩
  · rw [hkey]; exact hR''P
  · rw [hkey, hPeq]; exact fun R hR => hR.1

end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LocalHomogeneousProduct
