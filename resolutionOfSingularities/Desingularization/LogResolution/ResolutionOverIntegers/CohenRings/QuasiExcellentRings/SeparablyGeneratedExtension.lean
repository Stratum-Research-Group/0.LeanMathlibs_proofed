import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.QuasiExcellentRings.GeometricRegularityCriteria
universe u

open TensorProduct IntermediateField Polynomial

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.GeometricRegularity

theorem isSeparable_of_coeff_mem {F W : Type*} [Field F] [Field W] [Algebra F W] (E : IntermediateField F W)
    (q : W[X]) (hq : q.Separable) (hcoef : ∀ n, q.coeff n ∈ E) (a : W) (ha : q.eval a = 0) (hq0 : q ≠ 0) :
    IsSeparable E a := by
  obtain ⟨g, hg⟩ := (mem_lifts q).1 ((lifts_iff_coeff_lifts (f := algebraMap E W) q).2
    (fun n => ⟨⟨_, hcoef n⟩, rfl⟩))
  have hgs : g.Separable := by rw [← separable_map (algebraMap E W), hg]; exact hq
  have hag : aeval a g = 0 := by rw [aeval_def, eval₂_eq_eval_map, hg, ha]
  exact hgs.of_dvd (minpoly.dvd E a hag)

theorem existsFiniteExtensionSeparablyGenerated : ExistsFiniteExtensionSeparablyGenerated.{u} := by
  intro k K _ _ _ hfg
  classical
  obtain ⟨T, hT⟩ := hfg
  let W := AlgebraicClosure K
  let A : Finset W := T.image (algebraMap K W)
  let Pk := perfectClosure k W
  let M : IntermediateField Pk W := adjoin Pk (A : Set W)
  have : Algebra.EssFiniteType Pk M := essFiniteType_iff.2 ⟨A, rfl⟩
  obtain ⟨s, hs, hsep⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField Pk M
  let n := Fintype.card s
  let σ := Fintype.equivFin s
  let x : Fin n → W := fun i => (((σ.symm i : s) : M) : W)
  have hx : AlgebraicIndependent Pk x :=
    (hs.1.comp σ.symm σ.symm.injective).map' (f := M.val) Subtype.val_injective
  have himg : (M.val '' (s : Set M)) = Set.range x := by
    ext y; constructor
    · rintro ⟨z, hz, rfl⟩; exact ⟨σ ⟨z, hz⟩, by simp [x]⟩
    · rintro ⟨i, rfl⟩; exact ⟨_, (σ.symm i).2, rfl⟩
  let E := adjoin Pk (Set.range x)
  have hsepA : ∀ a ∈ A, IsSeparable E a := by
    intro a ha
    have haM : a ∈ M := subset_adjoin _ _ ha
    let L0 := adjoin Pk (s : Set M)
    have h1 : IsSeparable L0 (⟨a, haM⟩ : M) := Algebra.IsSeparable.isSeparable L0 _
    let q' : M[X] := (minpoly L0 (⟨a, haM⟩ : M)).map (algebraMap L0 M)
    refine isSeparable_of_coeff_mem E (q'.map (M.val : M →+* W)) ((show (minpoly L0 (⟨a, haM⟩ : M)).Separable from h1).map.map) ?_ a ?_ ?_
    · intro m
      rw [coeff_map, coeff_map]
      have : (M.val (algebraMap L0 M ((minpoly L0 (⟨a, haM⟩ : M)).coeff m))) ∈ L0.map M.val :=
        (mem_map L0).2 ⟨_, ((minpoly L0 (⟨a, haM⟩ : M)).coeff m).2, rfl⟩
      rwa [adjoin_map, himg] at this
    · have h0 : q'.eval (⟨a, haM⟩ : M) = 0 := by
        rw [eval_map, ← aeval_def, minpoly.aeval]
      have := congrArg (M.val : M →+* W) h0
      rwa [map_zero, ← eval₂_hom, ← eval_map] at this
    · exact (Polynomial.map_ne_zero (Polynomial.map_ne_zero (minpoly.ne_zero h1.isIntegral)))
  let qa : W → W[X] := fun a => (minpoly E a).map (algebraMap E W)
  have hxi : ∀ i, ∃ U : Finset W, (U : Set W) ⊆ (Pk : Set W) ∪ (A : Set W) ∧ x i ∈ adjoin k (U : Set W) := by
    intro i
    have : x i ∈ M.restrictScalars k := ((σ.symm i : s) : M).2
    rw [restrictScalars_adjoin] at this
    exact exists_finset_of_mem_adjoin this
  have hca : ∀ a : W, ∀ m : ℕ, ∃ U : Finset W,
      (U : Set W) ⊆ (Pk : Set W) ∪ Set.range x ∧ (qa a).coeff m ∈ adjoin k (U : Set W) := by
    intro a m
    have : (qa a).coeff m ∈ E.restrictScalars k := by
      rw [coeff_map]; exact ((minpoly E a).coeff m).2
    rw [restrictScalars_adjoin] at this
    exact exists_finset_of_mem_adjoin this
  choose Ux hUx using hxi
  choose Uc hUc using hca
  let B : Finset W := ((Finset.univ.biUnion Ux) ∪
    (A.biUnion fun a => (qa a).support.biUnion (Uc a))).filter (· ∈ Pk)
  have hBP : ∀ b ∈ B, b ∈ Pk := fun b hb => (Finset.mem_filter.1 hb).2
  let kF := adjoin k (B : Set W)
  have key : ∀ (U : Finset W) (S : Set W), (U : Set W) ⊆ (Pk : Set W) ∪ S → (∀ u ∈ U, u ∈ Pk → u ∈ B) →
      ∀ y ∈ adjoin k (U : Set W), y ∈ adjoin kF S := by
    intro U S hU hUB y hy
    have : y ∈ (adjoin kF S).restrictScalars k := by
      rw [restrictScalars_adjoin]
      refine adjoin_le_iff.2 ?_ hy
      intro u hu
      rcases hU hu with h | h
      · exact subset_adjoin _ _ (Or.inl (subset_adjoin k _ (hUB u hu h)))
      · exact subset_adjoin _ _ (Or.inr h)
    exact this
  have hc' : ∀ a ∈ A, ∀ m, (qa a).coeff m ∈ adjoin kF (Set.range x) := by
    intro a ha m
    by_cases hm : m ∈ (qa a).support
    · exact key (Uc a m) _ (hUc a m).1 (fun u hu hP => Finset.mem_filter.2
        ⟨Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_biUnion.2 ⟨m, hm, hu⟩⟩), hP⟩)
        _ (hUc a m).2
    · rw [Polynomial.notMem_support_iff.1 hm]; exact zero_mem _
  let E0F := adjoin kF (Set.range x)
  have hsep' : ∀ a ∈ A, IsSeparable E0F a := by
    intro a ha
    refine isSeparable_of_coeff_mem E0F (qa a) (show (minpoly E a).Separable from hsepA a ha).map
      (hc' a ha) a ?_ (Polynomial.map_ne_zero (minpoly.ne_zero (hsepA a ha).isIntegral))
    rw [eval_map, ← aeval_def, minpoly.aeval]
  have hBint : ∀ b ∈ (B : Set W), IsIntegral k b := by
    intro b hb
    have : IsIntegral k (⟨b, hBP b hb⟩ : Pk) := Algebra.IsIntegral.isIntegral _
    exact isIntegral_iff.1 this
  have : Algebra.IsAlgebraic k kF := isAlgebraic_adjoin hBint
  have hxk : AlgebraicIndependent k x := hx.restrictScalars (algebraMap k Pk).injective
  have hxF : AlgebraicIndependent kF x := hxk.extendScalars kF
  have hfin1 : FiniteDimensional k kF := finiteDimensional_adjoin hBint
  have : IsScalarTower k E0F W := IsScalarTower.of_algebraMap_eq (fun r => rfl)
  let K3 := adjoin E0F (A : Set W)
  have hsep3 : Algebra.IsSeparable E0F K3 := (isSeparable_adjoin_iff_isSeparable _ _).2 hsep'
  have hfin3 : FiniteDimensional E0F K3 := finiteDimensional_adjoin (fun a ha => (hsep' a ha).isIntegral)
  have hmem : ∀ y : K, algebraMap K W y ∈ K3 := by
    intro y
    have hy : y ∈ adjoin k (T : Set K) := hT ▸ mem_top
    have h1 : algebraMap K W y ∈ (adjoin k (T : Set K)).map (IsScalarTower.toAlgHom k K W) :=
      (mem_map _).2 ⟨y, hy, rfl⟩
    rw [adjoin_map] at h1
    have h2 : adjoin k (IsScalarTower.toAlgHom k K W '' (T : Set K)) ≤ K3.restrictScalars k := by
      refine adjoin_le_iff.2 ?_
      rintro _ ⟨t, ht, rfl⟩
      exact subset_adjoin E0F _ (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_coe.1 ht)))
    exact h2 h1
  let φ : K →+* K3 := (algebraMap K W).codRestrict K3 hmem
  let _ : Algebra K K3 := φ.toAlgebra
  have htow : IsScalarTower k K K3 := by
    refine IsScalarTower.of_algebraMap_eq (fun r => ?_)
    apply Subtype.ext
    show (algebraMap k K3 r : W) = algebraMap K W (algebraMap k K r)
    rw [← IsScalarTower.algebraMap_apply k K W]; rfl
  have htow2 : IsScalarTower k kF K3 := IsScalarTower.of_algebraMap_eq (fun r => Subtype.ext rfl)
  exact ⟨kF, E0F, K3, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, φ.toAlgebra, inferInstance, htow2, htow, hfin1,
    ⟨n, ⟨hxF.aevalEquivField⟩⟩, hsep3, hfin3⟩

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.CohenStructureAndGRings.GeometricRegularity
