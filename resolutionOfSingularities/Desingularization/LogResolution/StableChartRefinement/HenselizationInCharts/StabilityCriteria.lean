import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.GaussTuples
import Desingularization.LogResolution.ThickLocalUniformization.HenselValuesClosure
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts Desingularization.LogResolution.ThickLocalUniformization.henselValues Desingularization.LogResolution.FFiniteRings.SharpClosureProperties
open Desingularization.LogResolution.PushedBall (normValuation adjoinTuple IsGaussTuple)

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
open Polynomial

variable {κ : Subfield Ω} {K : IntermediateField k Ω} [CompleteSpace Ω]

theorem mem_localHenselization_of_mem_closure_adjoinTuple (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) (p : ℕ) [Fact p.Prime] [CharP Ω p] {C : ValuationChart (normValuation Ω) K}
    (hC : C.IsCenterOfFiniteType κ) {ω : Ω} (hω : ∀ g : Polynomial k, g ≠ 0 → normValuation Ω (aeval ω g) = 1) :
    ∀ (M N : ℕ) (a : Fin N → Ω) (c : Fin M → Ω), ω ∈ Set.range a → Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val (Fin.append a c) 1 → ∀ z,
      z ∈ localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range (Fin.append a c))) → z ∈ closure (adjoinTuple K a : Set Ω) →
      z ∈ localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a))
  | 0, N, a, c, _, _, z, hz, _ => by
    have : Set.range (Fin.append a c) = Set.range a := by
      rw [range_append, Set.range_eq_empty c, Set.union_empty]
    rwa [this] at hz
  | M + 1, N, a, c, hωa, hG, z, hz, hza => by
    have e : Fin.append a c = Fin.snoc (Fin.append a (Fin.init c)) (c (Fin.last M)) := by
      rw [← Fin.append_snoc, Fin.snoc_init_self]
    have hG2 : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val (Fin.snoc (Fin.append a (Fin.init c)) (c (Fin.last M)) : Fin (N + M + 1) → Ω) 1 := e ▸ hG
    obtain ⟨hGi, hGl, hl1⟩ := isGaussTuple_isGaussVariable_of_snoc hG2
    have hz2 : z ∈ localHenselization κ (C.R ⊔ Algebra.adjoin k
        (Set.range (Fin.snoc (Fin.append a (Fin.init c)) (c (Fin.last M)) : Fin (N + M + 1) → Ω))) := e ▸ hz
    rw [range_snoc, sup_adjoin_insert] at hz2
    have hωv : ω ∈ Set.range (Fin.append a (Fin.init c)) := by rw [range_append]; exact Or.inl hωa
    refine mem_localHenselization_of_mem_closure_adjoinTuple hk p hC hω M N a (Fin.init c) hωa hGi z ?_ hza
    have H := isBoundedAlgebraOverGround_centerRing_sup_adjoin hk p hC hGi
    obtain ⟨h1, -, h3⟩ := range_aeval_infinite_and_pairwise_sub_eq_one hω
    refine LocalHenselization.mem_localHenselizationOver_of_mem_sup_adjoin κ (adjoinTuple K (Fin.append a (Fin.init c))).toSubfield (normValuation Ω) coe_normValuation_eq_norm _ H.le (by rw [centerSubring_eq_centerSubalgebra_toSubring]; exact H.ground_le_centerSubalgebra) (fun x hx => ?_) _
      (le_of_eq (normValuation_eq_one_iff.1 hl1)) (fun P hP i => normValuation_le_iff.1 ?_) _ h1 ?_ (fun s hs s' hs' hn => normValuation_eq_one_iff.1 (h3 s hs s' hs' hn)) hz2
      (closure_mono ?_ hza)
    · have : C.R ⊔ Algebra.adjoin k (Set.range (Fin.append a (Fin.init c))) ≤ (adjoinTuple K (Fin.append a (Fin.init c))).toSubalgebra :=
        sup_le (fun f hf => (le_sup_left : K ≤ adjoinTuple K _) (C.mem_of_mem_centerRing hf))
          (Algebra.adjoin_le fun x hx => (le_sup_right : adjoin k _ ≤ adjoinTuple K _) (subset_adjoin k _ hx))
      exact this hx
    · have := hGl.2 P hP i
      rwa [hl1, one_pow, mul_one] at this
    · rintro _ ⟨g, rfl⟩
      exact (le_sup_right : Algebra.adjoin k _ ≤ _)
        (Algebra.adjoin_mono (Set.singleton_subset_iff.2 hωv) (Polynomial.aeval_mem_adjoin_singleton k ω))
    · refine SetLike.coe_subset_coe.2 (sup_le_sup_left (adjoin.mono _ _ _ ?_) K)
      rw [range_append]; exact Set.subset_union_left

omit [CompleteSpace Ω] in
theorem normValuation_aeval_eq_one (hw : ∀ c : k, c ≠ 0 → normValuation Ω (algebraMap k Ω c) = 1) {F : IntermediateField k Ω}
    {x : Ω} (hG : IsGaussVariable (normValuation Ω) F x) (hx : normValuation Ω x = 1) (g : Polynomial k) (hg : g ≠ 0) : normValuation Ω (aeval x g) = 1 := by
  rw [← eval_map_algebraMap]
  apply le_antisymm
  · rw [eval_eq_sum_range]
    refine Valuation.map_sum_le _ fun i _ => ?_
    rw [map_mul, map_pow, hx, one_pow, mul_one, coeff_map]
    by_cases h : g.coeff i = 0
    · rw [h, map_zero, map_zero]; exact zero_le_one
    · exact (hw _ h).le
  · have h := hG.2 (g.map (algebraMap k Ω)) (fun i => by rw [coeff_map]; exact F.algebraMap_mem _) g.natDegree
    rw [hx, one_pow, mul_one, coeff_map] at h
    rw [show g.coeff g.natDegree = g.leadingCoeff from rfl, hw _ (leadingCoeff_ne_zero.2 hg)] at h
    exact h

theorem stabilityCriteria_of_chartGroundedOfDenOverOrLE [IsAlgClosed Ω] (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω))
    (hD : ChartGroundedOfDenOverOrLE k Ω (normValuation Ω)) : StabilityCriteria k Ω := by
  intro κ K C hC N a g hGa hg hga hl
  have H := isBoundedAlgebraOverGround_centerRing_sup_adjoin hk p hC hGa
  have hin : ∀ f ∈ C.R, f ∈ localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a)) := fun f hf =>
    H.mem_henselizationSubalgebra_iff.1 (H.le_henselizationSubalgebra ((le_sup_left : C.R ≤ C.R ⊔ _) hf))
  have h1 : IsStableOnGenerators κ C a g ↔ IsStableOnHenselization κ C a g := by
    simp only [IsStableOnGenerators, centerRingAdjoin, localHenselization_centerSubalgebra]
    constructor
    · rintro ⟨h1, h3⟩
      exact isStableOnHenselization_of_maps_mem C H g hg hga hl (fun f hf => H.mem_henselizationSubalgebra_iff.2 (h1 f hf).1) (fun f hf => H.mem_henselizationSubalgebra_iff.2 (h1 f hf).2)
        (fun i => H.mem_henselizationSubalgebra_iff.2 (h3 i))
    · rintro ⟨hS, h3⟩
      refine ⟨fun f hf => ⟨?_, ?_⟩, h3⟩
      · rw [← hS]; exact ⟨f, hin f hf, rfl⟩
      · have := hin f hf
        rw [← hS] at this
        obtain ⟨y, hy, rfl⟩ := this
        rwa [g.symm_apply_apply]
  refine ⟨h1, fun C' hT hS => ?_, fun M c g' hN hGac hK => ?_⟩
  · obtain ⟨hSt, -⟩ := h1.1 hS
    have H' := isBoundedAlgebraOverGround_centerRing_sup_adjoin hk p ((hD κ K C').2 C hC hT.1) hGa
    simp only [IsStableOnGenerators, centerRingAdjoin, localHenselization_centerSubalgebra] at hS ⊢
    obtain ⟨hs1, hs3⟩ := hS
    have hsub : ∀ z ∈ localHenselization κ (C.R ⊔ Algebra.adjoin k (Set.range a)), z ∈ H'.henselizationSubalgebra := fun z hz =>
      H'.mem_henselizationSubalgebra_iff.2 (localHenselization_mono κ (sup_le_sup_right hT.1.centerRing_le _) hz)
    obtain ⟨hA, hA'⟩ := map_mem_of_isToricRefinement hT H' g hg (fun f hf => hsub _ (hs1 f hf).1) (fun i => hsub _ (hs3 i))
    have h3s : ∀ i, g.symm (C.x i) / C.x i ∈ H'.henselizationSubalgebra := by
      intro i
      have hu1 : ‖g (C.x i) / C.x i‖ = 1 := by rw [norm_div, hg, div_self (norm_ne_zero_iff.2 (C.monomialCoords_ne_zero i))]
      have hui := H.mem_henselizationSubalgebra_iff.1 (H.inv_mem (H.mem_henselizationSubalgebra_iff.2 (hs3 i)) hu1)
      rw [← hSt] at hui
      obtain ⟨y, hy, hyeq⟩ := hui
      have : g.symm (C.x i) / C.x i = y := by
        apply g.injective; rw [hyeq, map_div₀, g.apply_symm_apply, inv_div]
      rw [this]; exact hsub _ hy
    obtain ⟨hB, -⟩ := map_mem_of_isToricRefinement hT H' g.symm (norm_symm_apply_of_isometry hg) (fun f hf => hsub _ (hs1 f hf).2) h3s
    exact ⟨fun f hf => ⟨H'.mem_henselizationSubalgebra_iff.1 (hA f hf), H'.mem_henselizationSubalgebra_iff.1 (hB f hf)⟩, fun j => H'.mem_henselizationSubalgebra_iff.1 (hA' j)⟩
  · have hrange : Set.range a ⊆ Set.range (Fin.append a c) := by
      rw [range_append]; exact Set.subset_union_left
    have hmono := localHenselization_mono κ (sup_le_sup_left (Algebra.adjoin_mono (R := k) hrange) C.R)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    have hkey := mem_localHenselization_of_mem_closure_adjoinTuple hk p hC (normValuation_aeval_eq_one (valuation_algebraMap_eq_one p hk) (isGaussVariable_zero_of_isGaussTuple hGa) (hGa.1 0)) M _ a c ⟨0, rfl⟩ hGac
    simp only [IsStableOnGenerators, centerRingAdjoin, localHenselization_centerSubalgebra]
    constructor
    · rintro ⟨h1', h3'⟩
      refine ⟨fun f hf => ⟨?_, ?_⟩, fun i => ?_⟩
      · obtain ⟨he, -, hh, -⟩ := hK f (C.mem_of_mem_centerRing hf)
        refine hkey _ ?_ hh
        rw [← he]; exact (h1' f hf).1
      · obtain ⟨-, he', -, hh'⟩ := hK f (C.mem_of_mem_centerRing hf)
        refine hkey _ ?_ hh'
        rw [← he']; exact (h1' f hf).2
      · have hxK := C.mem_of_mem_centerRing (C.x_mem i).1
        obtain ⟨he, -, hh, -⟩ := hK _ hxK
        refine hkey _ (by rw [← he]; exact h3' i) ?_
        exact map_mem_closure (f := fun z => z / C.x i) (continuous_id.div_const _) hh
          fun y hy => div_mem hy ((le_sup_left : K ≤ adjoinTuple K a) hxK)
    · rintro ⟨h1', h3'⟩
      refine ⟨fun f hf => ?_, fun i => ?_⟩
      · obtain ⟨he, he', -, -⟩ := hK f (C.mem_of_mem_centerRing hf)
        rw [he, he']; exact ⟨hmono (h1' f hf).1, hmono (h1' f hf).2⟩
      · obtain ⟨he, -, -, -⟩ := hK _ (C.mem_of_mem_centerRing (C.x_mem i).1)
        rw [he]; exact hmono (h3' i)

end Desingularization.LogResolution.ThickLocalUniformization.ToricMonomialization
