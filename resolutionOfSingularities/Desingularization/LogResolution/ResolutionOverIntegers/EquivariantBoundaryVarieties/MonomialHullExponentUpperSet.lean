import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.StratumIdeal
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Submodule Classical
universe u
variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

section
variable (hB : ChartAxioms k) (hV : VarietyProperties k) (hI : IdealSheafProperties k) (hM : ModelProperties k) (hm0 : MonomialIdealIntersectColonPrime k) (hm1 : MonomialExpansionMinimalExponents k) [FaithfulSMul k K]
  {j : ℕ} (F : EquivariantBoundaryVariety k K j) {W V : PointSpace k K} {I : IdealSheaf k K}
  (hW : F.IsBlowupModel W) (hVW : IsOpenSubspace V W) (hsnc : ∀ R ∈ V, IsSncAt (pullback F.X F.π) R) (hIV : IsCoherentIdeal V I)
include hB hV hI hM hm0 hm1 hW hVW hsnc hIV

theorem monomial_mem_monomialHull_of_mem_exponentUpperSet {R : Subalgebra k K} (hR : R ∈ V) (C : LogCoordinates R (pullback F.X F.π R)) (hs : IsPositiveOrthant C)
    {A₀ A' : Subalgebra k K} (hA₀V : spec A₀ ⊆ V) (hA'₀ : spec A' ⊆ spec A₀) (hRA' : R ∈ spec A')
    {SI Sπ : Set K} (hSIA : SI ⊆ A₀) (hSI : ∀ R'' ∈ spec A₀, I R'' = spanIn R'' SI)
    (hSπ : ∀ R'' ∈ spec A₀, pullback F.X F.π R'' = spanIn R'' Sπ)
    (g1 : ∀ i, C.boundaryEquation i ∈ A') (n₀ : Fin C.r → ℕ) (g4 : monomial C.boundaryEquation n₀ ∈ spanIn A' Sπ)
    (g5 : ∀ S : Set (Fin C.r), ∀ a ∈ A', a ∈ boundaryStratumIdeal R C.boundaryEquation S → a ∈ spanIn A' (C.boundaryEquation '' S))
    {R'' : Subalgebra k K} (hR'' : R'' ∈ spec A') {g : K} (hg : g ∈ SI) (hg0 : g ≠ 0) {a : Fin C.r → ℕ}
    (ha : a ∈ exponentUpperSet R C.boundaryEquation g) : monomial C.boundaryEquation a ∈ monomialHull (pullback F.X F.π) I R'' := by
  have hWv : IsNormalVariety W := (hM.var hW).1
  have hπW : IsCoherentIdeal W (pullback F.X F.π) := (hM.var hW).2.2.2.1.1
  have hpt : ∀ {R}, R ∈ V → IsChartPoint R := fun hR => by
    obtain ⟨A, hA, hRA, -⟩ := hVW.2 _ hR; exact ⟨A, hA, hRA⟩
  have m0R := hm0 K (pullback F.X F.π) R C (hpt hR) hs
  have hR''₀ := hA'₀ hR''
  have hR''V := hA₀V hR''₀
  have hA'R'' : A' ≤ R'' := le_of_mem_spec hR''
  have hA'R : A' ≤ R := le_of_mem_spec hRA'
  obtain ⟨C'', hs''⟩ := hsnc R'' hR''V
  have m0'' := hm0 K (pullback F.X F.π) R'' C'' (hpt hR''V) hs''
  have hxR'' : ∀ i, C.boundaryEquation i ∈ R'' := fun i => hA'R'' (g1 i)
  set S'' : Set (Fin C.r) := {i | ¬ IsUnitIn R'' (C.boundaryEquation i)} with hS''
  have hQ : (stratumIdeal A' R hA'R C.boundaryEquation S'').IsPrime := stratumIdeal_isPrime hA'R (m0R.2.2 S'').1 (m0R.2.2 S'').2
  have hξA' : localizationAt A' (stratumIdeal A' R hA'R C.boundaryEquation S'') ∈ spec A' := ⟨_, hQ, rfl⟩
  have hξV := hA₀V (hA'₀ hξA')
  have hlocR := (hB.pt (hpt hR)).1
  have hlocR'' := (hB.pt (hpt hR''V)).1
  have hlocξ := (hB.pt (hpt hξV)).1
  have hRξ : R ≤ localizationAt A' (stratumIdeal A' R hA'R C.boundaryEquation S'') := by
    obtain ⟨p, -, hpiff, hRp, -⟩ := hB.atPrime hA'R hRA'
    have hQp : stratumIdeal A' R hA'R C.boundaryEquation S'' ≤ p := by
      intro b hb
      refine (hpiff b).2 fun hu => ?_
      have hsub : C.boundaryEquation '' S'' ⊆ nonUnitsIn R := by rintro _ ⟨i, -, rfl⟩; exact ⟨boundaryEquation_mem C hs i, not_isUnitIn_boundaryEquation C hs i⟩
      exact (spanIn_subset_nonUnitsIn hB hlocR _ hsub (show (b : K) ∈ boundaryStratumIdeal R C.boundaryEquation S'' from hb)).2 hu
    calc R = localizationAt A' p := hRp
      _ ≤ _ := localizationAt_le_of_le hQp
  have hR''ξ : R'' ≤ localizationAt A' (stratumIdeal A' R hA'R C.boundaryEquation S'') := by
    obtain ⟨p, -, hpiff, hRp, -⟩ := hB.atPrime hA'R'' hR''
    have hQp : stratumIdeal A' R hA'R C.boundaryEquation S'' ≤ p := by
      intro b hb
      refine (hpiff b).2 fun hu => ?_
      have hsub : C.boundaryEquation '' S'' ⊆ nonUnitsIn R'' := by rintro _ ⟨i, hi, rfl⟩; exact ⟨hxR'' i, hi⟩
      exact (spanIn_subset_nonUnitsIn hB hlocR'' _ hsub (spanIn_subset_of_le hA'R'' _ (g5 S'' b b.2 hb))).2 hu
    calc R'' = localizationAt A' p := hRp
      _ ≤ _ := localizationAt_le_of_le hQp
  set ξ := localizationAt A' (stratumIdeal A' R hA'R C.boundaryEquation S'') with hξdef
  have hsp1 : ξ ∈ spec R := (hV.gen hWv (hVW.1 hR)).2 ⟨hVW.1 hξV, hRξ⟩
  have hξR := (hB.spec_iff.1 hsp1).2
  have hsp2 : ξ ∈ spec R'' := (hV.gen hWv (hVW.1 hR''V)).2 ⟨hVW.1 hξV, hR''ξ⟩
  have hξR'' := (hB.spec_iff.1 hsp2).2
  have hπRξ := hI.gen hWv hπW (hVW.1 hR) (hVW.1 hξV) hRξ
  have hπR''ξ := hI.gen hWv hπW (hVW.1 hR''V) (hVW.1 hξV) hR''ξ
  obtain ⟨Cξ, hsξ⟩ := hsnc ξ hξV
  have m0ξ := hm0 K (pullback F.X F.π) ξ Cξ (hpt hξV) hsξ
  have hform := exists_eq_unit_mul_monomial_of_mem_boundaryMonoid C Cξ hs hsξ (pullback_boundaryIdeal_subset F R) (pullback_boundaryIdeal_subset F ξ) hπRξ hRξ hξR.2
    (fun hz => (hB.span_loc hξR).1 hz) (spanIn_subset_nonUnitsIn hB hlocξ) (fun i => m0R.2.2 {i}) (fun j => m0ξ.2.2 {j})
  have hmR'' := isMonomialIdealAt_monomialHull F hm1 hVW hsnc hIV hR''V
  have hN'm : spanIn ξ (monomialHull (pullback F.X F.π) I R'') =
      spanIn ξ (spanIn ξ (monomialHull (pullback F.X F.π) I R'') ∩ boundaryMonoid (pullback F.X F.π) ξ) := by
    apply subset_antisymm
    · refine spanIn_subset_of_subset_spanIn fun y hy => ?_
      have hy' : y ∈ spanIn R'' (monomialHull (pullback F.X F.π) I R'' ∩ boundaryMonoid (pullback F.X F.π) R'') := by
        have e := hmR''.1; unfold IsMonomialIdealAt at e; rw [← e]; exact hy
      exact spanIn_subset_of_le hR''ξ _ (spanIn_mono (R := R'')
        (S := monomialHull (pullback F.X F.π) I R'' ∩ boundaryMonoid (pullback F.X F.π) R'')
        (T := spanIn ξ (monomialHull (pullback F.X F.π) I R'') ∩ boundaryMonoid (pullback F.X F.π) ξ)
        (fun m hm => ⟨subset_spanIn ξ _ hm.1, mem_boundaryMonoid_of_le hR''ξ hπR''ξ hm.2⟩) hy')
    · exact spanIn_subset_of_subset_spanIn fun y hy => hy.1
  have hR₀ := hA'₀ hRA'
  have hgR : g ∈ R := le_of_mem_spec hR₀ (hSIA hg)
  have hgN' : g ∈ spanIn ξ (monomialHull (pullback F.X F.π) I R'') :=
    subset_spanIn ξ _ (hmR''.2.1 (by rw [hSI R'' hR''₀]; exact subset_spanIn R'' _ hg))
  obtain ⟨-, hgE, hfin, hcl⟩ := hm1 K (pullback F.X F.π) R C (hpt hR) hs g hgR hg0
  obtain ⟨M, hM⟩ : ∃ M : Finset (Fin C.r → ℕ), (M : Set (Fin C.r → ℕ)) = minimalElements (exponentUpperSet R C.boundaryEquation g) :=
    ⟨hfin.toFinset, hfin.coe_toFinset⟩
  have hall := monomial_mem_of_mem_exponentUpperSet (boundaryEquation_mem C hs) hRξ (fun hz => (hB.span_loc hξR).1 hz) (spanIn_subset_nonUnitsIn hB hlocξ) m0R.2.1
    (fun S => (m0R.2.2 S).2) hform hN'm hgN' hgE M hM (fun c hc hf => hcl M c hM hc hf)
  have hxp : ∀ i, ¬ IsUnitIn R'' (C.boundaryEquation i) → ∀ f ∈ R'', ∀ g ∈ R'', f * g ∈ spanIn R'' {C.boundaryEquation i} →
      f ∈ spanIn R'' {C.boundaryEquation i} ∨ g ∈ spanIn R'' {C.boundaryEquation i} := by
    intro i hin
    have hsing : ∀ B : Subalgebra k K, spanIn B (C.boundaryEquation '' {i}) = spanIn B {C.boundaryEquation i} := fun B => by
      rw [Set.image_singleton]
    have hloc'' := (hB.spec_iff.1 hR'').2
    refine spanIn_prime_of_localization hA'R'' hloc''.2 (fun hz => (hB.span_loc hloc'').1 hz) ?_ ?_
    · intro f hf g' hg' hfg
      have h1 : f * g' ∈ boundaryStratumIdeal R C.boundaryEquation {i} := by
        unfold boundaryStratumIdeal; rw [hsing]; exact spanIn_subset_of_le hA'R _ hfg
      rcases (m0R.2.2 {i}).2 f (hA'R hf) g' (hA'R hg') h1 with h | h
      · left; rw [← hsing]; exact g5 {i} f hf h
      · right; rw [← hsing]; exact g5 {i} g' hg' h
    · intro b hb hbin
      have hsub : {C.boundaryEquation i} ⊆ nonUnitsIn R'' := by rintro _ rfl; exact ⟨hxR'' i, hin⟩
      exact (spanIn_subset_nonUnitsIn hB hlocR'' _ hsub (spanIn_subset_of_le hA'R'' _ hbin)).2 hb
  have hpow : monomial C.boundaryEquation n₀ ∈ pullback F.X F.π R'' := by rw [hSπ R'' hR''₀]; exact spanIn_subset_of_le hA'R'' _ g4
  have hbd : ∀ j, C''.boundaryEquation j ∈ nonUnitsIn ξ := by
    intro j
    obtain ⟨i, hin, u, hu, he⟩ := exists_boundaryEquation_eq_unit_mul_of_monomial_mem C'' hs'' (pullback_boundaryIdeal_subset F R'') hxR'' (boundaryEquation_ne_zero C) n₀ hpow hxp
      (fun j => m0''.2.2 {j}) j
    have hxQ : (⟨C.boundaryEquation i, g1 i⟩ : A') ∈ stratumIdeal A' R hA'R C.boundaryEquation S'' :=
      show C.boundaryEquation i ∈ boundaryStratumIdeal R C.boundaryEquation S'' from subset_spanIn R _ ⟨i, hin, rfl⟩
    have hxn := not_isUnitIn_localizationAt_of_mem hQ hxQ
    refine ⟨hR''ξ (boundaryEquation_mem C'' hs'' j), fun hju => hxn ?_⟩
    have hu' := isUnitIn_of_le hR''ξ hu
    have e : C.boundaryEquation i = u⁻¹ * C''.boundaryEquation j := by rw [he, ← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
    show IsUnitIn ξ (C.boundaryEquation i)
    rw [e]; exact isUnitIn_mul ⟨hu'.2.2, inv_ne_zero hu'.2.1, by rw [inv_inv]; exact hu'.1⟩ hju
  exact mem_of_mem_spanIn_generization C'' hs'' hR''ξ (fun hz => (hB.span_loc hξR'').1 hz) (spanIn_subset_nonUnitsIn hB hlocR'')
    (spanIn_subset_nonUnitsIn hB hlocξ) hbd m0''.2.1 (fun S => (m0''.2.2 S).2)
    (fun f hf hf0 => hm1 K (pullback F.X F.π) R'' C'' (hpt hR''V) hs'' f hf hf0) hmR''.1 (monomial_mem_of_forall_mem hxR'' a)
    (hall a ha)

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
