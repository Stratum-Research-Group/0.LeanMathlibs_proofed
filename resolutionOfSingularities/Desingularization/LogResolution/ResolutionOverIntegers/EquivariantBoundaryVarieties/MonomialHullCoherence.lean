import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.MinimalMonomials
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

theorem exists_isGeneratedOn_monomialHull {R : Subalgebra k K} (hR : R ∈ V) :
    ∃ A S, IsNormalAffineChart A ∧ R ∈ spec A ∧ IsGeneratedOn A (monomialHull (pullback F.X F.π) I) S ∧ ∃ f ∈ S, f ≠ 0 := by
  have hπW : IsCoherentIdeal W (pullback F.X F.π) := (hM.var hW).2.2.2.1.1
  obtain ⟨C, hs⟩ := hsnc R hR
  obtain ⟨A₀, hA₀, hRA₀, hA₀V⟩ := hVW.2 R hR
  have hpt : IsChartPoint R := ⟨A₀, hA₀, hRA₀⟩
  obtain ⟨SI, hSIfin, hSIA, ⟨g₀, hg₀SI, hg₀⟩, hSI⟩ := hIV A₀ hA₀ hA₀V
  obtain ⟨Sπ, hSπfin, -, -, hSπ⟩ := hπW A₀ hA₀ (hA₀V.trans hVW.1)
  have hloc0 := (hB.spec_iff.1 hRA₀).2
  have hA₀R := le_of_mem_spec hRA₀
  have e2 : ∀ g ∈ SI, g ∈ spanIn R (minimalMonomials R C.boundaryEquation SI) := by
    intro g hg
    by_cases h0 : g = 0
    · rw [h0]; exact zero_mem_spanIn _ _
    obtain ⟨-, hgE, hfin, -⟩ := hm1 K _ R C hpt hs g (hA₀R (hSIA hg)) h0
    obtain ⟨M, hM⟩ : ∃ M : Finset (Fin C.r → ℕ), (M : Set (Fin C.r → ℕ)) = minimalElements (exponentUpperSet R C.boundaryEquation g) :=
      ⟨hfin.toFinset, hfin.coe_toFinset⟩
    obtain ⟨c, hc, hgc⟩ := exists_expansion_minimalElements (boundaryEquation_mem C hs) M hM hgE
    rw [hgc]
    refine sum_mem fun a ha => ?_
    rw [mul_comm]
    exact mul_mem_spanIn (hc a) (subset_spanIn R _ ⟨g, hg, h0, a, by rw [← hM]; exact ha, rfl⟩)
  have e3 : ∀ i, ∀ s ∈ Sπ, ∃ n : ℕ, s ^ n ∈ spanIn R {C.boundaryEquation i} := by
    intro i s hsS
    have hsπ : s ∈ pullback F.X F.π R := by rw [hSπ R hRA₀]; exact subset_spanIn R _ hsS
    have hxM := monomial_mem_boundaryMonoid C hs (pullback_boundaryIdeal_subset F R) (Pi.single i 1)
    rw [monomial_single] at hxM
    obtain ⟨-, n, hn⟩ := hxM.2.2 hsπ
    exact ⟨n, hn⟩
  obtain ⟨a₀, ha₀, -, hrad⟩ := C.bdry
  set a₀' : Fin C.r → ℕ := fun i => (a₀ i).toNat with ha₀'def
  have ha₀' : (fun i => ((a₀' i : ℕ) : ℤ)) = a₀ := funext fun i => Int.toNat_of_nonneg ((hs a₀).1 ha₀ i)
  have hxa : monomial C.boundaryEquation a₀' = ((∏ i, C.e i ^ a₀ i : Kˣ) : K) := by rw [monomial_eq_monomialUnit, ha₀']; rfl
  have h1 : monomial C.boundaryEquation a₀' ∈ radicalIn R (pullback F.X F.π R) := by
    rw [hrad, ← hxa]; exact ⟨monomial_mem C hs _, 1, by simpa using subset_spanIn R {monomial C.boundaryEquation a₀'} rfl⟩
  obtain ⟨-, Mx, hMx⟩ := h1
  have hn₀ : monomial C.boundaryEquation (fun i => a₀' i * Mx) = monomial C.boundaryEquation a₀' ^ Mx := by
    simp only [monomial, ← Finset.prod_pow, ← pow_mul]
  have e4 : monomial C.boundaryEquation (fun i => a₀' i * Mx) ∈ spanIn R Sπ := by
    have e : spanIn R (pullback F.X F.π R) = spanIn R Sπ := by
      rw [hSπ R hRA₀]; exact spanIn_idem (N := spanIn R Sπ) (X := Sπ) rfl
    rw [hn₀, ← e]; exact hMx
  have hnoeth := (hB.chart hA₀).1
  have e5 : ∀ S : Set (Fin C.r), ∃ G : Set K, G.Finite ∧ G ⊆ A₀ ∧ (∀ g ∈ G, g ∈ boundaryStratumIdeal R C.boundaryEquation S) ∧
      spanIn A₀ G = spanIn A₀ {a | a ∈ A₀ ∧ a ∈ boundaryStratumIdeal R C.boundaryEquation S} := by
    intro S
    obtain ⟨G, hGsub, hGfin, hGspan⟩ := hB.fin_span hnoeth (S := {a | a ∈ A₀ ∧ a ∈ boundaryStratumIdeal R C.boundaryEquation S})
      (fun a ha => ha.1)
    exact ⟨G, hGfin, fun a ha => (hGsub ha).1, fun a ha => (hGsub ha).2, hGspan⟩
  choose G hGfin hGA hGbd hGspan using e5
  have s2 : ∀ g : SI, ∃ w ∈ R, ∀ B : Subalgebra k K, A₀ ≤ B → w ∈ B → (g : K) ∈ spanIn B (minimalMonomials R C.boundaryEquation SI) :=
    fun g => exists_denominator_mem_spanIn hB hloc0 (e2 g g.2)
  choose w2 hw2R hw2 using s2
  have s3 : ∀ (i : Fin C.r) (s : Sπ), ∃ n : ℕ, ∃ w ∈ R, ∀ B : Subalgebra k K, A₀ ≤ B → w ∈ B →
      (s : K) ^ n ∈ spanIn B {C.boundaryEquation i} := fun i s => by
    obtain ⟨n, hn⟩ := e3 i s s.2; exact ⟨n, exists_denominator_mem_spanIn hB hloc0 hn⟩
  choose n3 w3 hw3R hw3 using s3
  obtain ⟨w4, hw4R, hw4⟩ := exists_denominator_mem_spanIn hB hloc0 e4
  have s5 : ∀ (S : Set (Fin C.r)) (g : G S), ∃ w ∈ R, ∀ B : Subalgebra k K, A₀ ≤ B → w ∈ B →
      (g : K) ∈ spanIn B (C.boundaryEquation '' S) := fun S g => exists_denominator_mem_spanIn hB hloc0 (hGbd S g g.2)
  choose w5 hw5R hw5 using s5
  haveI : Finite SI := hSIfin.to_subtype
  haveI : Finite Sπ := hSπfin.to_subtype
  haveI : ∀ S, Finite (G S) := fun S => (hGfin S).to_subtype
  set Wset : Set K := Set.range C.boundaryEquation ∪ Set.range w2 ∪ Set.range (fun p : Fin C.r × Sπ => w3 p.1 p.2) ∪ {w4} ∪
    Set.range (fun p : (Σ S : Set (Fin C.r), G S) => w5 p.1 p.2) with hWset
  have hWfin : Wset.Finite :=
    ((((Set.finite_range _).union (Set.finite_range _)).union (Set.finite_range _)).union
      (Set.finite_singleton _)).union (Set.finite_range _)
  have hWR : Wset ⊆ R := by
    rintro _ ((((⟨i, rfl⟩ | ⟨g, rfl⟩) | ⟨p, rfl⟩) | h4) | ⟨p, rfl⟩)
    · exact boundaryEquation_mem C hs i
    · exact hw2R g
    · exact hw3R p.1 p.2
    · rw [Set.mem_singleton_iff.1 h4]; exact hw4R
    · exact hw5R p.1 p.2
  obtain ⟨f, hfA₀, hfu, hWA⟩ := hB.spread hRA₀ hWfin hWR
  obtain ⟨hA', hspecA'⟩ := hB.away_chart hA₀ hfA₀ hfu.2.1
  have hA₀A' : A₀ ≤ away A₀ f := fun y hy => Algebra.subset_adjoin (Or.inl hy)
  have hA'₀ : spec (away A₀ f) ⊆ spec A₀ := by rw [hspecA']; exact fun R' h => h.1
  have hRA' : R ∈ spec (away A₀ f) := by rw [hspecA']; exact ⟨hRA₀, hfu⟩
  have g1 : ∀ i, C.boundaryEquation i ∈ away A₀ f := fun i => hWA (Or.inl (Or.inl (Or.inl (Or.inl ⟨i, rfl⟩))))
  have g2 : ∀ g ∈ SI, g ∈ spanIn (away A₀ f) (minimalMonomials R C.boundaryEquation SI) := fun g hg =>
    hw2 ⟨g, hg⟩ _ hA₀A' (hWA (Or.inl (Or.inl (Or.inl (Or.inr ⟨⟨g, hg⟩, rfl⟩)))))
  have g3 : ∀ i, ∀ s ∈ Sπ, ∃ n : ℕ, s ^ n ∈ spanIn (away A₀ f) {C.boundaryEquation i} := fun i s hsS =>
    ⟨n3 i ⟨s, hsS⟩, hw3 i ⟨s, hsS⟩ _ hA₀A' (hWA (Or.inl (Or.inl (Or.inr ⟨(i, ⟨s, hsS⟩), rfl⟩))))⟩
  have g4 := hw4 _ hA₀A' (hWA (Or.inl (Or.inr rfl)))
  have g5 : ∀ S : Set (Fin C.r), ∀ a ∈ away A₀ f, a ∈ boundaryStratumIdeal R C.boundaryEquation S → a ∈ spanIn (away A₀ f) (C.boundaryEquation '' S) := by
    intro S a ha haS
    obtain ⟨n, hn⟩ := (hB.mem_away hfA₀ hfu.2.1).1 ha
    have hP : f ^ n * a ∈ spanIn A₀ {a | a ∈ A₀ ∧ a ∈ boundaryStratumIdeal R C.boundaryEquation S} :=
      subset_spanIn A₀ _ ⟨hn, mul_mem_spanIn (R.pow_mem (hA₀R hfA₀) n) haS⟩
    rw [← hGspan S] at hP
    have hP' : f ^ n * a ∈ spanIn (away A₀ f) (C.boundaryEquation '' S) := by
      refine spanIn_subset_of_subset_spanIn (fun g hg => hw5 S ⟨g, hg⟩ _ hA₀A' (hWA (Or.inr ⟨⟨S, ⟨g, hg⟩⟩, rfl⟩))) ?_
      exact spanIn_subset_of_le hA₀A' _ hP
    have hfinv : f⁻¹ ∈ away A₀ f := Algebra.subset_adjoin (Or.inr rfl)
    have := mul_mem_spanIn ((away A₀ f).pow_mem hfinv n) hP'
    rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hfu.2.1, one_pow, one_mul] at this
  refine ⟨away A₀ f, minimalMonomials R C.boundaryEquation SI, hA', hRA', ⟨?_, monomialHull_eq_spanIn_minimalMonomials hB hV hI hM hm0 hm1 F hW hVW hsnc hIV hR C hs hA₀V hA'₀ hRA'
    hSIA hSI hSπ g1 g2 g3 _ g4 g5⟩, ?_⟩
  · rintro _ ⟨g, -, -, a, -, rfl⟩; exact monomial_mem_of_forall_mem g1 a
  · obtain ⟨-, hgE, -, -⟩ := hm1 K _ R C hpt hs g₀ (hA₀R (hSIA hg₀SI)) hg₀
    have hne : (exponentUpperSet R C.boundaryEquation g₀).Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      rw [hemp] at hgE
      have hsub0 : monomialIdeal R C.boundaryEquation (∅ : Set (Fin C.r → ℕ)) ⊆ {0} :=
        spanIn_subset_of_closed (by rintro _ ⟨a, ha, -⟩; simp at ha) rfl
          (fun x hx y hy => by rw [Set.mem_singleton_iff] at hx hy ⊢; rw [hx, hy, add_zero])
          (fun r _ x hx => by rw [Set.mem_singleton_iff] at hx ⊢; rw [hx, mul_zero])
      exact hg₀ (hsub0 hgE)
    obtain ⟨a, ha⟩ := hne
    obtain ⟨m, hm, -⟩ := exists_mem_minimalElements_le ha
    exact ⟨monomial C.boundaryEquation m, ⟨g₀, hg₀SI, hg₀, m, hm, rfl⟩, monomial_ne_zero C m⟩

theorem isCoherentIdeal_monomialHull : IsCoherentIdeal V (monomialHull (pullback F.X F.π) I) :=
  hI.loc fun R hR => exists_isGeneratedOn_monomialHull hB hV hI hM hm0 hm1 F hW hVW hsnc hIV hR

end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.MonomialHull
