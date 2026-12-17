import Desingularization.SemistableReduction.ValuedFields.PosCharLocalUniformization.AbhyankarValuationEmbeddings.ValuationEmbedding
open IntermediateField Polynomial
open scoped NNReal

universe u
namespace Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarEqualityTransfer
open Desingularization.SemistableReduction.RegularModels.LocalUniformization

namespace ValuationEmbedding
variable {k k' Ω Ω' : Type u} [Field k] [Field k'] [Field Ω] [Field Ω'] [Algebra k Ω] [Algebra k' Ω']
  {w : Valuation Ω ℝ≥0} {w' : Valuation Ω' ℝ≥0} (E : ValuationEmbedding k k' Ω Ω' w w')
  {K : IntermediateField k Ω} {K' : IntermediateField k' Ω'}

theorem range_eq (hK : ∀ y, y ∈ K' ↔ ∃ x ∈ K, E.ι x = y) (S' : MonomialChart w' K') : ∀ y ∈ S'.R, ∃ x, E.ι x = y := by
  obtain ⟨B', hB', hR⟩ := S'.aff
  have hr := E.range_of_isAffine hK hB'
  intro y hy
  have hy' : y ∈ (S'.R : Set Ω') := hy
  rw [hR] at hy'
  obtain ⟨g', hg', h', hh', -, rfl⟩ := hy'
  obtain ⟨g, rfl⟩ := hr g' hg'
  obtain ⟨h, rfl⟩ := hr h' hh'
  exact ⟨g / h, map_div₀ _ _ _⟩

theorem preimage_range (hK : ∀ y, y ∈ K' ↔ ∃ x ∈ K, E.ι x = y) (S' : MonomialChart w' K') {y : Ω'} (hy : y ∈ S'.R) :
    E.ι (E.precomp y) = y := E.preimage_spec (E.range_eq hK S' y hy)

theorem mem_range_of_preimage (hK : ∀ y, y ∈ K' ↔ ∃ x ∈ K, E.ι x = y) (S' : MonomialChart w' K') {y : Ω'} (hy : y ∈ S'.R) :
    E.precomp y ∈ E.comapSubring S'.R := by
  show E.ι (E.precomp y) ∈ S'.R
  rw [E.preimage_range hK S' hy]
  exact hy

noncomputable def comapMonomialChart (hK : ∀ y, y ∈ K' ↔ ∃ x ∈ K, E.ι x = y) (S' : MonomialChart w' K')
    (hr : Desingularization.SemistableReduction.RegularModels.rationalRank k (restrict w K) = Desingularization.SemistableReduction.RegularModels.rationalRank k' (restrict w' K'))
    (hs : Desingularization.SemistableReduction.RegularModels.residueTranscendenceDegree k (restrict w K) = Desingularization.SemistableReduction.RegularModels.residueTranscendenceDegree k' (restrict w' K'))
    (ht : Algebra.trdeg k K = Algebra.trdeg k' K') : MonomialChart w K where
  r := S'.r
  c := S'.c
  s := S'.s
  π := E.e.symm S'.π
  x0 := E.precomp S'.x0
  x i := E.precomp (S'.x i)
  y j := E.precomp (S'.y j)
  W l := E.precomp (S'.W l)
  R := E.comapSubring S'.R
  aff := by
    obtain ⟨B', hB', hR⟩ := S'.aff
    exact ⟨E.comapSubring B', E.isAffine_comap hK hB', E.center_comap (E.range_of_isAffine hK hB') hR⟩
  pi_ne := (map_ne_zero E.e.symm).2 S'.pi_ne
  pi_lt := by rw [← E.hw, E.ι_algEquiv_symm]; exact S'.pi_lt
  prod_eq := by
    apply E.ι.injective
    rw [map_mul, map_prod, E.ι_algEquiv_symm, E.preimage_range hK S' S'.x0_mem.1,
      Finset.prod_congr rfl fun i _ => E.preimage_range hK S' (S'.x_mem i).1]
    exact S'.prod_eq
  x0_mem := ⟨E.mem_range_of_preimage hK S' S'.x0_mem.1, by rw [← E.hw, E.preimage_range hK S' S'.x0_mem.1]; exact S'.x0_mem.2⟩
  x_mem i := ⟨E.mem_range_of_preimage hK S' (S'.x_mem i).1, by rw [← E.hw, E.preimage_range hK S' (S'.x_mem i).1]; exact (S'.x_mem i).2⟩
  y_mem j := ⟨E.mem_range_of_preimage hK S' (S'.y_mem j).1, by rw [← E.hw, E.preimage_range hK S' (S'.y_mem j).1]; exact (S'.y_mem j).2⟩
  W_mem l := E.mem_range_of_preimage hK S' (S'.W_mem l)
  max_eq f hf hlt := by
    obtain ⟨ϖ, a₀, a', a, b, h1, h2, h3, h4, h5, h6⟩ := S'.max_eq (E.ι f) hf (by rw [E.hw]; exact hlt)
    have e4 : ∀ i, E.ι (E.precomp (a i)) = a i := fun i => E.preimage_range hK S' (h4 i)
    have e5 : ∀ j, E.ι (E.precomp (b j)) = b j := fun j => E.preimage_range hK S' (h5 j)
    have ex : ∀ i, E.ι (E.precomp (S'.x i)) = S'.x i := fun i => E.preimage_range hK S' (S'.x_mem i).1
    have ey : ∀ j, E.ι (E.precomp (S'.y j)) = S'.y j := fun j => E.preimage_range hK S' (S'.y_mem j).1
    refine ⟨E.e.symm ϖ, E.precomp a₀, E.precomp a', fun i => E.precomp (a i), fun j => E.precomp (b j),
      by rw [← E.hw, E.ι_algEquiv_symm]; exact h1, E.mem_range_of_preimage hK S' h2, E.mem_range_of_preimage hK S' h3,
      fun i => E.mem_range_of_preimage hK S' (h4 i), fun j => E.mem_range_of_preimage hK S' (h5 j), E.ι.injective ?_⟩
    rw [h6]
    simp only [map_add, map_mul, map_sum, E.ι_algEquiv_symm, E.preimage_range hK S' h2, E.preimage_range hK S' h3,
      E.preimage_range hK S' S'.x0_mem.1, e4, e5, ex, ey]
  valIndep := valuation_independent_of E.e E.ι E.he E.hw (fun i => E.preimage_range hK S' (S'.x_mem i).1) S'.valIndep
  resIndep := algebraicIndependent_residue_of E.e E.ι E.he E.hw (fun l => E.preimage_range hK S' (S'.W_mem l)) S'.resIndep
  res_sep f hf := by
    obtain ⟨G', h1, h2⟩ := S'.res_sep (E.ι f) hf
    have hW : ∀ l, E.ι (E.precomp (S'.W l)) = S'.W l := fun l => E.preimage_range hK S' (S'.W_mem l)
    have key : ∀ Q : Polynomial (MvPolynomial (Fin S'.s) (valuationRing k' w')),
        E.ι (((Q.map (MvPolynomial.map E.valuationRingMap)).map
          (MvPolynomial.aeval fun l => E.precomp (S'.W l)).toRingHom).eval f) =
          (Q.map (MvPolynomial.aeval S'.W).toRingHom).eval (E.ι f) := by
      intro Q
      rw [Polynomial.map_map, Polynomial.eval_map, Polynomial.eval_map, Polynomial.hom_eval₂]
      congr 1
      apply MvPolynomial.ringHom_ext
      · intro c
        simp [E.ι_algebraMap]
      · intro l
        simp [MvPolynomial.aeval_X, hW]
    refine ⟨G'.map (MvPolynomial.map E.valuationRingMap), ?_, ?_⟩
    · rw [← E.hw, key]
      exact h1
    · rw [Polynomial.derivative_map, Polynomial.derivative_map, ← E.hw, key, ← Polynomial.derivative_map]
      exact h2
  r_eq := S'.r_eq.trans hr.symm
  s_eq := S'.s_eq.trans hs.symm
  dim_eq := S'.dim_eq.trans ht.symm

variable (hK : ∀ y, y ∈ K' ↔ ∃ x ∈ K, E.ι x = y) (S' : MonomialChart w' K')
  (hr : Desingularization.SemistableReduction.RegularModels.rationalRank k (restrict w K) = Desingularization.SemistableReduction.RegularModels.rationalRank k' (restrict w' K'))
  (hs : Desingularization.SemistableReduction.RegularModels.residueTranscendenceDegree k (restrict w K) = Desingularization.SemistableReduction.RegularModels.residueTranscendenceDegree k' (restrict w' K'))
  (ht : Algebra.trdeg k K = Algebra.trdeg k' K')

theorem monotone_comap {z : Ω} (h : S'.monomial (E.ι z)) : (E.comapMonomialChart hK S' hr hs ht).monomial z := by
  obtain ⟨γ, hγ, u, hu, hwu, a, heq⟩ := h
  refine ⟨E.e.symm γ, (_root_.map_ne_zero _).2 hγ, E.precomp u, E.mem_range_of_preimage hK S' hu,
    by rw [← E.hw, E.preimage_range hK S' hu]; exact hwu, a, E.ι.injective ?_⟩
  rw [heq, map_mul, map_mul, map_prod, E.ι_algEquiv_symm, E.preimage_range hK S' hu]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_zpow₀]
  exact congrArg (· ^ a i) (E.preimage_range hK S' (S'.x_mem i).1).symm

theorem hasCenter_comap {z : Ω} (h : S'.HasCenterOn (E.ι z)) : (E.comapMonomialChart hK S' hr hs ht).HasCenterOn z := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨E.monotone_comap hK S' hr hs ht h1, fun hz => h2 (by rw [E.hw]; exact hz), fun hz => ?_⟩
  obtain ⟨ϖ, hϖ, g, hg, heq⟩ := h3 (by rw [E.hw]; exact hz)
  refine ⟨E.e.symm ϖ, by rw [← E.hw, E.ι_algEquiv_symm]; exact hϖ, E.precomp g, E.mem_range_of_preimage hK S' hg, E.ι.injective ?_⟩
  rw [heq, map_mul, E.ι_algEquiv_symm, E.preimage_range hK S' hg]

theorem denominator_comap {A : Subalgebra (valuationRing k w) Ω} (h : S'.HasDenominatorsOver (E.mapSubring A)) :
    (E.comapMonomialChart hK S' hr hs ht).HasDenominatorsOver A := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨fun a ha => h1 (E.mem_map.2 ⟨a, ha, rfl⟩), fun f hf => ?_⟩
  obtain ⟨b', hb', hm, hfb⟩ := h2 (E.ι f) hf
  obtain ⟨b, hb, rfl⟩ := E.mem_map.1 hb'
  obtain ⟨z, hz, hze⟩ := E.mem_map.1 hfb
  refine ⟨b, hb, E.monotone_comap hK S' hr hs ht hm, ?_⟩
  rw [← map_mul] at hze
  rw [← E.ι.injective hze]
  exact hz

omit S' in
include E hK hr hs ht in
theorem lift_comap (h : LocalUniformizationAbove w' K') : LocalUniformizationAbove w K := by
  classical
  intro A hA Ψ hΨ
  obtain ⟨S', hD, hS⟩ := h (E.mapSubring A) (E.isAffine_map hK hA) (Ψ.image E.ι) (fun ψ hψ => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hψ
    exact ⟨(hK _).2 ⟨x, (hΨ x hx).1, rfl⟩, (map_ne_zero E.ι).2 (hΨ x hx).2⟩)
  exact ⟨E.comapMonomialChart hK S' hr hs ht, E.denominator_comap hK S' hr hs ht hD,
    fun ψ hψ => E.hasCenter_comap hK S' hr hs ht (hS _ (Finset.mem_image_of_mem _ hψ))⟩

end ValuationEmbedding
end Desingularization.SemistableReduction.RegularModels.PositiveCharacteristic.AbhyankarEqualityTransfer
