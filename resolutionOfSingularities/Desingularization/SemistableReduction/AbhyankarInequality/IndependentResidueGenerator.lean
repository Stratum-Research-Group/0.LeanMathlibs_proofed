import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.AbhyankarInequality.ResidueIndependenceBound
open IntermediateField
open scoped NNReal
open MvPolynomial

universe u
namespace Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependenceBound

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω] {w : Valuation Ω ℝ≥0}

open Desingularization.SemistableReduction.ImmediateExtensions.ValuationSubalgebraRanks Polynomial

set_option maxHeartbeats 1600000 in
theorem exists_algebraicIndependentResidues_separable_generator [Desingularization.PerfectBaseField k] (hw : IsTrivialOnBase k Ω w) (hH : NewtonHenselPolynomial k Ω w) (K : IntermediateField k Ω)
    [Algebra.EssFiniteType k (residueSubfield hw K)] :
    ∃ (s : ℕ) (W : Fin s → Ω) (θ : Ω), (∀ l, W l ∈ K) ∧ Desingularization.AlgebraicIndependentResidues k w W ∧ θ ∈ Desingularization.henselization w K ∧
      IsSeparable (adjoin k (Set.range W)) θ ∧
      (∀ c ∈ adjoin k (insert θ (Set.range W)), c ≠ 0 → w c = 1) ∧
      (∀ u ∈ K, w u = 1 → ∃ c ∈ adjoin k (insert θ (Set.range W)), c ≠ 0 ∧ w (u - c) < 1) ∧
      (∀ (m : ℕ) (W' : Fin m → Ω), (∀ l, W' l ∈ K) → Desingularization.AlgebraicIndependentResidues k w W' → m ≤ s) := by
  obtain ⟨s, Wb, α, hWb, hsep, hgen, halg⟩ := exists_separable_generator_residueSubfield hw K
  obtain ⟨W, hWK, hW1, hWr, hW⟩ := exists_lift_algebraicIndependentResidues hw Wb hWb
  obtain ⟨ψ, hψ⟩ := exists_ringEquiv_adjoin_residue hw Wb hWb hW1 hWr hW
  have hle : ∀ f : adjoin k (Set.range W), w (f : Ω) ≤ 1 := fun f => (valuation_eq_one_of_mem_adjoin hW f.2).1
  have hF'K : adjoin k (Set.range W) ≤ K := adjoin_le_iff.2 (by rintro _ ⟨l, rfl⟩; exact hWK l)
  have hint : IsIntegral (adjoin k (Set.range Wb)) α := hsep.isIntegral
  set gb := minpoly (adjoin k (Set.range Wb)) α with hgbdef
  have hgbm : gb.Monic := minpoly.monic hint
  have hgb0 : aeval α gb = 0 := minpoly.aeval _ α
  set gF : Polynomial (adjoin k (Set.range W)) :=
    gb.map (ψ.symm : adjoin k (Set.range Wb) →+* adjoin k (Set.range W)) with hgFdef
  have hgFm : gF.Monic := hgbm.map _
  have hmapid : ∀ hb : Polynomial (adjoin k (Set.range Wb)),
      (hb.map (ψ.symm : adjoin k (Set.range Wb) →+* adjoin k (Set.range W))).map
        (ψ : adjoin k (Set.range W) →+* adjoin k (Set.range Wb)) = hb := by
    intro hb
    rw [Polynomial.map_map]
    convert Polynomial.map_id
    ext e; simp
  have hgF : gF.map (ψ : adjoin k (Set.range W) →+* adjoin k (Set.range Wb)) = gb := hmapid gb
  set g := gF.map (algebraMap (adjoin k (Set.range W)) Ω) with hgdef
  have hLg : LiftsResidually hw K g (gb.map (algebraMap (adjoin k (Set.range Wb)) (residueSubfield hw K))) := by
    have := liftsResidually_map_of_ringEquiv hw ψ hψ hle gF; rwa [hgF] at this
  have hα : ∃ a ∈ K, w a ≤ 1 ∧ residue hw a = ((α : residueSubfield hw K) : ResidueField hw) := α.2
  obtain ⟨θ₀, hθ₀K, hθ₀1, hθ₀r⟩ := hα
  have hd0 : aeval α (derivative gb) ≠ 0 := hsep.aeval_derivative_ne_zero hgb0
  have hv0 := liftsResidually_eval hw hLg hθ₀1 hθ₀r
  rw [eval_map_algebraMap gb α, hgb0] at hv0
  have hv1 := liftsResidually_eval hw (liftsResidually_derivative hw hLg) hθ₀1 hθ₀r
  rw [derivative_map gb, eval_map_algebraMap (derivative gb) α] at hv1
  have hg0 : w (g.eval θ₀) < 1 := (residue_eq_zero_iff hw hv0.1).1 (by rw [hv0.2]; simp)
  have hg1 : w ((derivative g).eval θ₀) = 1 := le_antisymm hv1.1 (not_lt.1 fun h => hd0 (by
    have := (residue_eq_zero_iff hw hv1.1).2 h; rw [hv1.2] at this; exact Subtype.ext this))
  have hcoef : ∀ i, g.coeff i ∈ Desingularization.henselization w K ∧ w (g.coeff i) ≤ 1 := fun i =>
    ⟨mem_henselization_of_mem (by rw [hgdef, Polynomial.coeff_map]; exact hF'K (gF.coeff i).2), (hLg i).1⟩
  obtain ⟨θ, hθh, hθ0, hθd, -⟩ := hH.1 K g θ₀ hcoef (mem_henselization_of_mem hθ₀K) hθ₀1
    (by rw [hg1, one_pow]; exact hg0)
  rw [hg1] at hθd
  have hθ1 : w θ ≤ 1 := by
    have : θ = θ₀ + (θ - θ₀) := by ring
    rw [this]; exact (w.map_add _ _).trans (max_le hθ₀1 hθd.le)
  have hθr : residue hw θ = ((α : residueSubfield hw K) : ResidueField hw) := by rw [residue_eq_of_valuation_sub_lt_one hw hθ1 hθ₀1 hθd, hθ₀r]
  have hv2 := liftsResidually_eval hw (liftsResidually_derivative hw hLg) hθ1 hθr
  rw [derivative_map gb, eval_map_algebraMap (derivative gb) α] at hv2
  have hg2 : w ((derivative g).eval θ) = 1 := le_antisymm hv2.1 (not_lt.1 fun h => hd0 (by
    have := (residue_eq_zero_iff hw hv2.1).2 h; rw [hv2.2] at this; exact Subtype.ext this))
  have hθroot : aeval θ gF = 0 := by rw [← eval_map_algebraMap]; exact hθ0
  have hθint : IsIntegral (adjoin k (Set.range W)) θ :=
    ⟨gF, hgFm, by rw [← Polynomial.aeval_def]; exact hθroot⟩
  have hθsep : IsSeparable (adjoin k (Set.range W)) θ := by
    show (minpoly (adjoin k (Set.range W)) θ).Separable
    rw [separable_iff_derivative_ne_zero (minpoly.irreducible hθint)]
    intro hder
    obtain ⟨q, hq⟩ := minpoly.dvd (adjoin k (Set.range W)) θ hθroot
    have h1 : aeval θ (derivative gF) = 0 := by
      rw [hq, derivative_mul, hder, zero_mul, zero_add, map_mul, minpoly.aeval, zero_mul]
    have h2 : (derivative g).eval θ = 0 := by
      rw [hgdef, derivative_map, eval_map_algebraMap]; exact h1
    rw [h2, map_zero] at hg2; exact zero_ne_one hg2
  have hκ : adjoin k (insert θ (Set.range W)) =
      (adjoin (adjoin k (Set.range W)) {θ}).restrictScalars k := by
    rw [adjoin_adjoin_left, Set.insert_eq, Set.union_comm]
  have hmemκ : ∀ c ∈ adjoin k (insert θ (Set.range W)),
      ∃ h : Polynomial (adjoin k (Set.range W)), c = aeval θ h := by
    intro c hc
    rw [hκ] at hc
    have hc' : c ∈ ((adjoin k (Set.range W))⟮θ⟯).toSubalgebra := hc
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic hθint.isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at hc'
    obtain ⟨h, rfl⟩ := hc'
    exact ⟨h, rfl⟩
  have hκmem : ∀ h : Polynomial (adjoin k (Set.range W)),
      aeval θ h ∈ adjoin k (insert θ (Set.range W)) := by
    intro h
    rw [hκ]
    show aeval θ h ∈ (adjoin k (Set.range W))⟮θ⟯
    exact IntermediateField.algebra_adjoin_le_adjoin _ _
      (by rw [Algebra.adjoin_singleton_eq_range_aeval]; exact ⟨h, rfl⟩)
  have hres : ∀ h : Polynomial (adjoin k (Set.range W)), w (aeval θ h) ≤ 1 ∧
      residue hw (aeval θ h) = ((aeval α (h.map (ψ : adjoin k (Set.range W) →+* adjoin k (Set.range Wb)))
        : residueSubfield hw K) : ResidueField hw) := by
    intro h
    have := liftsResidually_eval hw (liftsResidually_map_of_ringEquiv hw ψ hψ hle h) hθ1 hθr
    rwa [eval_map_algebraMap, eval_map_algebraMap] at this
  refine ⟨s, W, θ, hWK, hW, hθh, hθsep, ?_, ?_,
    fun m W' hW'K hW' => card_le_of_algebraicIndependentResidues hw Wb halg W' hW'K hW'⟩
  · intro c hc hc0
    obtain ⟨h, rfl⟩ := hmemκ c hc
    obtain ⟨p, hdeg0, hpe⟩ : ∃ p : Polynomial (adjoin k (Set.range W)), p.degree < gF.degree ∧
        aeval θ p = aeval θ h :=
      ⟨h %ₘ gF, degree_modByMonic_lt h hgFm, aeval_modByMonic_eq_self_of_root hθroot⟩
    rw [← hpe] at hc0 ⊢
    have hh' : p ≠ 0 := fun e => hc0 (by rw [e, map_zero])
    have hdeg : (p.map (ψ : adjoin k (Set.range W) →+* adjoin k (Set.range Wb))).degree
        < gb.degree := by
      rw [degree_map_eq_of_injective ψ.injective, ← hgF, degree_map_eq_of_injective ψ.injective]
      exact hdeg0
    have hne : aeval α (p.map (ψ : adjoin k (Set.range W) →+* adjoin k (Set.range Wb))) ≠ 0 := by
      intro h0
      have hne0 : p.map (ψ : adjoin k (Set.range W) →+* adjoin k (Set.range Wb)) ≠ 0 :=
        (Polynomial.map_ne_zero_iff
          (f := (ψ : adjoin k (Set.range W) →+* adjoin k (Set.range Wb))) ψ.injective).2 hh'
      have := minpoly.degree_le_of_ne_zero (adjoin k (Set.range Wb)) α hne0 h0
      exact absurd hdeg (not_lt.2 this)
    have h1 := (hres p).1
    have h2 := (hres p).2
    refine le_antisymm h1 (not_lt.1 fun hlt => hne ?_)
    have h3 : residue hw (aeval θ p) = 0 := (residue_eq_zero_iff hw h1).2 hlt
    rw [h3] at h2
    exact Subtype.ext h2.symm
  · intro u huK hu1
    obtain ⟨hb, hhb⟩ := hgen ⟨residue hw u, residue_mem_residueSubfield hw huK hu1.le⟩
    obtain ⟨h1, h2⟩ := hres (hb.map (ψ.symm : adjoin k (Set.range Wb) →+* adjoin k (Set.range W)))
    rw [hmapid, hhb] at h2
    have h2' : residue hw (aeval θ (hb.map (ψ.symm : adjoin k (Set.range Wb) →+* adjoin k (Set.range W))))
        = residue hw u := h2
    refine ⟨_, hκmem _, fun e => residue_ne_zero hw hu1 (by rw [← h2', e, residue_zero hw]), ?_⟩
    exact valuation_sub_lt_one_of_residue_eq hw hu1.le h1 h2'.symm

end Desingularization.SemistableReduction.ImmediateExtensions.AbhyankarIndependenceBound
