import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.ResiduePowerBasis
open Polynomial IntermediateField
open scoped Matrix

universe u
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
namespace StabilizerClosure

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {K₀ : Subfield Ω} {e : ℕ} {s : Fin e → Ω}

theorem card_le_degree [CompleteSpace Ω] [IsAlgClosed Ω]
    (hG : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
    (hs1 : ∀ i, ‖s i‖ ≤ 1) {θ : Ω} (hint : IsIntegral (compositeField K₀ s) θ) {f : ℕ} (z : Fin f → Ω)
    (hz : ∀ i, z i ∈ (compositeField K₀ s)⟮θ⟯) (hz1 : ∀ i, ‖z i‖ ≤ 1) (hb : minimalPolynomialIdeal K₀ s (fun i => residue (z i))) :
    f ≤ (minpoly (compositeField K₀ s) θ).natDegree := by
  set Kc := compositeField K₀ s
  have hli := linearIndependent_lift hG hs1 z hz1 hb
  let z' : Fin f → Kc⟮θ⟯ := fun i => ⟨z i, hz i⟩
  have hli' : LinearIndependent Kc z' := by
    apply LinearIndependent.of_comp (Kc⟮θ⟯).val.toLinearMap
    exact hli
  haveI := IntermediateField.adjoin.finiteDimensional hint
  have := hli'.fintype_card_le_finrank
  rw [Fintype.card_fin, IntermediateField.adjoin.finrank hint] at this
  exact this

end StabilizerClosure
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves

namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves
namespace StabilizerClosure

variable {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] {K₀ : Subfield Ω} {e : ℕ} {s : Fin e → Ω}

theorem charP_residueField (p : ℕ) [hp : Fact p.Prime] [CharP Ω p] : CharP (residueField Ω) p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out]
  have h0 : (p : integerRing Ω) = 0 := Subtype.ext (by simp)
  rw [← map_natCast (Ideal.Quotient.mk (maximalIdeal Ω)) p, h0, map_zero]

theorem isStable (p : ℕ) [Fact p.Prime] (hInt : integralDegree.{u} p) [CompleteSpace Ω] [IsAlgClosed Ω]
    [CharP Ω p] (hsph : Desingularization.SemistableReduction.RegularModels.GeometricFields.IsSphericallyComplete K₀) (honto : ∀ r : ℝ, 0 ≤ r → ∃ x ∈ K₀, ‖x‖ = r)
    {j : ℕ} (u : Fin j → Ω) (hu : ∀ i, u i ∈ K₀) (hu1 : ∀ i, ‖u i‖ ≤ 1)
    (hpb1 : ∀ x ∈ K₀, ∃ a : (Fin j → Fin p) → Ω, (∀ I, a I ∈ K₀) ∧
      x = ∑ I, (∏ i, u i ^ (I i : ℕ)) * a I ^ p)
    (hpb2 : ∀ a : (Fin j → Fin p) → Ω, (∀ I, a I ∈ K₀) → ∀ J,
      ‖a J‖ ^ p ≤ ‖∑ I, (∏ i, u i ^ (I i : ℕ)) * a I ^ p‖)
    (hG : ∀ G : MvPolynomial (Fin e) Ω, (∀ I, G.coeff I ∈ K₀) → ∀ I, ‖G.coeff I‖ ≤ ‖MvPolynomial.eval s G‖)
    (hs1 : ∀ i, ‖s i‖ ≤ 1) {θ : Ω} (hsep : IsSeparable (compositeField K₀ s) θ) :
    ∃ (f : ℕ) (z : Fin f → Ω), (∀ i, z i ∈ (compositeField K₀ s)⟮θ⟯ ∧ ‖z i‖ = 1) ∧
      ∀ y : Fin f → Ω, (∀ i, y i ∈ (compositeField K₀ s)⟮θ⟯ ∧ ‖y i - z i‖ < 1) →
        (∀ (a : Fin f → MvPolynomial (Fin e) K₀) i I,
          ‖(((a i).coeff I : K₀) : Ω)‖ ≤ ‖∑ k, y k * MvPolynomial.aeval s (a k)‖) ∧
        ∀ x ∈ (compositeField K₀ s)⟮θ⟯, ∃ c : Fin f → compositeField K₀ s, x = ∑ i, (c i : Ω) * y i := by
  classical
  haveI := charP_residueField (Ω := Ω) p
  have hp0 : 0 < p := (Fact.out : p.Prime).pos
  set Kc := compositeField K₀ s
  have hint : IsIntegral Kc θ := hsep.isIntegral
  obtain ⟨G, t, hGm, hGn, ht, hθt⟩ := exists_parameter honto hG hs1 hsep
  obtain ⟨hKt, hti, hγ⟩ := parameter_spec honto hGm hGn ht hθt hint
  set n := G.natDegree with hn
  have hn0 : 0 < n := by rw [hGn]; exact minpoly.natDegree_pos hint
  set cG := G.support.sup fun k => (G.coeff k).totalDegree
  have hcG : ∀ k, (G.coeff k).totalDegree ≤ cG := by
    intro k
    by_cases hk : k ∈ G.support
    · exact Finset.le_sup (f := fun k => (G.coeff k).totalDegree) hk
    · rw [notMem_support_iff.1 hk]; simp
  set adjoinThetaSubfield : Subfield Ω := (Kc⟮θ⟯).toSubfield
  have hK0T : K₀ ≤ adjoinThetaSubfield := fun x hx => IntermediateField.algebraMap_mem (Kc⟮θ⟯) (⟨x, groundField_le_topologicalClosure hx⟩ : Kc)
  have hσ : ∀ i, reducedSection s i ∈ residueSubring adjoinThetaSubfield := fun i =>
    residue_mem_residueSubspace (IntermediateField.algebraMap_mem (Kc⟮θ⟯) (⟨s i, generator_mem_topologicalClosure i⟩ : Kc)) (hs1 i)
  have hbound : ∀ (f : ℕ) (b : Fin f → residueField Ω), (∀ i, b i ∈ residueSubring adjoinThetaSubfield) →
      minimalPolynomialIdealLift (residueSubring K₀) (reducedSection s) b → f ≤ n := by
    intro f b hb hbI
    choose z hzT hz1 hzb using hb
    have := card_le_degree hG hs1 hint z hzT hz1 (by
      have : (fun i => residue (z i)) = b := funext hzb
      rw [this]; exact hbI)
    rw [hGn]; exact this
  obtain ⟨f, b, hbL, hbI, Δ, C, hΔ, hΔp⟩ := intDegree_apply (residueSubring K₀) (reducedSection s) p hInt (residueSubring adjoinThetaSubfield)
    (residueSubfield_mono hK0T) hσ (fun i => residue (u i)) (fun i => residue_mem_residueSubspace (hu i) (hu1 i))
    (span_powerBasis_eq_top p u hu hu1 hp0 hpb1 hpb2) (linearIndependent_powerBasis p u hu1 hp0 hpb2)
    (aeval_residue_injective K₀ hs1 (fun a I => AdmissibleBasis.gaussNorm_le hG a I)) n hbound
  have hfn : f ≤ n := hbound f b hbL hbI
  have hcount : ∀ m, n * (monomialSet e m).card ≤ f * (monomialSet e (m + (n * cG + C))).card := by
    intro m
    set w := weightFamily s t m n
    have hw := linearIndependent_weightedFamily hG hγ m
    let E := Fintype.equivFin (monomialSet e m × Fin n)
    set D := Fintype.card (monomialSet e m × Fin n)
    have hw' : LinearIndependent K₀ (w ∘ E.symm) := hw.comp _ E.symm.injective
    obtain ⟨yv, hyv1, hyvo, hyvs⟩ := gramDet_eq hsph honto D (w ∘ E.symm) hw'
    have hrange : Set.range (w ∘ E.symm) = Set.range w := E.symm.surjective.range_comp w
    have hry := residue_linearIndependent hyvo (fun k => (hyv1 k).le)
    have hmem : ∀ k, Δ * residue (yv k) ∈ Submodule.span (residueSubring K₀) (Set.range
        (fun q : (monomialSet e (m + n * cG + C)) × Fin f =>
          ((q.1 : Fin e →₀ ℕ).prod fun k d => reducedSection s k ^ d) * b q.2)) := by
      intro k
      have hyk : yv k ∈ Submodule.span K₀ (Set.range (weightFamily s t m G.natDegree)) := by
        have := hyvs k; rw [hrange] at this; exact this
      obtain ⟨hyKt, g, hgm, hgev, hgdeg⟩ := valuation_monomial_eq honto hG hs1 hGm hn0 ht hγ hti hcG (yv k) hyk (hyv1 k)
      have hx : residue (yv k) ∈ residueSubring adjoinThetaSubfield := residue_mem_residueSubspace (by show yv k ∈ Kc⟮θ⟯; rw [← hKt]; exact hyKt) (hyv1 k).le
      exact hΔp (m + n * cG) _ hx g hgm hgev hgdeg
    have hc := count_le (residueSubring K₀) _ Δ hΔ _ hry hmem
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin] at hc
    have hD : D = (monomialSet e m).card * n := by simp [D, Fintype.card_prod]
    rw [hD] at hc
    rw [← add_assoc, mul_comm n, mul_comm f]; exact hc
  have hnf : n ≤ f := card_growth_le n f (n * cG + C) e (fun m => (monomialSet e m).card) (one_le_card_monomials e)
    (card_monomials_le e) hcount
  have hfeq : f = n := le_antisymm hfn hnf
  choose z hzT hz1 hzb using hbL
  have hb0 : ∀ i, b i ≠ 0 := by
    intro i h0
    have := hbI (fun k => if k = i then 1 else 0) (by
      rw [Finset.sum_eq_single i]
      · simp [h0]
      · intro k _ hk; simp [hk]
      · simp) i
    simp at this
  have hzn : ∀ i, ‖z i‖ = 1 := fun i => norm_eq_one_of_residue_ne_zero (hz1 i) (by rw [hzb]; exact hb0 i)
  refine ⟨f, z, fun i => ⟨hzT i, hzn i⟩, fun y hy => ?_⟩
  have hy1 : ∀ i, ‖y i‖ ≤ 1 := fun i => by
    have : y i = (y i - z i) + z i := by ring
    rw [this]; exact (norm_add_le _ _).trans (max_le (hy i).2.le (hz1 i))
  have hyb : (fun i => residue (y i)) = b := funext fun i => by
    rw [← hzb i]; exact (residue_eq_iff (hy1 i) (hz1 i)).2 (hy i).2
  have hMPI : minimalPolynomialIdeal K₀ s (fun i => residue (y i)) := by rw [hyb]; exact hbI
  refine ⟨fun a i I => gaussNorm_orthonormal hG hs1 y hy1 hMPI a i I, fun x hx => ?_⟩
  have hli := linearIndependent_lift hG hs1 y hy1 hMPI
  let y' : Fin f → Kc⟮θ⟯ := fun i => ⟨y i, (hy i).1⟩
  have hli' : LinearIndependent Kc y' := LinearIndependent.of_comp (Kc⟮θ⟯).val.toLinearMap hli
  haveI := IntermediateField.adjoin.finiteDimensional hint
  have hspan := hli'.span_eq_top_of_card_eq_finrank' (by
    rw [Fintype.card_fin, IntermediateField.adjoin.finrank hint, hfeq, hGn])
  have hxm : (⟨x, hx⟩ : Kc⟮θ⟯) ∈ Submodule.span Kc (Set.range y') := by rw [hspan]; trivial
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Kc).1 hxm
  refine ⟨c, ?_⟩
  have := congrArg (Kc⟮θ⟯).val hc
  rw [map_sum] at this
  have h2 : (Kc⟮θ⟯).val ⟨x, hx⟩ = x := rfl
  rw [h2] at this
  rw [← this]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul]; rfl

end StabilizerClosure
end Desingularization.SemistableReduction.RegularModels.AdditiveCurves
