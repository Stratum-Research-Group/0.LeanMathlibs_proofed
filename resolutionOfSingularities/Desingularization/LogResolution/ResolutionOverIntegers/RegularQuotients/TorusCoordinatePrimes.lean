import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.ChartCoordinates
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.LaurentEvaluationPrimes
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc AddMonoidAlgebra
universe u

section
variable {Λ K₁ K₂ : Type u} [CommRing Λ] [Field K₁] [Algebra Λ K₁] [FaithfulSMul Λ K₁] [Field K₂]
  [Algebra K₁ K₂] [Algebra Λ K₂] [IsScalarTower Λ K₁ K₂] [FaithfulSMul Λ K₂]

theorem isPrime_span_coord_and_le_of_mem_span [IsNoetherianRing Λ] {jj r N : ℕ} {G : TorusGrading Λ K₁ jj} {A₁ : Subalgebra Λ K₁} {π : IdealSheaf Λ K₁}
    {E : Fin r → Subalgebra Λ K₁} {α : Fin r → ℕ} {B : Fin N → Subalgebra Λ K₁} {x : Fin N → Fin r → K₁}
    {lam : Fin r → K₂} {AA₀ : Subalgebra Λ K₂} (hA : IsNormalAffineChart A₁) (hdd : IsBoundaryDivisorData G (spec A₁) π E α B x)
    (hind : AlgebraicIndependent K₁ lam)
    (hspec : spec AA₀ = (⋃ a, spec (laurentChart (B a) (torusFiberCoords (x a) lam)))) (hl : ∀ i, lam i ∈ AA₀)
    (i : Fin r) :
    (Ideal.span {(⟨lam i, hl i⟩ : AA₀)}).IsPrime ∧
      ∀ j, (⟨lam j, hl j⟩ : AA₀) ∈ Ideal.span {(⟨lam i, hl i⟩ : AA₀)} → E i ≤ E j := by
  have hb := chartAxioms_of_isNoetherianRing Λ
  have hv := varietyProperties_of_gradingProperties Λ hb (gradingProperties_of_chartAxioms Λ hb)
  have hX : IsNormalVariety (spec A₁) := hv.spec_var hA
  have hl0 : ∀ j, lam j ≠ 0 := fun j => hind.ne_zero j
  have hx0 : ∀ a j, x a j ≠ 0 := fun a j => ((hdd.2.2.2.1 a).2.2.2.1 j).2.1
  have hxB : ∀ a j, x a j ∈ B a := fun a j => ((hdd.2.2.2.1 a).2.2.2.1 j).1
  have hxi : ∀ a j, (x a j)⁻¹ ≠ 0 := fun a j => inv_ne_zero (hx0 a j)
  have hz : ∀ a j, chartCoordinates (x a) lam j ≠ 0 := fun a j => mul_ne_zero ((map_ne_zero _).2 (hxi a j)) (hl0 j)
  have hmem : ∀ y : K₂, y ∈ AA₀ ↔ ∀ b, y ∈ laurentChart (B b) (chartCoordinates (x b) lam) := by
    intro y
    rw [hb.mem_local, hspec]
    simp only [torusFiberCoords_eq_chartCoordinates, Set.mem_iUnion, forall_exists_index]
    constructor
    · intro h b; rw [hb.mem_local]; exact fun R hR => h R b hR
    · intro h R b hR; exact (hb.mem_local.1 (h b)) R hR
  obtain ⟨a, ha⟩ := hdd.2.2.2.2 (E i) (hdd.1 i)
  have haE : B a ≤ E i := le_of_mem_spec hb ha
  have : IsLocalRing (E i) := hb.loc_iff.1 (hb.spec_iff.1 (hdd.1 i)).1
  let Ψ := laurentEval ((algebraMap K₁ K₂).comp (algebraMap (E i) K₁)) (chartCoordinates (x a) lam) (hz a)
  have hΨ : ∀ g, Ψ g = laurentEval (algebraMap K₁ K₂) (chartCoordinates (x a) lam) (hz a) (mapRingHom _ (algebraMap (E i) K₁) g) :=
    fun g => laurentEval_comp _ _ _ g
  have hinj : Function.Injective Ψ := by
    intro g g' h
    rw [hΨ, hΨ] at h
    exact mapRingHom_injective _ (fun p q h => Subtype.ext h) (laurentEval_scaled_injective hind hl0 _ (hxi a) (hz a) h)
  have hrange : ∀ y : AA₀, (AA₀.val : AA₀ →+* K₂) y ∈ Ψ.range := by
    intro y
    obtain ⟨g, hg⟩ := exists_laurentEval_eq_of_mem_laurentChart (B a) _ (hz a) ((hmem y).1 y.2 a)
    refine ⟨mapRingHom _ (Subalgebra.inclusion haE).toRingHom g, ?_⟩
    rw [hΨ, mapRingHom_comp]
    exact (laurentEval_comp ((algebraMap (E i) K₁).comp (Subalgebra.inclusion haE).toRingHom) _ _ g).symm.trans hg
  obtain ⟨ψ, hψ⟩ := exists_ringHom_residueField_laurent_of_injective Ψ hinj (AA₀.val : AA₀ →+* K₂) hrange
  have hψlam : ∀ j, ψ ⟨lam j, hl j⟩ = single (stdBasisVector j) (IsLocalRing.residue (E i) ⟨x a j, haE (hxB a j)⟩) := by
    intro j
    have h1 : Ψ (single (stdBasisVector j) ⟨x a j, haE (hxB a j)⟩) = (AA₀.val : AA₀ →+* K₂) ⟨lam j, hl j⟩ := by
      simp only [Ψ, laurentEval_single, laurentMonomial_stdBasisVector, chartCoordinates, RingHom.coe_comp, Function.comp_apply]
      rw [← mul_assoc, ← map_mul]
      change algebraMap K₁ K₂ (x a j * (x a j)⁻¹) * lam j = lam j
      rw [mul_inv_cancel₀ (hx0 a j), map_one, one_mul]
    rw [hψ _ _ h1, mapRingHom_single]
  have hker : Ideal.span {(⟨lam i, hl i⟩ : AA₀)} = RingHom.ker ψ := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, hψlam, single_eq_zero, residue_eq_zero_iff_not_isUnitIn hb]
      exact (coord_mem_nonUnitsIn_of_isLocalEquationChart (hdd.2.2.2.1 a) ha).2
    · intro y hy
      rw [RingHom.mem_ker] at hy
      obtain ⟨g, hg⟩ := hrange y
      have hG : ∀ k, ((g.coeff k : E i) : K₁) ∈ nonUnitsIn (E i) := by
        intro k
        have := congrArg (fun q => q.coeff k) ((hψ y g hg).symm.trans hy)
        simp only [coeff_mapRingHom, coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at this
        exact ⟨(g.coeff k).2, (residue_eq_zero_iff_not_isUnitIn hb _ _).1 this⟩
      have hyl : (y : K₂) / lam i ∈ AA₀ := by
        rw [hmem]
        intro b
        obtain ⟨gb, hgb⟩ := exists_laurentEval_eq_of_mem_laurentChart (B b) _ (hz b) ((hmem y).1 y.2 b)
        rw [laurentEval_comp] at hgb
        have hev : laurentEval (algebraMap K₁ K₂) (chartCoordinates (x b) lam) (hz b)
            (mapRingHom _ (algebraMap (B b) K₁) gb * single (-stdBasisVector i) (x b i)⁻¹) = (y : K₂) / lam i := by
          rw [map_mul, hgb, laurentEval_single, laurentMonomial_neg, laurentMonomial_stdBasisVector]
          have := (map_ne_zero (algebraMap K₁ K₂)).2 (hx0 b i)
          simp only [chartCoordinates, map_inv₀]
          field_simp
        rw [← hev]
        refine laurentEval_mem_laurentChart (B b) _ (hz b) _ fun k => ?_
        rw [coeff_mul_single_apply, neg_neg, ← div_eq_mul_inv, coeff_mapRingHom]
        refine div_coord_mem_of_mem_nonUnitsIn hb hv hX (hdd.2.2.2.1 b) (hdd.1 i) (gb.coeff (k + stdBasisVector i)).2 fun hEb => ?_
        have hrel := coeff_mul_laurentMonomial_eq_of_laurentEval_eq hind hl0 (fun j => (x a j)⁻¹) (fun j => (x b j)⁻¹) (hxi a) (hxi b) (hz a) (hz b)
          ((hΨ g).symm.trans (hg.trans hgb.symm)) (k + stdBasisVector i)
        simp only [coeff_mapRingHom] at hrel
        have hv0 : laurentMonomial (fun j => (x b j)⁻¹) (k + stdBasisVector i) ≠ 0 := laurentMonomial_ne_zero (hxi b) _
        have heq : algebraMap (B b) K₁ (gb.coeff (k + stdBasisVector i)) =
            ((g.coeff (k + stdBasisVector i) : E i) : K₁) * laurentMonomial (fun j => x b j / x a j) (k + stdBasisVector i) := by
          rw [(eq_div_iff hv0).2 hrel.symm, mul_div_assoc, laurentMonomial_div]
          simp only [inv_div_inv]
          rfl
        rw [heq]
        refine mul_mem_nonUnitsIn_of_isUnitIn (hG _) (isUnitIn_prod _ _ fun j _ => isUnitIn_zpow ?_ _)
        exact isUnitIn_coord_div_of_isLocalEquationChart (hdd.2.2.2.1 a) (hdd.2.2.2.1 b) ha hEb j
      refine Ideal.mem_span_singleton'.2 ⟨⟨(y : K₂) / lam i, hyl⟩, Subtype.ext ?_⟩
      change (y : K₂) / lam i * lam i = y
      exact div_mul_cancel₀ _ (hl0 i)
  refine ⟨by rw [hker]; exact RingHom.ker_isPrime ψ, fun j hj => ?_⟩
  rw [hker, RingHom.mem_ker, hψlam, single_eq_zero, residue_eq_zero_iff_not_isUnitIn hb] at hj
  by_contra h
  exact hj (((hdd.2.2.2.1 a).2.2.2.2.2 (E i) ha j).2 h)

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.LaurentEvaluationPrimes

namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc
universe u

theorem torusCoordsSpanDistinctPrimes (Λ : Type u) [CommRing Λ] [IsNoetherianRing Λ] : TorusCoordsSpanDistinctPrimes Λ := by
  intro K₁ _ _ _ K₂ _ _ _ _ _ jj r N G A₁ π E α B x lam AA₀ hA hdd hind _ _ hspec hl
  refine ⟨fun i => (LaurentEvaluationPrimes.isPrime_span_coord_and_le_of_mem_span hA hdd hind hspec hl i).1, fun i i' h => hdd.2.1 i i' (le_antisymm ?_ ?_)⟩
  · exact (LaurentEvaluationPrimes.isPrime_span_coord_and_le_of_mem_span hA hdd hind hspec hl i).2 i' (h ▸ Ideal.mem_span_singleton_self _)
  · exact (LaurentEvaluationPrimes.isPrime_span_coord_and_le_of_mem_span hA hdd hind hspec hl i').2 i (h.symm ▸ Ideal.mem_span_singleton_self _)

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
