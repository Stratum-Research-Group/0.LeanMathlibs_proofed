import Desingularization.LogResolution.FFiniteResolution.LogRegularFFinite.LogChartRing
import Desingularization.LogResolution.LogChartAlgebra.LocalizationAxiomsOfCharts
open scoped BigOperators
namespace Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
open Desingularization.LogResolution.BallPresentations Desingularization.LogRegularModels Desingularization.LogResolution.BirationalAlgebra Desingularization.LogResolution.BirationalAlgebra.LogCharts Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing Desingularization.LogResolution.Torification
universe u

namespace MonomialGenerationCharacters
variable {k K : Type u} [Field k] [Field K] [Algebra k K] {Λ : Type} [AddCommGroup Λ] {χ : Λ → K} {d : ℕ}
  {W : Fin d → K}

noncomputable def characterUnitsHom (hC : IsCharacter k χ W) : Multiplicative Λ →* Kˣ where
  toFun x := ⟨χ x.toAdd, χ (-x.toAdd), by rw [← hC.2, add_neg_cancel, hC.1], by rw [← hC.2, neg_add_cancel, hC.1]⟩
  map_one' := Units.ext hC.1
  map_mul' x y := Units.ext (hC.2 _ _)

theorem coe_characterUnitsHom (hC : IsCharacter k χ W) (x : Λ) : ((characterUnitsHom hC (Multiplicative.ofAdd x) : Kˣ) : K) = χ x := rfl

theorem character_sum_zsmul_eq_prod_zpow (hC : IsCharacter k χ W) {ι : Type} (s : Finset ι) (a : ι → ℤ) (v : ι → Λ) :
    χ (∑ i ∈ s, a i • v i) = ((∏ i ∈ s, characterUnitsHom hC (Multiplicative.ofAdd (v i)) ^ a i : Kˣ) : K) := by
  rw [← coe_characterUnitsHom hC, ofAdd_sum, map_prod]
  simp [ofAdd_zsmul, map_zpow]

theorem character_sum_nsmul_eq_prod_pow (hC : IsCharacter k χ W) {ι : Type} (s : Finset ι) (a : ι → ℕ) (v : ι → Λ) :
    χ (∑ i ∈ s, a i • v i) = ∏ i ∈ s, χ (v i) ^ a i := by
  have h := character_sum_zsmul_eq_prod_zpow hC s (fun i => (a i : ℤ)) v
  simp only [natCast_zsmul] at h
  rw [h, Units.coe_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_characterUnitsHom]

variable {r f : ℕ}

noncomputable def basisCoordUnit (hC : IsCharacter k χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (i : Fin r) : Kˣ :=
  characterUnitsHom hC (Multiplicative.ofAdd (ψ.symm (Pi.single i 1, 0)))

def basisCoordY (χ : Λ → K) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (j : Fin f) : K := χ (ψ.symm (0, Pi.single j 1))

theorem laurentMonomial_basisCoordUnit (hC : IsCharacter k χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (a : Fin r → ℤ) :
    laurentMonomial (basisCoordUnit hC ψ) a = χ (ψ.symm (a, 0)) := by
  have key : ψ.symm (a, 0) = ∑ i, a i • ψ.symm (Pi.single i 1, 0) := by
    simp_rw [← map_zsmul, ← map_sum]
    congr 1
    ext j
    · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
    · simp [Prod.snd_sum]
  rw [key, character_sum_zsmul_eq_prod_zpow hC, laurentMonomial]
  rfl

theorem prod_basisCoordY_pow (hC : IsCharacter k χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (n : Fin f → ℕ) :
    ∏ j, basisCoordY χ ψ j ^ n j = χ (ψ.symm (0, fun j => (n j : ℤ))) := by
  have key : ψ.symm (0, fun j => (n j : ℤ)) = ∑ j, n j • ψ.symm (0, Pi.single j 1) := by
    simp_rw [← map_nsmul, ← map_sum]
    congr 1
    ext j
    · simp [Prod.fst_sum]
    · simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
  rw [key, character_sum_nsmul_eq_prod_pow hC]
  rfl

theorem character_symm_eq_mul (hC : IsCharacter k χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (a : Fin r → ℤ) (m : Fin f → ℤ) :
    χ (ψ.symm (a, m)) = χ (ψ.symm (a, 0)) * χ (ψ.symm (0, m)) := by
  rw [← hC.2, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

theorem exists_character_eq_laurentMonomial_mul_prod (hC : IsCharacter k χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (Q' : Set Λ)
    (Q'' : AddSubmonoid (Fin r → ℤ)) (hQ' : ∀ x, x ∈ Q' ↔ (ψ x).1 ∈ Q'' ∧ ∀ j, 0 ≤ (ψ x).2 j) (z : Λ) (hz : z ∈ Q') :
    ∃ a ∈ Q'', ∃ n : Fin f → ℕ, χ z = laurentMonomial (basisCoordUnit hC ψ) a * ∏ j, basisCoordY χ ψ j ^ n j := by
  obtain ⟨h1, h2⟩ := (hQ' z).1 hz
  have hz' : z = ψ.symm ((ψ z).1, fun j => (((ψ z).2 j).toNat : ℤ)) := by
    apply ψ.injective
    rw [AddEquiv.apply_symm_apply]
    ext j
    · rfl
    · simp [Int.toNat_of_nonneg (h2 j)]
  refine ⟨_, h1, fun j => ((ψ z).2 j).toNat, ?_⟩
  rw [laurentMonomial_basisCoordUnit hC, prod_basisCoordY_pow hC, ← character_symm_eq_mul hC, ← hz']

theorem monomialSubalgebra_eq_monoidSubalgebra (hC : IsCharacter k χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (Q' : Set Λ)
    (Q'' : AddSubmonoid (Fin r → ℤ)) (hQ' : ∀ x, x ∈ Q' ↔ (ψ x).1 ∈ Q'' ∧ ∀ j, 0 ≤ (ψ x).2 j) :
    monomialSubalgebra (k := k) (basisCoordUnit hC ψ) Q'' (basisCoordY χ ψ) W = monoidSubalgebra k χ Q' W := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    rintro x ((⟨a, ha, rfl⟩ | ⟨j, rfl⟩) | ⟨l, rfl⟩)
    · rw [laurentMonomial_basisCoordUnit hC]
      exact Algebra.subset_adjoin (Or.inl ⟨ψ.symm (a, 0), (hQ' _).2 ⟨by simp [ha], by simp⟩, rfl⟩)
    · refine Algebra.subset_adjoin (Or.inl ⟨ψ.symm (0, Pi.single j 1), (hQ' _).2 ⟨by simp, ?_⟩, rfl⟩)
      intro i
      simp only [AddEquiv.apply_symm_apply, Pi.single_apply]
      split_ifs <;> norm_num
    · exact Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)
  · apply Algebra.adjoin_le
    rintro x (⟨z, hz, rfl⟩ | ⟨l, rfl⟩)
    · obtain ⟨a, ha, n, hn⟩ := exists_character_eq_laurentMonomial_mul_prod hC ψ Q' Q'' hQ' z hz
      rw [hn]
      refine mul_mem (Algebra.subset_adjoin (Or.inl (Or.inl ⟨_, ha, rfl⟩))) (prod_mem fun j _ => pow_mem ?_ _)
      exact Algebra.subset_adjoin (Or.inl (Or.inr ⟨j, rfl⟩))
    · exact Algebra.subset_adjoin (Or.inr ⟨l, rfl⟩)

theorem isGeneratedByPthPowersAndMonomials_of_isGeneratedOverPthPowers (hC : IsCharacter k χ W) (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) (Q' : Set Λ)
    (Q'' : AddSubmonoid (Fin r → ℤ)) (hQ' : ∀ x, x ∈ Q' ↔ (ψ x).1 ∈ Q'' ∧ ∀ j, 0 ≤ (ψ x).2 j)
    (A : Subalgebra k K) (hU : IsGeneratedOverPthPowers (χ '' Q' ∪ Set.range W) A) : IsGeneratedByPthPowersAndMonomials A (basisCoordUnit hC ψ) Q'' (basisCoordY χ ψ) W := by
  intro x hx
  refine (Subring.closure_le.2 ?_) (hU hx)
  rintro z (hz | ⟨z, hz, rfl⟩ | ⟨l, rfl⟩)
  · exact Subring.subset_closure (Or.inl (Or.inl (Or.inl hz)))
  · obtain ⟨a, ha, n, hn⟩ := exists_character_eq_laurentMonomial_mul_prod hC ψ Q' Q'' hQ' z hz
    rw [hn]
    change _ ∈ Subring.closure (({x | ∃ a ∈ A, x = a ^ ringExpChar K} ∪ {f | ∃ a ∈ Q'', f = laurentMonomial (basisCoordUnit hC ψ) a} ∪
      Set.range (basisCoordY χ ψ) ∪ Set.range W : Set K))
    refine mul_mem (Subring.subset_closure (Or.inl (Or.inl (Or.inr ⟨a, ha, rfl⟩)))) ?_
    refine prod_mem fun j _ => ?_
    apply _root_.pow_mem
    exact Subring.subset_closure (Or.inl (Or.inr ⟨j, rfl⟩))
  · exact Subring.subset_closure (Or.inr ⟨l, rfl⟩)

theorem finrank_eq_add (ψ : Λ ≃+ (Fin r → ℤ) × (Fin f → ℤ)) : Module.finrank ℤ Λ = r + f := by
  rw [ψ.toIntLinearEquiv.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun]

theorem isIntegral_of_le {S T : Subalgebra k K} (h : S ≤ T) {x : K} (hx : IsIntegral S x) :
    IsIntegral T x := by
  obtain ⟨q, hq, hq0⟩ := hx
  refine ⟨q.map (Subalgebra.inclusion h), hq.map _, ?_⟩
  rw [Polynomial.eval₂_map]
  exact hq0

theorem le_of_mem_spec {A R : Subalgebra k K} (hR : R ∈ Desingularization.LogRegularModels.spec A) : A ≤ R := by
  obtain ⟨p, -, rfl⟩ := hR
  exact fun x hx => Algebra.subset_adjoin (Or.inl hx)

end MonomialGenerationCharacters
open Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite.MonomialGenerationCharacters

theorem splitMonoidChartGood_of_frobeniusFinite (k : Type u) [Field k] [Desingularization.LogResolution.FrobeniusFinite k] (p : ℕ) [Fact p.Prime] [CharP k p]
    (hCG : WeakLogChartRingPointsGood k) (hNG : GoodPointIsNormalOfFG k) : SplitMonoidChartGood k := by
  intro K _ _ Λ _ χ Q' a₀ d W A hC hS hAfg hfrac hH
  obtain ⟨hPM, hU, hpd⟩ := hH
  obtain ⟨r, f, ψ, Q'', hfg, hsat, hgen, hQ', ha2, ha1, hunit⟩ := hS
  have hmono : laurentMonomial (basisCoordUnit hC ψ) (ψ a₀).1 = χ a₀ := by
    rw [laurentMonomial_basisCoordUnit hC]
    congr 1
    rw [← ha2]
    simp
  have hP : monomialSubalgebra (k := k) (basisCoordUnit hC ψ) Q'' (basisCoordY χ ψ) W ≤ A := by
    rw [monomialSubalgebra_eq_monoidSubalgebra hC ψ Q' Q'' hQ']
    exact hPM
  have hG := isGeneratedByPthPowersAndMonomials_of_isGeneratedOverPthPowers hC ψ Q' Q'' hQ' A hU
  have hpd' : HasPDegree (ringExpChar K) K (r + f + d) := by
    rw [← finrank_eq_add ψ]
    exact hpd
  let π₀ : Desingularization.LogRegularModels.IdealSheaf k K := fun _ => {χ a₀}
  have hL : IsWeakLogChartRing π₀ A (basisCoordUnit hC ψ) Q'' (basisCoordY χ ψ) W (ψ a₀).1 :=
    ⟨⟨hAfg, hfrac⟩, hfg, hsat, hgen, ⟨hP, hG⟩, hpd', ha1, hunit, fun R _ => by rw [hmono]⟩
  have hgood : ∀ R ∈ Desingularization.LogRegularModels.spec A, IsLogRegularFFinite π₀ R := hCG K π₀ A r f d _ Q'' _ W _ hL
  have hnorm : ∀ x : K, IsIntegral A x → x ∈ A := by
    intro x hx
    refine (localizationAxioms k).mem_local.2 fun R hR => ?_
    exact hNG K π₀ A R hAfg hfrac hR (hgood R hR) x (isIntegral_of_le (le_of_mem_spec hR) hx)
  refine ⟨⟨hAfg, hfrac, hnorm⟩, fun R hR π hπ => ?_⟩
  obtain ⟨C⟩ := hgood R hR
  obtain ⟨b, hb, hbu, hbr⟩ := C.bdry
  exact ⟨{ C with bdry := ⟨b, hb, hbu, hπ.trans hbr⟩ }⟩

end Desingularization.LogResolution.FFiniteRings.NullAdmissibleCubes.LogChartRing.FrobeniusFinite
