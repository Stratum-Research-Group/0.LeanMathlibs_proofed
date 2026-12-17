import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.PolynomialsWithCoeffsIn
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartPoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorusTorsorIsAffine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JouanolouTrick MvPolynomial
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

theorem coe_ne_zero_of_not_mem {A : Subalgebra Λ K} {M : Ideal A} {b : A} (hb : b ∉ M) : (b : K) ≠ 0 := by
  intro h
  apply hb
  rw [show b = 0 from Subtype.ext h]
  exact M.zero_mem

theorem exists_eq_div_of_mem_localizationAt {A : Subalgebra Λ K} {M : Ideal A} (hM : M.IsPrime) {x : K} (hx : x ∈ localizationAt A M) :
    ∃ c b : A, b ∉ M ∧ x = c / b := by
  have h1 : (1 : A) ∉ M := fun h => hM.ne_top ((Ideal.eq_top_iff_one M).2 h)
  unfold localizationAt at hx
  induction hx using Algebra.adjoin_induction with
  | mem y hy =>
    rcases hy with hy | ⟨b, hb, rfl⟩
    · exact ⟨⟨y, hy⟩, 1, h1, by simp⟩
    · exact ⟨1, b, hb, by simp⟩
  | algebraMap c => exact ⟨algebraMap Λ A c, 1, h1, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c₁, b₁, hb₁, rfl⟩ := hx
    obtain ⟨c₂, b₂, hb₂, rfl⟩ := hy
    refine ⟨c₁ * b₂ + c₂ * b₁, b₁ * b₂, fun h => (hM.mem_or_mem h).elim hb₁ hb₂, ?_⟩
    rw [div_add_div _ _ (coe_ne_zero_of_not_mem hb₁) (coe_ne_zero_of_not_mem hb₂)]
    push_cast
    ring
  | mul x y _ _ hx hy =>
    obtain ⟨c₁, b₁, hb₁, rfl⟩ := hx
    obtain ⟨c₂, b₂, hb₂, rfl⟩ := hy
    refine ⟨c₁ * c₂, b₁ * b₂, fun h => (hM.mem_or_mem h).elim hb₁ hb₂, ?_⟩
    rw [div_mul_div_comm]
    push_cast
    rfl

theorem not_isUnitIn_localizationAt {A : Subalgebra Λ K} {M : Ideal A} (hM : M.IsPrime) {a : A} (ha : a ∈ M) :
    ¬ IsUnitIn (localizationAt A M) (a : K) := by
  rintro ⟨-, ha0, hinv⟩
  obtain ⟨c, b, hb, he⟩ := exists_eq_div_of_mem_localizationAt hM hinv
  have hb0 := coe_ne_zero_of_not_mem hb
  have e : (b : K) = a * c := by
    have h1 : (a : K) * (c / b) = 1 := by rw [← he, mul_inv_cancel₀ ha0]
    rw [mul_div_assoc', div_eq_one_iff_eq hb0] at h1
    exact h1.symm
  apply hb
  rw [show b = a * c from Subtype.ext (by rw [e]; rfl)]
  exact M.mul_mem_right c ha
end

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {r : ℕ}

theorem isUnitIn_comapBase {R' : Subalgebra Λ K'} {y : K} (h : IsUnitIn R' (algebraMap K K' y)) : IsUnitIn (comapBase (K := K) R') y :=
  ⟨h.1, fun h0 => h.2.1 (by rw [h0, map_zero]), by show algebraMap K K' y⁻¹ ∈ R'; rw [map_inv₀]; exact h.2.2⟩

theorem comapBase_mem_spec [FaithfulSMul Λ K] [FaithfulSMul Λ K'] (hb : ChartAxioms Λ) (B : Subalgebra Λ K)
    (z : Fin r → K') (hz : AlgebraicIndependent K z) {R' : Subalgebra Λ K'}
    (hR' : R' ∈ spec (laurentChart B z)) : comapBase (K := K) R' ∈ spec B := by
  obtain ⟨hloc, hLR, hfr⟩ := hb.spec_iff.1 hR'
  refine hb.spec_iff.2 ⟨isLocalSubalgebra_comapBase hloc, fun b hb' => hLR (algebraMap_mem_laurentChart z hb'), fun x hx => ?_⟩
  have hx' : algebraMap K K' x ∈ R' := hx
  obtain ⟨a, ha, c, hc, hcu, hxe⟩ := hfr _ hx'
  obtain ⟨N₁, h₁⟩ := exists_isPolynomialWithCoeffsIn_mul_coordProd_pow B z hz hc
  obtain ⟨N₂, h₂⟩ := exists_isPolynomialWithCoeffsIn_mul_coordProd_pow B z hz ha
  obtain ⟨Q₁, hQ₁, hE₁⟩ := isPolynomialWithCoeffsIn_mul_coordProd_pow (isSubmoduleCarrier_self B) h₁ N₂
  obtain ⟨Q₂, hQ₂, hE₂⟩ := isPolynomialWithCoeffsIn_mul_coordProd_pow (isSubmoduleCarrier_self B) h₂ N₁
  have hc0 : c ≠ 0 := hcu.2.1
  have heq : aeval z (C x * Q₁) = aeval z Q₂ := by
    rw [map_mul, aeval_C, hE₁, hE₂, hxe]
    field_simp
  have hQ : C x * Q₁ = Q₂ := (algebraicIndependent_iff_injective_aeval.1 hz) heq
  have hcoef : ∀ m, x * Q₁.coeff m = Q₂.coeff m := fun m => by rw [← coeff_C_mul, hQ]
  have hLe : laurentChart B z ≤ R' := hLR
  have hunit : IsUnitIn R' (aeval z Q₁) := by
    rw [hE₁]
    exact isUnitIn_mul (isUnitIn_mul hcu (isUnitIn_pow (isUnitIn_coordProd z hz hLe) N₁)) (isUnitIn_pow (isUnitIn_coordProd z hz hLe) N₂)
  obtain ⟨m, hm⟩ : ∃ m, IsUnitIn R' (algebraMap K K' (Q₁.coeff m)) := by
    by_contra hall
    simp only [not_exists] at hall
    have hmem := aeval_mem_spanIn (S := R') (T := nonUnitsIn R') z (fun i => hLe (mem_laurentChart B z i)) Q₁
      (fun m => ⟨hLe (algebraMap_mem_laurentChart z (hQ₁ m)), hall m⟩)
    rw [hb.nonU_add hloc] at hmem
    exact hmem.2 hunit
  have hm' := isUnitIn_comapBase hm
  refine ⟨Q₂.coeff m, hQ₂ m, Q₁.coeff m, hQ₁ m, hm', ?_⟩
  rw [← hcoef m, mul_div_assoc, div_self hm'.2.1, mul_one]
end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartPoints
