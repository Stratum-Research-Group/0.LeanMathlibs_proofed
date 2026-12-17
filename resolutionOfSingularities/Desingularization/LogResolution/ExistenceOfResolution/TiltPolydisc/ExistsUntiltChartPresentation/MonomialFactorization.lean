import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.UntiltChartSurjection
import Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LogLiftAndSncTheorems
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.EquivariantBoundaryVariety
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialDivisibility
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.StrictNormalCrossingsDescent
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.MonomialFactorization
section
section
open IsLocalRing
universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.prod_eq_prod_orderEmbOfFin {M : Type*} [CommMonoid M] {n : ℕ} (xs : Finset (Fin n)) (g : Fin n → M)
    (hg : ∀ l, l ∉ xs → g l = 1) : ∏ l, g l = ∏ j : Fin xs.card, g (xs.orderEmbOfFin rfl j) := by
  classical
  rw [← Finset.prod_subset (Finset.subset_univ xs) (fun l _ hl => hg l hl)]
  rw [← Finset.prod_coe_sort xs]
  exact (Fintype.prod_equiv (xs.orderIsoOfFin rfl).toEquiv _ _ (fun j => rfl)).symm

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K]

def _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.castPrime {j : ℕ} (F : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K j) (p : ℕ) (e : F.p = p) : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.EquivariantBoundaryVariety Λ K j :=
  { F with p := p, p_prime := e ▸ F.p_prime, p_nonunit := e ▸ F.p_nonunit, pπ := e ▸ F.pπ }

end

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K]

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.one_mem_spanIn_of_coprime {R : Subalgebra Λ K} {S : Set K} {a b : ℕ} (hab : Nat.Coprime a b)
    (ha : (a : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S) (hb : (b : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S) : (1 : K) ∈ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.spanIn R S := by
  have e := Nat.gcd_eq_gcd_ab a b
  rw [hab.gcd_eq_one, Nat.cast_one] at e
  have hR : ∀ z : ℤ, (z : K) ∈ R := fun z => by
    rw [← map_intCast (algebraMap Λ K)]; exact R.algebraMap_mem _
  have h1 : (1 : K) = ((a.gcdA b : ℤ) : K) * (a : K) + ((a.gcdB b : ℤ) : K) * (b : K) := by
    have h2 := congrArg (fun z : ℤ => (z : K)) e
    push_cast at h2
    rw [h2]; ring
  rw [h1]
  exact Submodule.add_mem _ (Submodule.smul_mem _ (⟨_, hR _⟩ : R) ha)
    (Submodule.smul_mem _ (⟨_, hR _⟩ : R) hb)

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.natCast_ne_zero_of_isLocalization (M : Submonoid ℤ) [IsLocalization M Λ] (q : ℕ) (hq : q ≠ 0) : (q : K) ≠ 0 := by
  intro h0
  have h1 : algebraMap Λ K (q : Λ) = 0 := by rw [map_natCast]; exact h0
  have h2 : (q : Λ) = 0 := (FaithfulSMul.algebraMap_injective Λ K) (by rw [h1, map_zero])
  have h3 : algebraMap ℤ Λ (q : ℤ) = 0 := by rw [map_natCast]; exact h2
  obtain ⟨m, hm⟩ := (IsLocalization.map_eq_zero_iff M Λ (q : ℤ)).1 h3
  have hm0 : (m : ℤ) = 0 := by
    rcases mul_eq_zero.1 hm with h | h
    · exact h
    · exact absurd h (by exact_mod_cast hq)
  have hu : IsUnit (algebraMap ℤ Λ (m : ℤ)) := IsLocalization.map_units Λ m
  rw [hm0, map_zero] at hu
  have h4 : (1 : K) = 0 := by
    rw [← map_one (algebraMap Λ K), ← (isUnit_zero_iff.1 hu), map_zero]
  exact one_ne_zero h4

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.eq_monomial_mul_unit_of_dvd (hB : _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms Λ) (R : Subalgebra Λ K) [IsRegularLocalRing R] {n : ℕ} (xs : Finset (Fin n))
    (x : Fin n → K) (h : ∀ l ∈ xs, x l ∈ R)
    (hm : ∀ l : xs, (⟨_, h l l.2⟩ : R) ∈ IsLocalRing.maximalIdeal R)
    (hli : LinearIndependent (IsLocalRing.ResidueField R)
      (fun l : xs => (IsLocalRing.maximalIdeal R).toCotangent ⟨_, hm l⟩))
    (α : Fin n → ℕ) (hα0 : ∀ l, l ∉ xs → α l = 0) (d : K) (hd : d ∈ R)
    (hdiv : ∃ r ∈ R, (∏ l, x l ^ α l) = r * d) :
    ∃ (a : Fin n → ℕ) (w : K), w ∈ R ∧ _root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsUnitIn R w ∧ (∀ l, l ∉ xs → a l = 0) ∧ d = (∏ l, x l ^ a l) * w := by
  classical
  set e := xs.orderEmbOfFin rfl with he
  have hmem : ∀ j, e j ∈ xs := fun j => Finset.orderEmbOfFin_mem xs rfl j
  let y : Fin xs.card → R := fun j => ⟨x (e j), h _ (hmem j)⟩
  have hy : _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.IsPartOfRegularSystemOfParameters y := ⟨fun j => hm ⟨e j, hmem j⟩,
    hli.comp (fun j => (⟨e j, hmem j⟩ : xs)) (fun j1 j2 hj => e.injective (congrArg Subtype.val hj))⟩
  obtain ⟨r, hr, hrd⟩ := hdiv
  have hdvd : (⟨d, hd⟩ : R) ∣ ∏ j, y j ^ α (e j) := by
    refine ⟨⟨r, hr⟩, Subtype.ext ?_⟩
    simp only [y, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow, MulMemClass.coe_mul]
    rw [← _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.prod_eq_prod_orderEmbOfFin xs (fun l => x l ^ α l) (fun l hl => by rw [hα0 l hl, pow_zero]), hrd, mul_comm]
  obtain ⟨μ, w, hw, hdw, -⟩ := _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.dvdMonomialIsUnitMulMonomial R xs.card y (fun j => α (e j)) ⟨d, hd⟩ hy hdvd
  let a : Fin n → ℕ := fun l => if hl : l ∈ xs then μ ((xs.orderIsoOfFin rfl).symm ⟨l, hl⟩) else 0
  have ha0 : ∀ l, l ∉ xs → a l = 0 := fun l hl => by simp [a, hl]
  have hae : ∀ j, a (e j) = μ j := fun j => by
    simp only [a, dif_pos (hmem j)]
    congr 1
    apply (xs.orderIsoOfFin rfl).injective
    simp only [OrderIso.apply_symm_apply]
    ext; rfl
  refine ⟨a, (w : K), w.2, (hB.isU_iff w).2 hw, ha0, ?_⟩
  have hc := congrArg (fun z : R => (z : K)) hdw
  simp only [y, MulMemClass.coe_mul, SubmonoidClass.coe_finsetProd, SubmonoidClass.coe_pow] at hc
  rw [hc, _root_.Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.prod_eq_prod_orderEmbOfFin xs (fun l => x l ^ a l) (fun l hl => by rw [ha0 l hl, pow_zero]), mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  show x (e j) ^ μ j = x (e j) ^ a (e j)
  rw [hae]

end

end
end

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsUntiltChartPresentation.MonomialFactorization
