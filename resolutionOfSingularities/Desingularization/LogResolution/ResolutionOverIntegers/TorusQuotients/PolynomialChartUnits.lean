import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.FrameOverSncBase
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ChartAxioms
import Desingularization.LogResolution.ResolutionOverIntegers.TorusQuotients.ProductAffineSpaceNormality
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRegularity
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryUnitLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent MvPolynomial
universe u

section
variable {k L : Type u} [CommRing k] [Field L] [Algebra k L]

theorem spanIn_subset {R : Subalgebra k L} {S : Set L} (h : S ⊆ R) : spanIn R S ⊆ R := by
  intro x hx
  unfold spanIn at hx
  induction hx using Submodule.span_induction with
  | mem y hy => exact h hy
  | zero => exact R.zero_mem
  | add a b _ _ ha hb => exact R.add_mem ha hb
  | smul r a _ ha => rw [Subalgebra.smul_def, smul_eq_mul]; exact R.mul_mem r.2 ha

theorem mem_spanIn_of_mem {R : Subalgebra k L} {S : Set L} {x : L} (h : x ∈ S) : x ∈ spanIn R S :=
  Submodule.subset_span h

theorem mul_mem_spanIn {R : Subalgebra k L} {S : Set L} {r x : L} (hr : r ∈ R) (hx : x ∈ spanIn R S) :
    r * x ∈ spanIn R S := by
  have := Submodule.smul_mem (Submodule.span R S) (⟨r, hr⟩ : R) hx
  rwa [Subalgebra.smul_def, smul_eq_mul] at this

theorem isUnitIn_of_dominates {R S : Subalgebra k L} (hd : Dominates S R) {x : L} (hx : x ∈ R) (hU : IsUnitIn S x) : IsUnitIn R x := by
  by_contra hn
  exact (hd.2 ⟨hx, hn⟩).2 hU

theorem isUnitIn_mul {R : Subalgebra k L} {a b : L} (ha : IsUnitIn R a) (hb : IsUnitIn R b) : IsUnitIn R (a * b) :=
  ⟨R.mul_mem ha.1 hb.1, mul_ne_zero ha.2.1 hb.2.1, by rw [mul_inv]; exact R.mul_mem ha.2.2 hb.2.2⟩

theorem isUnitIn_prod {R : Subalgebra k L} {n : ℕ} {f : Fin n → L} (h : ∀ i, IsUnitIn R (f i)) : IsUnitIn R (∏ i, f i) := by
  classical
  have : ∀ s : Finset (Fin n), IsUnitIn R (∏ i ∈ s, f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp only [Finset.prod_empty]; exact ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩
    | insert a s ha ih => rw [Finset.prod_insert ha]; exact isUnitIn_mul (h a) ih
  exact this Finset.univ

theorem one_mem_spanIn_of_isUnitIn_of_mem {R : Subalgebra k L} {S : Set L} {u : L} (hu : IsUnitIn R u) (h : u ∈ spanIn R S) :
    (1 : L) ∈ spanIn R S := by
  have := mul_mem_spanIn hu.2.2 h
  rwa [inv_mul_cancel₀ hu.2.1] at this
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K]

theorem mul_coeff_eq_of_algebraicIndependent {A : Subalgebra k K} {l : ℕ} {v : Fin l → K'} (hind : AlgebraicIndependent K v)
    (P Q : MvPolynomial (Fin l) A) (x : K)
    (h : algebraMap K K' x * Q.eval₂ (CubeVariety.inclusionToExtension (K' := K') A) v = P.eval₂ (CubeVariety.inclusionToExtension (K' := K') A) v)
    (α : Fin l →₀ ℕ) : x * ((Q.coeff α : A) : K) = ((P.coeff α : A) : K) := by
  set φ : A →+* K := A.val.toRingHom
  have hP : P.eval₂ (CubeVariety.inclusionToExtension (K' := K') A) v = aeval v (P.map φ) := by rw [aeval_def, eval₂_map]; rfl
  have hQ : Q.eval₂ (CubeVariety.inclusionToExtension (K' := K') A) v = aeval v (Q.map φ) := by rw [aeval_def, eval₂_map]; rfl
  have h0 : aeval v (C x * Q.map φ) = aeval v (P.map φ) := by
    rw [map_mul, aeval_C, ← hP, ← hQ, h]
  have h1 := algebraicIndependent_iff_injective_aeval.1 hind h0
  have h2 := congrArg (fun p => MvPolynomial.coeff α p) h1
  simp only [coeff_C_mul, coeff_map] at h2
  exact h2

theorem comapBase_mem_spec_of_mem_spec_polynomialChart (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) {A : Subalgebra k K} {l : ℕ} {v : Fin l → K'}
    (hind : AlgebraicIndependent K v) {R : Subalgebra k K'} (hR : R ∈ spec (CubeBlowupPolynomialChart.polynomialChart A v)) :
    comapBase (K := K) R ∈ spec A := by
  have : FaithfulSMul k K' := CubeExtension.faithfulSMul_extensionField (K := K)
  obtain ⟨hloc, hle, hfrac⟩ := hB.spec_iff.1 hR
  have hA : A ≤ comapBase (K := K) R := fun a ha => hle (Algebra.subset_adjoin (Or.inl ⟨a, ha, rfl⟩))
  refine hB.spec_iff.2 ⟨CubeExtension.isLocalSubalgebra_comapBase hloc, hA, fun x hx => ?_⟩
  obtain ⟨c, hc, d, hd, hdu, hcd⟩ := hfrac (algebraMap K K' x) hx
  obtain ⟨P, rfl⟩ := CubeBlowupPolynomialChart.exists_eval₂_eq_of_mem_polynomialChart A v hc
  obtain ⟨Q, rfl⟩ := CubeBlowupPolynomialChart.exists_eval₂_eq_of_mem_polynomialChart A v hd
  have hxe : algebraMap K K' x * Q.eval₂ (CubeVariety.inclusionToExtension (K' := K') A) v = P.eval₂ (CubeVariety.inclusionToExtension (K' := K') A) v := by
    rw [hcd]; exact div_mul_cancel₀ _ hdu.2.1
  have hco := mul_coeff_eq_of_algebraicIndependent hind P Q x hxe
  by_cases hex : ∃ α, IsUnitIn R (algebraMap K K' ((Q.coeff α : A) : K))
  · obtain ⟨α, hu⟩ := hex
    refine ⟨((P.coeff α : A) : K), (P.coeff α).2, ((Q.coeff α : A) : K), (Q.coeff α).2, CubeExtension.isUnitIn_comapBase hu, ?_⟩
    have hne : ((Q.coeff α : A) : K) ≠ 0 := by
      intro h0; apply hu.2.1; rw [h0, map_zero]
    rw [← hco α]; field_simp
  · exfalso
    simp only [not_exists] at hex
    have hvR : ∀ i, v i ∈ R := fun i => hle (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))
    have hmem : Q.eval₂ (CubeVariety.inclusionToExtension (K' := K') A) v ∈ spanIn R (nonUnitsIn R) := by
      rw [eval₂_eq']
      refine Submodule.sum_mem _ fun α _ => ?_
      have hcR : CubeVariety.inclusionToExtension (K' := K') A (Q.coeff α) ∈ R := hA (Q.coeff α).2
      have hm : (∏ i, v i ^ α i) ∈ R := prod_mem fun i _ => pow_mem (hvR i) _
      rw [mul_comm]
      exact mul_mem_spanIn hm (mem_spanIn_of_mem ⟨hcR, hex α⟩)
    rw [hB.nonU_add hloc] at hmem
    exact hmem.2 hdu
end

section
variable {k K K' : Type u} [CommRing k] [Field K] [Algebra k K] [Field K'] [Algebra k K'] [Algebra K K']
  [IsScalarTower k K K'] [FaithfulSMul k K]

theorem isUnitIn_of_one_mem_of_mem_boundaryMonoid {π : IdealSheaf k K'} {R : Subalgebra k K'} {m : K'} (h1 : (1 : K') ∈ π R)
    (hm : m ∈ boundaryMonoid π R) : IsUnitIn R m := by
  obtain ⟨-, n, hn⟩ := hm.2.2 h1
  rw [one_pow] at hn
  obtain ⟨g, hg⟩ := Submodule.mem_span_singleton.mp hn
  have hg' : (g : K') * m = 1 := hg
  refine ⟨hm.1, hm.2.1, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left hg']; exact g.2

theorem boundaryIdeal_subset_of_mem_space (hB : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ChartAxioms k) (hV : VarietyProperties k) {j : ℕ} (F : EquivariantBoundaryVariety k K j) {y : Subalgebra k K} (hy : y ∈ F.X) :
    F.π y ⊆ y := by
  obtain ⟨A₁, hA₁, hyA, hsub⟩ := hV.pt F.var hy
  obtain ⟨S, -, hSA, -, hS⟩ := F.idl A₁ hA₁ hsub
  rw [hS y hyA]; exact spanIn_subset (hSA.trans (hB.spec_iff.1 hyA).2.1)

theorem le_normalization {C : Subalgebra k K'} : C ≤ normalization C := fun x hx =>
  Algebra.subset_adjoin (isIntegral_algebraMap (R := C) (A := K') (x := (⟨x, hx⟩ : C)))
end
end Desingularization.LogResolution.ExistenceOfResolution.TorsorDescent.BoundaryUnitLocalization
