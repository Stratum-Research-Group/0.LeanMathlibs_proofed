import Desingularization.LogResolution.ResolutionOverIntegers.SncLocalRings.SncAtLocalRings.SncOfRadicalEq
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.RegularParametersComap
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

namespace SimpleNormalCrossingsPolynomialLocalization
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupLocal.SimpleNormalCrossingsLocalRing

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial IsLocalRing
open scoped BigOperators

theorem radical_span_prod_pow_eq_radical_span_prod {R : Type*} [CommRing R] {s : ℕ} (t : Fin s → R) (α : Fin s → ℕ) (hα : ∀ l, 1 ≤ α l) :
    (Ideal.span {∏ l, t l ^ α l}).radical = (Ideal.span {∏ l, t l}).radical := by
  classical
  apply le_antisymm
  · refine Ideal.radical_mono ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_span_singleton.2 ?_))
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun l _ => dvd_pow_self (t l) (by have := hα l; omega))
  · refine (Ideal.radical_le_radical_iff).2 ((Ideal.span_singleton_le_iff_mem _).2 ⟨∑ l, α l, ?_⟩)
    refine Ideal.mem_span_singleton.2 ?_
    rw [← Finset.prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun l _ =>
      pow_dvd_pow (t l) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)))

theorem range_append {α : Type*} {m n : ℕ} (a : Fin m → α) (b : Fin n → α) :
    Set.range (Fin.append a b) = Set.range a ∪ Set.range b := by
  ext t
  constructor
  · rintro ⟨i, rfl⟩
    induction i using Fin.addCases with
    | left i => exact Or.inl ⟨i, (Fin.append_left a b i).symm⟩
    | right j => exact Or.inr ⟨j, (Fin.append_right a b j).symm⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨Fin.castAdd n i, Fin.append_left a b i⟩
    · exact ⟨Fin.natAdd m j, Fin.append_right a b j⟩

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K]

theorem isSimpleNormalCrossingsAtLocalRing_of_isSncAt (π : IdealSheaf k K) (R : Subalgebra k K) [IsLocalRing R] [IsNoetherianRing R] (h : IsSncAt π R) :
    IsSimpleNormalCrossingsAtLocalRing π R := by
  classical
  obtain ⟨C, hC⟩ := h
  have hδ : ∀ i, (Pi.single i 1 : Fin C.r → ℤ) ∈ C.Q := fun i =>
    (hC _).2 (fun j => by by_cases h : j = i <;> simp [h])
  have hei : ∀ i, ((∏ j, C.e j ^ (Pi.single i 1 : Fin C.r → ℤ) j : Kˣ) : K) = C.e i := by
    intro i
    rw [coe_prod_zpow_eq_prod_pow_toNat _ _ ((hC _).1 (hδ i)),
      Fintype.prod_eq_single i (fun j hj => by simp [Pi.single_eq_of_ne hj])]
    simp
  let e' : Fin C.r → R := fun i => ⟨C.e i, by rw [← hei i]; exact C.mem _ (hδ i)⟩
  let y' : Fin C.c → R := fun j => ⟨C.y j, C.yR j⟩
  have hmon : ∀ a ∈ C.Q, ((∏ i, C.e i ^ a i : Kˣ) : K) = ((∏ i, e' i ^ (a i).toNat : R) : K) := by
    intro a ha
    rw [coe_prod_zpow_eq_prod_pow_toNat _ _ ((hC a).1 ha)]
    push_cast
    rfl
  let z : Fin (C.r + C.c) → R := Fin.append e' y'
  have hspan : Ideal.span (Set.range z) = maximalIdeal R := by
    ext t
    rw [range_append, mem_ideal_span_iff_mem_spanIn, Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupLocal.SimpleNormalCrossingsLocalRing.mem_maximalIdeal_iff_mem_nonUnitsIn, C.maxl]
    suffices hS : spanIn R (Subtype.val '' (Set.range e' ∪ Set.range y')) =
        spanIn R ({f | ∃ a ∈ C.Q, a ≠ 0 ∧ f = ((∏ i, C.e i ^ a i : Kˣ) : K)} ∪ Set.range C.y) by rw [hS]
    unfold spanIn
    congr 1
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨_, ⟨i, rfl⟩ | ⟨j, rfl⟩, rfl⟩
      · exact Submodule.subset_span (Or.inl ⟨Pi.single i 1, hδ i, by simp, (hei i).symm⟩)
      · exact Submodule.subset_span (Or.inr ⟨j, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ (⟨a, ha, ha0, rfl⟩ | ⟨j, rfl⟩)
      · obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
          by_contra hc; push Not at hc; exact ha0 (funext hc)
        have hti : (a i).toNat ≠ 0 := by have := (hC a).1 ha i; omega
        obtain ⟨t, ht⟩ : e' i ∣ ∏ j, e' j ^ (a j).toNat :=
          dvd_trans (dvd_pow_self _ hti) (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
        rw [hmon a ha, ht, Subalgebra.coe_mul, mul_comm]
        have hm := Submodule.smul_mem (Submodule.span R (Subtype.val '' (Set.range e' ∪ Set.range y'))) t
          (Submodule.subset_span ⟨e' i, Or.inl ⟨i, rfl⟩, rfl⟩)
        rwa [Subalgebra.smul_def] at hm
      · exact Submodule.subset_span ⟨y' j, Or.inr ⟨j, rfl⟩, rfl⟩
  have hnc : (Set.range z).ncard ≤ C.r + C.c := by
    rw [← Set.image_univ, ← Finset.coe_univ, ← Finset.coe_image, Set.ncard_coe_finset]
    exact (Finset.card_image_le).trans (by simp)
  have hreg : IsRegularLocalRing R := by
    apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
    rw [← hspan, C.dim]
    have h1 := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (Set.finite_range z)
    exact_mod_cast h1.trans hnc
  have hz : IsPartOfRegularSystemOfParameters z := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ProductChartBlowup.RegularParameterDescent.isPartOfRegularSystemOfParameters_of_span_eq_maximalIdeal z hspan C.dim
  have hx : IsPartOfRegularSystemOfParameters e' := by
    have := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.AscendingCharts.BlowupProjection.ProductChartBlowup.RegularParameterDescent.isPartOfRegularSystemOfParameters_comp_of_injective z hz (Fin.castAdd C.c) (Fin.castAdd_injective _ _)
    convert this using 2 with l
    exact (Fin.append_left e' y' l).symm
  refine ⟨hreg, C.r, e', hx, ?_⟩
  obtain ⟨a₀, ha₀, hn, hrad⟩ := C.bdry
  have hα : ∀ i, 1 ≤ (a₀ i).toNat := by
    intro i
    obtain ⟨n, hn⟩ := hn _ (hδ i)
    have h1 := (hC _).1 hn i
    have h0 := (hC _).1 ha₀ i
    simp only [Pi.sub_apply, Pi.single_eq_same, nsmul_eq_mul] at h1
    by_contra hlt
    have : a₀ i = 0 := by omega
    simp [Pi.mul_apply, this] at h1
  rw [hrad, hmon a₀ ha₀]
  ext g
  rw [mem_radicalIn_singleton_iff, mem_radicalIn_singleton_iff, radical_span_prod_pow_eq_radical_span_prod e' _ hα]

end SimpleNormalCrossingsPolynomialLocalization

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
