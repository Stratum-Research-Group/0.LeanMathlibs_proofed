import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SncOfRegularSystemOfParameters
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.RegularityOfSncCharts
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.LogCoordinates
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.NormalAffineCharts
import Desingularization.LogResolution.ResolutionOverIntegers.Complements.LogCoordinateCharts.DivisorData
open scoped BigOperators
open IsLocalRing

namespace Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {k K : Type u} [CommRing k] [IsNoetherianRing k] [Field K] [Algebra k K] [FaithfulSMul k K]

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus in
theorem isSncAt_of_span_eq_nonUnitsIn {π : IdealSheaf k K} {R : Subalgebra k K} [IsLocalRing R] [IsNoetherianRing R] {t c : ℕ}
    (x : Fin t → K) (y : Fin c → K)
    (hxR : ∀ i, x i ∈ R) (hyR : ∀ j, y j ∈ R) (hx0 : ∀ i, x i ≠ 0)
    (hmax : nonUnitsIn R = spanIn R (Set.range x ∪ Set.range y))
    (hdim : ringKrullDim R = ((t + c : ℕ) : WithBot ℕ∞))
    (hrad : radicalIn R (π R) = radicalIn R {∏ i, x i}) : IsSncAt π R := by
  have hspan := span_range_coordinateFamily_eq_maximalIdeal x y hxR hyR hmax
  have hf : ∀ i, coordinateFamily x y hxR hyR i ∈ maximalIdeal R := fun i => hspan ▸ Ideal.subset_span ⟨i, rfl⟩
  have hdim' : ringKrullDim R = ((Fintype.card (Fin t ⊕ Fin c) : ℕ) : WithBot ℕ∞) := by
    rw [hdim]; simp
  have hreg := MonomialDegreeIdeal.isRegularLocalRing_of_span_eq_maximalIdeal _ hspan hdim'
  have hli := MonomialDegreeIdeal.linearIndependent_toCotangent_of_span_eq_maximalIdeal _ hf hspan hdim'
  let xR : Fin t → R := fun i => ⟨x i, hxR i⟩
  have hxx : (fun i => ((xR i : R) : K)) = x := rfl
  have hprime : ∀ i, (Ideal.span {xR i}).IsPrime := by
    intro i
    have := MonomialDegreeIdeal.isPrime_span_image_of_isRegularLocalRing _ hf hli hreg {Sum.inl i}
    rwa [Set.image_singleton] at this
  have hxR0 : ∀ i, xR i ≠ 0 := fun i h => hx0 i (congrArg Subtype.val h)
  have hndvd : ∀ i j, i ≠ j → ¬ xR i ∣ xR j := by
    intro i j hij hd
    have := MonomialDegreeIdeal.notMem_span_image_of_notMem _ hf hli (S := {Sum.inl i}) (i := Sum.inl j) (by simp [Ne.symm hij])
    apply this
    rw [Set.image_singleton]
    exact Ideal.mem_span_singleton.2 hd
  have hxp : ∀ i, Prime (xR i) := fun i => (Ideal.span_singleton_prime (hxR0 i)).1 (hprime i)
  have hmemQ : ∀ a ∈ nonnegOrthant t, ((∏ i, unitsOfNeZero x hx0 i ^ a i : Kˣ) : K) ∈ R := fun a ha => by
    rw [coe_prod_unitsOfNeZero_zpow_of_mem_nonnegOrthant x hx0 a ha]; exact monomial_mem hxR _
  have hspanx : Ideal.span (Set.range (Sum.elim xR (fun j => (⟨y j, hyR j⟩ : R)))) =
      maximalIdeal R := hspan
  refine ⟨⟨t, c, unitsOfNeZero x hx0, nonnegOrthant t, y, nonnegOrthant_fg t, mem_nonnegOrthant_of_nsmul_mem t, closure_nonnegOrthant_eq_top t, hmemQ, hyR, ?_, ?_, hdim,
    ?_, ?_, ?_⟩, fun a => Iff.rfl⟩
  · rw [spanIn_nonzero_monomials_union_eq x y hxR hx0]; exact hmax
  · rw [nonUnitMonomialIdeal_nonnegOrthant_eq_span x hxR hx0]; exact ringKrullDim_quotient_span_eq xR _ hspanx hdim
  · intro m hm hm0 hπ
    let mR : R := ⟨m, hm⟩
    have hmR0 : mR ≠ 0 := fun h => hm0 (congrArg Subtype.val h)
    have hprod : (∏ i, x i) ∈ radicalIn R (π R) := by
      rw [hrad]
      exact ⟨Subalgebra.prod_mem _ fun i _ => hxR i, 1, by
        rw [pow_one]; exact Submodule.subset_span rfl⟩
    obtain ⟨-, n, hn⟩ := hprod
    have h2 : (∏ i, x i) ^ n ∈ radicalIn R {(mR : K)} := spanIn_subset_radicalIn_singleton mR hπ hn
    have e3 : (∏ i, x i) ^ n = (((∏ i, xR i) ^ n : R) : K) := by simp [xR]
    rw [e3] at h2
    have h4 : (∏ i, xR i) ∈ (Ideal.span {mR}).radical :=
      Ideal.mem_radical_of_pow_mem ((mem_radicalIn_singleton_iff mR _).1 h2)
    obtain ⟨b, u, hu, hmb⟩ := exists_isUnit_mul_monomial_of_prod_mem_radical xR hprime hxR0 mR hmR0 h4
    refine ⟨fun i => (b i : ℤ), fun i => by positivity, (u : K), (NormalAffineChart.isUnitIn_iff_isUnit u).2 hu, ?_⟩
    rw [coe_prod_unitsOfNeZero_natCast_zpow x hx0 b, ← hxx, ← coe_monomial]
    have := congrArg Subtype.val hmb
    simpa using this
  · intro a ha b hb u hu hab
    rw [coe_prod_unitsOfNeZero_zpow_of_mem_nonnegOrthant x hx0 a ha, coe_prod_unitsOfNeZero_zpow_of_mem_nonnegOrthant x hx0 b hb] at hab
    let uR : R := ⟨u, hu.1⟩
    have hab' : Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus.monomial xR (fun i => (a i).toNat) = uR * Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus.monomial xR (fun i => (b i).toNat) := by
      apply Subtype.ext
      rw [Subalgebra.coe_mul, coe_monomial, coe_monomial, hxx]; exact hab
    have h := eq_of_monomial_eq_unit_mul xR hxp hndvd _ _ uR ((NormalAffineChart.isUnitIn_iff_isUnit uR).1 hu) hab'
    funext i
    have h1 : (a i).toNat = (b i).toNat := congr_fun h i
    have h2 := ha i
    have h3 := hb i
    omega
  · refine ⟨fun _ => 1, fun i => zero_le_one, fun a ha => ⟨∑ i, (a i).toNat, fun i => ?_⟩, ?_⟩
    · rw [Pi.sub_apply, Pi.smul_apply, nsmul_eq_mul, mul_one]
      have h1 : (a i).toNat ≤ ∑ j, (a j).toNat :=
        Finset.single_le_sum (f := fun j => (a j).toNat) (fun j _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have h2 := Int.toNat_of_nonneg (ha i)
      omega
    · rw [hrad, coe_prod_unitsOfNeZero_zpow_of_mem_nonnegOrthant x hx0 _ (fun i => zero_le_one)]
      simp [Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.LogRegularLocus.monomial]

theorem exists_isNormalAffineChart_mem_spec {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    ∃ A : Subalgebra k K, Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.IsNormalAffineChart A ∧ R ∈ spec A ∧ spec A ⊆ W := by
  obtain ⟨⟨s, -, -, hch, hWeq⟩, -⟩ := hW
  rw [hWeq] at hR
  simp only [Set.mem_iUnion] at hR
  obtain ⟨A, hA, hRA⟩ := hR
  refine ⟨A, hch A hA, hRA, fun R' hR' => ?_⟩
  rw [hWeq]
  simp only [Set.mem_iUnion]
  exact ⟨A, hA, hR'⟩

theorem isChartPoint_of_mem {W : PointSpace k K} (hW : IsNormalVariety W) {R : Subalgebra k K} (hR : R ∈ W) :
    IsChartPoint R := by
  obtain ⟨A, hA, hRA, -⟩ := exists_isNormalAffineChart_mem_spec hW hR
  exact ⟨A, hA, hRA⟩

theorem mem_spec_of_le {W : PointSpace k K} (hW : IsNormalVariety W) {R₁ R₂ : Subalgebra k K} (h1 : R₁ ∈ W)
    (h2 : R₂ ∈ W) (hle : R₁ ≤ R₂) : R₂ ∈ spec R₁ := by
  have hloc2 : IsLocalSubalgebra R₂ := (NormalAffineChart.isLocalSubalgebra_and_isNormal_of_isChartPoint (isChartPoint_of_mem hW h2)).1
  obtain ⟨R, ⟨hRs, hdom⟩, -⟩ := NormalAffineChart.existsUnique_mem_spec_dominates hloc2 hle
  obtain ⟨A, -, hR1A, hAW⟩ := exists_isNormalAffineChart_mem_spec hW h1
  have hRW : R ∈ W := hAW (NormalAffineChart.mem_spec_trans hR1A hRs)
  obtain ⟨O, hO, hOd⟩ := NormalAffineChart.exists_isValuationSubalgebra_dominates k hloc2
  have := hW.2 R hRW R₂ h2 O hO (NormalAffineChart.dominates_trans hOd hdom) hOd
  rw [← this]
  exact hRs

end

end Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupCharts.DivisorConstruction.ImagePointLocalRing
