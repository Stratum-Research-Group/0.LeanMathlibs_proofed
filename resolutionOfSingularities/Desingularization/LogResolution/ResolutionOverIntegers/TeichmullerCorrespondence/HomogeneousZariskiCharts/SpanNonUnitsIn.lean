import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.HomogeneousZariskiCharts.ComapBaseLocalization
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartPoints
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.ExistsTorsorWithMonomialBoundaryNoetherian Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.TorusTorsorIsAffine Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.JouanolouTrick MvPolynomial
universe u

section
variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Field K'] [Algebra Λ K] [Algebra K K'] [Algebra Λ K']
  [IsScalarTower Λ K K'] {r : ℕ}

theorem isSubmoduleCarrier_nonUnitsIn [FaithfulSMul Λ K] (hb : ChartAxioms Λ) {R : Subalgebra Λ K} (hR : IsLocalSubalgebra R) : IsSubmoduleCarrier R (nonUnitsIn R) := by
  have hsp := hb.nonU_add hR
  refine ⟨⟨R.zero_mem, fun h => h.2.1 rfl⟩, fun x hx y hy => ?_, fun a ha x hx => ?_⟩
  · rw [← hsp]
    exact Submodule.add_mem _ (Submodule.subset_span hx) (Submodule.subset_span hy)
  · rw [← hsp]
    have : a * x = (⟨a, ha⟩ : R) • x := rfl
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span hx)

theorem coe_mem_spanIn_of_mem_span {S : Subalgebra Λ K'} {T : Set S} {y : S} (hy : y ∈ Ideal.span T) :
    (y : K') ∈ spanIn S (Subtype.val '' T) := by
  unfold spanIn
  induction hy using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span ⟨x, hx, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Subalgebra.coe_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx =>
    rw [smul_eq_mul, Subalgebra.coe_mul]
    exact (Submodule.smul_mem _ a hx : a • (x : K') ∈ _)

theorem span_nonUnitsIn_ne_top [FaithfulSMul Λ K] (hb : ChartAxioms Λ) {R : Subalgebra Λ K} (hR : IsLocalSubalgebra R) (z : Fin r → K')
    (hz : AlgebraicIndependent K z) :
    Ideal.span {y : laurentChart R z | ∃ x ∈ nonUnitsIn R, (y : K') = algebraMap K K' x} ≠ ⊤ := by
  intro htop
  have h1 : (1 : laurentChart R z) ∈
      Ideal.span {y : laurentChart R z | ∃ x ∈ nonUnitsIn R, (y : K') = algebraMap K K' x} := by
    rw [htop]; exact Submodule.mem_top
  have h1' : (1 : K') ∈ spanIn (laurentChart R z) (algebraMap K K' '' nonUnitsIn R) := by
    have := coe_mem_spanIn_of_mem_span h1
    refine Submodule.span_mono ?_ this
    rintro _ ⟨y, ⟨x, hx, hxy⟩, rfl⟩
    exact ⟨x, hx, hxy.symm⟩
  obtain ⟨N, q, hq, he⟩ := exists_isPolynomialWithCoeffsIn_of_mem_spanIn R (isSubmoduleCarrier_nonUnitsIn hb hR) z hz h1'
  have hP : aeval z ((∏ i, X i : MvPolynomial (Fin r) K) ^ N) = 1 * coordProd z ^ N := by
    rw [one_mul, map_pow, map_prod]; simp only [aeval_X]; rfl
  have hqe : q = (∏ i, X i : MvPolynomial (Fin r) K) ^ N :=
    (algebraicIndependent_iff_injective_aeval.1 hz) (he.trans hP.symm)
  have hmem := aeval_mem_spanIn (K' := K) (S := R) (T := nonUnitsIn R) (fun _ => (1 : K)) (fun _ => R.one_mem) q
    (fun m => by rw [Algebra.algebraMap_self, RingHom.id_apply]; exact hq m)
  rw [hb.nonU_add hR, hqe, map_pow, map_prod] at hmem
  simp only [aeval_X, Finset.prod_const_one, one_pow] at hmem
  exact hmem.2 ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩

theorem exists_comapBase_eq [FaithfulSMul Λ K] [FaithfulSMul Λ K'] (hb : ChartAxioms Λ) (B : Subalgebra Λ K) (z : Fin r → K')
    (hz : AlgebraicIndependent K z) {R : Subalgebra Λ K} (hR : R ∈ spec B) :
    ∃ R' ∈ spec (laurentChart B z), comapBase R' = R := by
  obtain ⟨hRloc, hBR, hRfr⟩ := hb.spec_iff.1 hR
  obtain ⟨M, hMmax, hTM⟩ := Ideal.exists_le_maximal _ (span_nonUnitsIn_ne_top hb hRloc z hz)
  have hS : localizationAt (laurentChart R z) M ∈ spec (laurentChart R z) := ⟨M, hMmax.isPrime, rfl⟩
  have hSloc : IsLocalSubalgebra (localizationAt (laurentChart R z) M) := (hb.spec_iff.1 hS).1
  have hLRS : laurentChart R z ≤ localizationAt (laurentChart R z) M := le_of_mem_spec hS
  have hLS : laurentChart B z ≤ localizationAt (laurentChart R z) M := (laurentChart_mono hBR z).trans hLRS
  obtain ⟨R', ⟨hR', hdom⟩, -⟩ := hb.centre hSloc hLS
  refine ⟨R', hR', ?_⟩
  have hd := comapBase_mem_spec hb B z hz hR'
  have hLR' : laurentChart B z ≤ R' := le_of_mem_spec hR'
  have hRR' : R ≤ comapBase (K := K) R' := by
    intro y hy
    obtain ⟨a, ha, c, hc, hcu, rfl⟩ := hRfr y hy
    have hcin : algebraMap K K' c ∈ R' := hLR' (algebraMap_mem_laurentChart z hc)
    have hcR' : IsUnitIn R' (algebraMap K K' c) := by
      by_contra hn
      have hnS := hdom.2 ⟨hcin, hn⟩
      apply hnS.2
      refine ⟨hLRS (algebraMap_mem_laurentChart z (hBR hc)), fun h0 => hcu.2.1 ?_, hLRS ?_⟩
      · exact (map_eq_zero_iff _ (algebraMap K K').injective).1 h0
      · rw [← map_inv₀]; exact algebraMap_mem_laurentChart z hcu.2.2
    show algebraMap K K' (a / c) ∈ R'
    rw [map_div₀, div_eq_mul_inv]
    exact mul_mem (hLR' (algebraMap_mem_laurentChart z ha)) hcR'.2.2
  have hNon : nonUnitsIn R ⊆ nonUnitsIn (comapBase (K := K) R') := by
    intro y hy
    refine ⟨hRR' hy.1, fun hu => ?_⟩
    have hyM : (⟨algebraMap K K' y, algebraMap_mem_laurentChart z hy.1⟩ : laurentChart R z) ∈ M :=
      hTM (Ideal.subset_span ⟨y, hy, rfl⟩)
    apply not_isUnitIn_localizationAt hMmax.isPrime hyM
    refine ⟨hLRS (algebraMap_mem_laurentChart z hy.1), fun h0 => hu.2.1 ?_, hdom.1 ?_⟩
    · exact (map_eq_zero_iff _ (algebraMap K K').injective).1 h0
    · have : algebraMap K K' y⁻¹ ∈ R' := hu.2.2
      rwa [map_inv₀] at this
  have hdloc : IsLocalSubalgebra (comapBase (K := K) R') := isLocalSubalgebra_comapBase (hb.spec_iff.1 hR').1
  exact (hb.centre hdloc (hBR.trans hRR')).unique ⟨hd, dominates_refl _⟩ ⟨hR, hRR', hNon⟩
end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.LaurentChartPoints
