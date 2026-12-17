import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricExtensionRestriction
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.AdjoinElement
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeExtension Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.CubeVariety Polynomial
universe u

variable {k K K' : Type u} [CommRing k] [Field K] [Field K'] [Algebra k K] [Algebra K K'] [Algebra k K']
  [IsScalarTower k K K']

theorem exists_dominates_of_one_mem_pullToExtension [FaithfulSMul k K] (hB : ChartAxioms k) (hV : VarietyProperties k) {X : PointSpace k K} (hX : IsNormalVariety X) {π : IdealSheaf k K}
    (hπ : IsCoherentIdeal X π) {R' : Subalgebra k K'} (hl : IsLocalSubalgebra R') (h1 : (1 : K') ∈ pullToExtension X π R') :
    ∃ R ∈ X, Dominates (comapBase R') R ∧ (1 : K) ∈ π R := by
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  have hT : algebraMap K K' '' {f | ∃ R ∈ X, Dominates (comapBase R') R ∧ f ∈ π R} ⊆ R' := by
    rintro _ ⟨f, ⟨R, hR, hd, hf⟩, rfl⟩
    exact hd.1 (idealSheaf_subset hV hX hπ hR hf)
  obtain ⟨_, ⟨f, ⟨R, hR, hd, hf⟩, rfl⟩, hu⟩ := exists_isUnitIn_of_one_mem_spanIn hB hl hT h1
  have hfR : f ∈ R := idealSheaf_subset hV hX hπ hR hf
  have hu' : IsUnitIn R f := by
    by_contra hn
    exact (hd.2 ⟨hfR, hn⟩).2 (isUnitIn_comapBase hu)
  exact ⟨R, hR, hd, one_mem_of_isUnitIn hV hX hπ hR hf hu'⟩

theorem isUnitIn_of_one_mem {X : PointSpace k K} {π : IdealSheaf k K} {c₀ : ℕ} {μ : K'} {R' : Subalgebra k K'} (h : R' ∈ cube X π c₀ μ)
    {R : Subalgebra k K} (hR : R ∈ X) (hd : Dominates (comapBase R') R) (h1 : (1 : K) ∈ π R) : IsUnitIn R' μ := by
  have h2 : (1 : K) ∈ Submodule.span R (π R) := Submodule.subset_span h1
  have h3 : (1 : K) ∈ idealPow π c₀ R := by
    have := Submodule.pow_mem_pow _ h2 c₀
    rw [one_pow] at this
    exact this
  have h4 : (1 : K') ∈ pullToExtension X (idealPow π c₀) R' :=
    Submodule.subset_span ⟨1, ⟨R, hR, hd, h3⟩, map_one _⟩
  have h5 := h.2 h4
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (show (1 : K') ∈ Submodule.span R' {μ} from h5)
  rw [Subalgebra.smul_def, smul_eq_mul] at ha
  have hμ : μ ≠ 0 := by rintro rfl; simp at ha
  refine ⟨generator_mem_of_mem_cube h, hμ, ?_⟩
  rw [← eq_inv_of_mul_eq_one_left ha]; exact a.2

theorem comapBase_mem_spec [FaithfulSMul k K] (hB : ChartAxioms k) {A : Subalgebra k K} {μ : K'} (htr : Transcendental K μ)
    (hch : IsNormalAffineChart (adjoinElement A μ)) {R' D : Subalgebra k K'} (hl : IsLocalSubalgebra R') (hu : IsUnitIn R' μ) (hAR : mapToExtensionField A ≤ R')
    (hD : D ≤ away (adjoinElement A μ) μ) (hloc : IsLocalizationOf D R') : comapBase R' ∈ spec A := by
  have : FaithfulSMul k K' := faithfulSMul_extensionField (K := K)
  have hμ0 : μ ≠ 0 := hu.2.1
  have hAd : A ≤ comapBase R' := fun a ha => hAR ⟨a, ha, rfl⟩
  refine hB.spec_iff.2 ⟨isLocalSubalgebra_comapBase hl, hAd, fun f hf => ?_⟩
  obtain ⟨c, hc, d, hd, hdu, hcd⟩ := hloc.2 (algebraMap K K' f) hf
  obtain ⟨n, hn⟩ := (hB.mem_away (mem_adjoinElement_self A μ) hμ0).1 (hD hc)
  obtain ⟨m, hm⟩ := (hB.mem_away (mem_adjoinElement_self A μ) hμ0).1 (hD hd)
  have hc' : μ ^ (n + m) * c ∈ adjoinElement A μ := by
    rw [pow_add, mul_comm (μ ^ n), mul_assoc]; exact (adjoinElement A μ).mul_mem ((adjoinElement A μ).pow_mem (mem_adjoinElement_self A μ) m) hn
  have hd' : μ ^ (n + m) * d ∈ adjoinElement A μ := by
    rw [pow_add, mul_assoc]; exact (adjoinElement A μ).mul_mem ((adjoinElement A μ).pow_mem (mem_adjoinElement_self A μ) n) hm
  obtain ⟨P, hP⟩ := exists_eval₂_eq_of_mem_adjoinElement A μ hc'
  obtain ⟨Q, hQ⟩ := exists_eval₂_eq_of_mem_adjoinElement A μ hd'
  have hd0 : d ≠ 0 := hdu.2.1
  have hfd : algebraMap K K' f * (μ ^ (n + m) * d) = μ ^ (n + m) * c := by
    rw [hcd]; field_simp
  have hG : C f * Q.map A.val.toRingHom - P.map A.val.toRingHom = 0 := by
    by_contra hne
    apply htr
    refine ⟨_, hne, ?_⟩
    rw [aeval_def, eval₂_sub, eval₂_mul, eval₂_C, eval₂_map, eval₂_map]
    change algebraMap K K' f * Q.eval₂ (inclusionToExtension (K' := K') A) μ - P.eval₂ (inclusionToExtension (K' := K') A) μ = 0
    rw [hP, hQ, hfd, sub_self]
  have hco : ∀ i, f * (Q.coeff i : K) = (P.coeff i : K) := by
    intro i
    have := congrArg (fun G => G.coeff i) hG
    simp only [coeff_sub, coeff_C_mul, coeff_map, coeff_zero] at this
    exact sub_eq_zero.1 this
  have hdu' : IsUnitIn R' (μ ^ (n + m) * d) := by
    refine ⟨R'.mul_mem (R'.pow_mem hu.1 _) hdu.1, mul_ne_zero (pow_ne_zero _ hμ0) hd0, ?_⟩
    rw [mul_inv, ← inv_pow]; exact R'.mul_mem (R'.pow_mem hu.2.2 _) hdu.2.2
  obtain ⟨i, hi⟩ : ∃ i, IsUnitIn R' (algebraMap K K' (Q.coeff i : K)) := by
    by_contra hn
    push Not at hn
    have hsub : ∀ i, inclusionToExtension (K' := K') A (Q.coeff i) * μ ^ i ∈ spanIn R' (nonUnitsIn R') := by
      intro i
      have hq : inclusionToExtension (K' := K') A (Q.coeff i) ∈ R' := hAR ⟨_, (Q.coeff i).2, rfl⟩
      have h1 : inclusionToExtension (K' := K') A (Q.coeff i) ∈ nonUnitsIn R' := ⟨hq, hn i⟩
      have h2 : (⟨μ ^ i, R'.pow_mem hu.1 i⟩ : R') • inclusionToExtension (K' := K') A (Q.coeff i) ∈ Submodule.span R' (nonUnitsIn R') :=
        Submodule.smul_mem _ _ (Submodule.subset_span h1)
      rw [Subalgebra.smul_def, smul_eq_mul, mul_comm] at h2
      exact h2
    have hs : Q.eval₂ (inclusionToExtension (K' := K') A) μ ∈ spanIn R' (nonUnitsIn R') := by
      rw [eval₂_eq_sum_range]
      exact Submodule.sum_mem _ fun i _ => hsub i
    rw [hB.nonU_add hl, hQ] at hs
    exact hs.2 hdu'
  have hq0 : (Q.coeff i : K) ≠ 0 := fun h0 => hi.2.1 (by rw [h0, map_zero])
  refine ⟨P.coeff i, (P.coeff i).2, Q.coeff i, (Q.coeff i).2, isUnitIn_comapBase hi, ?_⟩
  rw [eq_div_iff hq0, hco i]

end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricExtensionTube
