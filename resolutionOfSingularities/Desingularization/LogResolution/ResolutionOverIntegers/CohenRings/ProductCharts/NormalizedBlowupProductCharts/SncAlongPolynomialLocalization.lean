import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.RadicalIn
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.MonomialDivisibility
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization

namespace SimpleNormalCrossingsPolynomialLocalization
open Desingularization.LogResolution.ExistenceOfResolution.NormalizedBlowupLocal.SimpleNormalCrossingsLocalRing

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.SncPrincipalIffRegularMonomial Desingularization.LogResolution.ExistenceOfResolution.MixedChartAtlas IsLocalRing

variable {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K']

theorem exists_isPartOfRegularSystemOfParameters_map_of_isSncAt (ι : K →ₐ[Λ] K') (R : Subalgebra Λ K) (R' : Subalgebra Λ K') {N : ℕ} (z : Fin N → K')
    (Q : Ideal (Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z))) (π : IdealSheaf Λ K) (π' : IdealSheaf Λ K')
    [IsNoetherianRing R] [IsLocalRing R]
    (hz : AlgebraicIndependent ι.toRingHom.fieldRange z) (hQ : Q.IsPrime)
    (hR' : R' = localizationAt (Algebra.adjoin Λ (ι '' (R : Set K) ∪ Set.range z)) Q) (hcom : R'.comap ι = R)
    (hπR : π R ⊆ R) (hπ' : π' R' = spanIn R' (ι '' π R)) (h : IsSncAt π R) :
    ∃ (_ : IsLocalRing R') (_ : IsRegularLocalRing R) (_ : IsRegularLocalRing R') (s : ℕ) (x : Fin s → R)
      (x' : Fin s → R'), IsPartOfRegularSystemOfParameters x ∧ IsPartOfRegularSystemOfParameters x' ∧ (∀ l, ((x' l : R') : K') = ι (x l)) ∧
      radicalIn R (π R) = radicalIn R {((∏ l, x l : R) : K)} ∧ radicalIn R' (π' R') = radicalIn R' {((∏ l, x' l : R') : K')} := by
  obtain ⟨hL', -, f, hf, hreg, -, -, -, -, hasc⟩ := exists_ringHom_properties_of_polynomialLocalization ι R R' z Q hz hQ hR' hcom
  obtain ⟨hregR, s, x, hx, hrad⟩ := isSimpleNormalCrossingsAtLocalRing_of_isSncAt π R h
  have hregR' := hreg.1 hregR
  obtain ⟨hsub, hmap⟩ := span_preimage_eq_map_of_eq_spanIn_image ι R R' f hf (π R) hπR (π' R') hπ'
  refine ⟨hL', hregR, hregR', s, x, fun l => f (x l), hx, hasc hregR x hx, fun l => hf _, hrad, ?_⟩
  rw [radicalIn_eq_iff hsub (singleton_subset _), preimage_val_singleton, hmap]
  have h1 := (radicalIn_eq_iff hπR (singleton_subset _)).1 hrad
  rw [preimage_val_singleton] at h1
  have h2 := radical_map_eq_of_radical_eq f h1
  have hm2 : (Ideal.span {∏ l, x l}).map f = Ideal.span {∏ l, f (x l)} := by
    rw [Ideal.map_span, Set.image_singleton, map_prod]
  rw [hm2] at h2
  exact h2

theorem isSncAtIffAlongPolynomialLocalization : IsSncAtIffAlongPolynomialLocalization.{u} := by
  intro Λ K K' _ _ _ _ _ ι R R' N z Q π π' hN hL hz hQ hR' hcom hπR hπs hπ'
  constructor
  · intro h
    obtain ⟨hL', -, hreg', s, -, x', -, hx', -, -, hrad'⟩ := exists_isPartOfRegularSystemOfParameters_map_of_isSncAt ι R R' z Q π π' hz hQ hR' hcom hπR hπ' h
    exact isSncAt_of_radicalIn_eq_radicalIn_prod π' R' s x' hx' hrad'
  · intro h
    obtain ⟨hL', hN', f, hf, hreg, hloc, hprime, hcm, hprinc, -⟩ := exists_ringHom_properties_of_polynomialLocalization ι R R' z Q hz hQ hR' hcom
    obtain ⟨hreg', s, x', hx', hrad'⟩ := isSimpleNormalCrossingsAtLocalRing_of_isSncAt π' R' h
    have hregR := hreg.2 hreg'
    obtain ⟨hsub, hmap⟩ := span_preimage_eq_map_of_eq_spanIn_image ι R R' f hf (π R) hπR (π' R') hπ'
    have h1 := (radicalIn_eq_iff hsub (singleton_subset _)).1 hrad'
    rw [preimage_val_singleton, hmap] at h1
    obtain ⟨t, ht, htrad⟩ := exists_isPartOfRegularSystemOfParameters_of_radical_map f hloc hprime hcm hprinc _ x' hx' h1
    refine isSncAt_of_radicalIn_eq_radicalIn_prod π R s t ht ((radicalIn_eq_iff hπR (singleton_subset _)).2 ?_)
    rw [preimage_val_singleton]; exact htrad

theorem boundaryMonomialDescendsAlongPolynomialLocalization : BoundaryMonomialDescendsAlongPolynomialLocalization.{u} := by
  intro Λ K K' _ _ _ _ _ ι R R' N z Q π π' hN hL hz hQ hR' hcom hπR hπs hπ' hsncP m hm
  obtain ⟨hL', hregR, hreg', s, x, x', hx, hx', hxx, hrad, hrad'⟩ :=
    exists_isPartOfRegularSystemOfParameters_map_of_isSncAt ι R R' z Q π π' hz hQ hR' hcom hπR hπ' hsncP.1
  obtain ⟨hmR, hm0, hmrad⟩ := hm
  let mR : R' := ⟨m, hmR⟩
  have hsp : spanIn R' (π' R') ⊆ radicalIn R' {(mR : K')} := spanIn_subset_radicalIn_singleton mR hmrad
  have hx1 : ((∏ l, x' l : R') : K') ∈ radicalIn R' (π' R') := by
    rw [hrad']; exact ⟨(∏ l, x' l).2, 1, by rw [pow_one]; exact Submodule.subset_span rfl⟩
  obtain ⟨-, n, hn⟩ := hx1
  obtain ⟨-, k, hk⟩ := hsp hn
  obtain ⟨t, ht⟩ := mem_spanIn_singleton.1 hk
  have hdiv : mR ∣ ∏ l, x' l ^ (n * k) := ⟨t, Subtype.ext (by
      have h1 : ((∏ l, x' l ^ (n * k) : R') : K') = (((∏ l, x' l : R') : K') ^ n) ^ k := by
        rw [← pow_mul, Finset.prod_pow]; push_cast; rfl
      rw [h1, ht, Subalgebra.coe_mul, mul_comm])⟩
  obtain ⟨μ, w, hw, hmw, -⟩ := Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.dvdMonomialIsUnitMulMonomial R' s x' (fun _ => n * k) mR hx' hdiv
  have hι : ι ((∏ l, x l ^ μ l : R) : K) = ((∏ l, x' l ^ μ l : R') : K') := by
    push_cast; rw [map_prod]; simp only [map_pow, ← hxx]
  have hmw' := congrArg Subtype.val hmw
  rw [Subalgebra.coe_mul] at hmw'
  refine ⟨(w : K'), (isUnitIn_coe_iff w).2 hw, ((∏ l, x l ^ μ l : R) : K), ⟨(∏ l, x l ^ μ l).2, ?_, ?_⟩, ?_⟩
  · intro h0
    apply hm0
    rw [← hι, h0, map_zero, mul_zero] at hmw'
    exact hmw'
  · intro g hg
    have hg1 : g ∈ radicalIn R (π R) := ⟨hπR hg, 1, by rw [pow_one]; exact Submodule.subset_span hg⟩
    rw [hrad] at hg1
    obtain ⟨hgR, hgr⟩ := (mem_radicalIn_singleton_iff _ g).1 hg1
    refine (mem_radicalIn_singleton_iff _ g).2 ⟨hgR, ?_⟩
    refine (Ideal.radical_le_radical_iff.2 ?_) hgr
    rw [Ideal.span_singleton_le_iff_mem]
    refine ⟨∑ l, μ l, Ideal.mem_span_singleton.2 ?_⟩
    rw [← Finset.prod_pow]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun l _ =>
      pow_dvd_pow _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)))
  · rw [hι]; exact hmw'

end SimpleNormalCrossingsPolynomialLocalization

theorem isSncAtIffAlongPolynomialLocalization : IsSncAtIffAlongPolynomialLocalization.{u} := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.SimpleNormalCrossingsPolynomialLocalization.isSncAtIffAlongPolynomialLocalization

theorem boundaryMonomialDescendsAlongPolynomialLocalization : BoundaryMonomialDescendsAlongPolynomialLocalization.{u} := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.SimpleNormalCrossingsPolynomialLocalization.boundaryMonomialDescendsAlongPolynomialLocalization

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization
