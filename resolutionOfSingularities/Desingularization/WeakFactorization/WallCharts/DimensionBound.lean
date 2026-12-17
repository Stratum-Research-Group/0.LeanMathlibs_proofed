import Desingularization.WeakFactorization.WallCharts.DominatingRings.ResidueBases
import Desingularization.WeakFactorization.WallCharts.BaseFieldCase
import Desingularization.SemistableReduction.SeriesFamilies.NonUnitsApproximation
import Desingularization.Statements
import Desingularization.SemistableReduction.FunctionFieldModels.BirationalModelPropertiesSupplement
import Desingularization.SemistableReduction.FunctionFieldModels.FunctionFieldModelSupplement
import Desingularization.SemistableReduction.LocalMonomialization.MonomializationReductionsSupplement
import Desingularization.SemistableReduction.LogChartAlgebra.LocallyGeneratedIdealsSupplement
import Desingularization.StatementDefinitionsSupplement
namespace Desingularization.WeakFactorization.WallCharts
open Desingularization.SemistableReduction.BallPresentations Desingularization.SemistableReduction.BirationalAlgebra Desingularization.SemistableReduction.BallFamilies Desingularization.SemistableReduction.BallFamilies.HomogeneousLogCoordinates Desingularization.WeakFactorization
universe u

private theorem card_eq_of_residueBases {k L : Type u} [Field k] [Field L] [Algebra k L]
    (S : Subalgebra k L) [IsLocalRing S]
    (hU : ∀ x : S, _root_.Desingularization.LogRegularModels.IsUnitIn S (x : L) ↔ IsUnit x)
    {n : ℕ} (hL : Algebra.trdeg k L = n)
    {d₁ d₂ : ℕ} {W₁ : Fin d₁ → L} {W₂ : Fin d₂ → L}
    (h₁ : _root_.Desingularization.LogRegularModels.IsResidueTranscendenceBasis S W₁)
    (h₂ : _root_.Desingularization.LogRegularModels.IsResidueTranscendenceBasis S W₂) : d₁ = d₂ := by
  have mem : ∀ {d : ℕ} {W : Fin d → L},
      _root_.Desingularization.LogRegularModels.IsResidueTranscendenceBasis S W → ∀ j, W j ∈ S := by
    intro d W h j
    have := (h.1 (MvPolynomial.X j) (MvPolynomial.X_ne_zero j)).1
    simpa using this
  have hP : ∀ b : S, b ∈ IsLocalRing.maximalIdeal S ↔
      ¬_root_.Desingularization.LogRegularModels.IsUnitIn S (b : L) := by
    intro b
    rw [hU, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have hfin : Algebra.trdeg k (FractionRing (S ⧸ IsLocalRing.maximalIdeal S)) < Cardinal.aleph0 := by
    rw [LogCharts.EtaleLogCharts.trdeg_fractionRing]
    calc Algebra.trdeg k (S ⧸ IsLocalRing.maximalIdeal S) ≤ Algebra.trdeg k S :=
          trdeg_le_of_surjective (Ideal.Quotient.mkₐ k _) (Ideal.Quotient.mkₐ_surjective k _)
      _ ≤ Algebra.trdeg k L := trdeg_le_of_injective S.val Subtype.val_injective
      _ < Cardinal.aleph0 := by rw [hL]; exact Cardinal.natCast_lt_aleph0
  obtain ⟨m, hm⟩ := Cardinal.lt_aleph0.1 hfin
  have a₁ := LogCharts.EtaleLogCharts.le_trdeg_fractionRing_quotient h₁ (mem h₁) _ inferInstance hP hm
  have b₁ := LogCharts.EtaleLogCharts.trdeg_fractionRing_quotient_le_of_residueBasis h₁ le_rfl (mem h₁) _ hP hm
  have a₂ := LogCharts.EtaleLogCharts.le_trdeg_fractionRing_quotient h₂ (mem h₂) _ inferInstance hP hm
  have b₂ := LogCharts.EtaleLogCharts.trdeg_fractionRing_quotient_le_of_residueBasis h₂ le_rfl (mem h₂) _ hP hm
  omega

theorem dimension_bound (k : Type u) [Field k] [Desingularization.PerfectBaseField k] : OrbitCoordDimension k := by
  intro K L _ _ _ _ F Y I Wd R0 o p hpP hpU hloc lam ν hν hνw hL d W hres hsep
  have hb := base_field_axioms k
  have hG := base_field_grading k
  have hSloc := (hb.1.mp o.localAlgebra_mem_spec).1
  have hR0loc := (hb.1.mp o.base_mem_spec).1
  have hcomap : o.localAlgebra.comap F.embedding = R0 := o.comap_localAlgebra
  by_cases h0 : lam = 0
  · subst h0
    rw [if_pos rfl, add_zero]
    haveI : IsLocalRing o.localAlgebra := hb.2.mp hSloc
    have hgen := exists_adjoin_mul_sub_mem_nonUnits hb hG F.transcendental F.4 o.chartAlgebra_invariant
      o.localAlgebra_mem_spec hpP hpU hν hνw hL
    rw [hloc, hcomap] at hgen
    obtain ⟨g, hg⟩ := hνw
    have hνg : ν = F.embedding g := by rw [hg, zpow_zero, mul_one]
    have hgR : g ∈ R0 := (DominatingRings.isUnit_of_map F.embedding hcomap (hνg ▸ hν)).1
    have hsub : Algebra.adjoin k (F.embedding '' (R0 : Set K) ∪ {ν}) ≤ Subalgebra.map F.embedding R0 := by
      refine Algebra.adjoin_le ?_
      rintro x (⟨y, hy, rfl⟩ | hx)
      · exact ⟨y, hy, rfl⟩
      · rw [Set.mem_singleton_iff.1 hx, hνg]
        exact ⟨g, hgR, rfl⟩
    have key : ∀ x ∈ _root_.Desingularization.LogRegularModels.nonUnits o.localAlgebra, ∀ e,
        _root_.Desingularization.LogRegularModels.IsUnitIn o.localAlgebra e →
        x * e⁻¹ ∈ _root_.Desingularization.LogRegularModels.nonUnits o.localAlgebra := by
      rintro x ⟨hxS, hxU⟩ e ⟨heS, he0, heiS⟩
      refine ⟨o.localAlgebra.mul_mem hxS heiS, fun ⟨h1, h2, h3⟩ => hxU ⟨hxS, ?_, ?_⟩⟩
      · rintro rfl
        exact h2 (zero_mul _)
      · have hx : x⁻¹ = (x * e⁻¹)⁻¹ * e⁻¹ := by
          rw [mul_inv, inv_inv, mul_assoc, mul_inv_cancel₀ he0, mul_one]
        rw [hx]
        exact o.localAlgebra.mul_mem h3 heiS
    have hgen0 : ∀ f ∈ o.localAlgebra, ∃ r ∈ R0,
        f - F.embedding r ∈ _root_.Desingularization.LogRegularModels.nonUnits o.localAlgebra := by
      intro f hf
      obtain ⟨n, hn, e, he, heU, hfe⟩ := hgen f hf
      obtain ⟨r₁, hr₁, rfl⟩ := Subalgebra.mem_map.1 (hsub hn)
      obtain ⟨r₂, hr₂, rfl⟩ := Subalgebra.mem_map.1 (hsub he)
      have hr₂U := DominatingRings.isUnit_of_map F.embedding hcomap heU
      refine ⟨r₁ * r₂⁻¹, R0.mul_mem hr₁ hr₂U.2.2, ?_⟩
      have h := key _ hfe _ heU
      have he0 : F.embedding r₂ ≠ 0 := heU.2.1
      rw [map_mul, map_inv₀]
      convert h using 1
      rw [sub_mul, mul_assoc, mul_inv_cancel₀ he0, mul_one]
    have hbasis := DominatingRings.isResidueBasis_map F.embedding hcomap hgen0 hres
    exact card_eq_of_residueBases o.localAlgebra (fun x => hb.3 x) o.logCoords.dim o.logCoords.res hbasis
  · rw [if_neg h0]
    have hmap : Subalgebra.map F.embedding R0 ≤ o.localAlgebra := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hx
      have hy' : y ∈ o.localAlgebra.comap F.embedding := by rw [hcomap]; exact hy
      exact hy'
    have hgauss := isUnit_sum_mul_pow_iff hb hG F.transcendental F.4 o.chartAlgebra_invariant
      o.localAlgebra_mem_spec hpP hpU h0 hν hνw
    have hgen := exists_adjoin_mul_sub_mem_nonUnits hb hG F.transcendental F.4 o.chartAlgebra_invariant
      o.localAlgebra_mem_spec hpP hpU hν hνw hL
    rw [hloc, hcomap] at hgauss hgen
    exact (base_field_residue_star k F.embedding R0 o.localAlgebra ν W hR0loc hSloc hmap hν
      (fun s a ha => hgauss s a ha) hgen hres hsep _ o.logCoords).1

end Desingularization.WeakFactorization.WallCharts
