import Desingularization.LocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.SeriesFamilies.TaylorMapSubstitution
open scoped BigOperators
open MvPowerSeries
namespace Desingularization.SemistableReduction.BallFamilies.CubeTaylorMapsSubstitution
open Desingularization.SemistableReduction.BallPresentations Desingularization.LogRegularModels Desingularization.SemistableReduction.BirationalAlgebra
universe u

variable {k K K' : Type u} [Field k] [Desingularization.PerfectBaseField k] [Field K] [Algebra k K] [Field K'] [Algebra k K']

theorem exists_mapCoeffs_taylor_eq_subst_taylor_apply_map (hB : SubalgebraSpectrumProperties k) (hNF : NormalizationFinite k) (hDeformationExtension : DeformationExtensionProperties k) (hK : CoeffPreservationProperties k) (hLogChartBallPresentation : LogChartBallPresentationProperties k)
    (hST : LogSubmersiveTaylorSubstitution k) (i : K →ₐ[k] K') {ι : Type} [Fintype ι] (v : ι → K') (N : ι → ℕ) (R : Subalgebra k K)
    (π : Desingularization.LogRegularModels.IdealSheaf k K) (g : K) (π' : Desingularization.LogRegularModels.IdealSheaf k K') (hQ : IsCubeVariables i v N) (hR : IsPoint R) (hg : g ∈ R) (hg0 : g ≠ 0)
    (hπ : π R = Desingularization.LogRegularModels.spanIn R {g}) (R' : Subalgebra k K') (hR's : R' ∈ Desingularization.LogRegularModels.spec (cubeChartOfGenerator i R g v N))
    (hd : Desingularization.LogRegularModels.Dominates R' (R.map i)) (hπ' : π' R' = Desingularization.LogRegularModels.spanIn R' {i g})
    (L : Desingularization.LogRegularModels.LogCoordinates R (π R)) (L' : Desingularization.LogRegularModels.LogCoordinates R' (π' R'))
    (τ : K →ₐ[k] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K)
    (τ' : K' →ₐ[k] MvPowerSeries (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) K')
    (hτ0 : ∀ f, constantCoeff (τ f) = f) (hτT : IsLogTranslation L 1 τ) (hτ'0 : ∀ f, constantCoeff (τ' f) = f)
    (hτ'T : IsLogTranslation L' 1 τ') :
    ∃ c : (Fin L'.r ⊕ Fin L'.c ⊕ Fin L'.d) → MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K',
      (∀ l, HasCoeffsIn R' (c l) ∧ constantCoeff (c l) = 0) ∧ ∀ f, mapCoeffs i (τ f) = subst c (τ' (i f)) := by
  obtain ⟨A₀, hA₀, hA₀R, -, hR', hspec⟩ := exists_chart_mem_spec_normalize_adjoin_of_mem_spec hB hNF i v N R g hQ hR hg R' hR's hd
  have hL := isLogCoordSystem_of_isLogTranslation hLogChartBallPresentation π R g hR hg hg0 hπ L τ hτ0 hτT
  have hig : i g ∈ R' := hd.1 ⟨g, hg, rfl⟩
  have hig0 : i g ≠ 0 := (map_ne_zero i).mpr hg0
  have hπR' : π' R' ⊆ R' := by rw [hπ']; exact spanIn_singleton_subset hig
  have hπne' : ∃ f ∈ π' R', f ≠ 0 := ⟨i g, by rw [hπ']; exact self_mem_spanIn_singleton _, hig0⟩
  have hgM : g ∈ Desingularization.LogRegularModels.monomials π R := ⟨hg, hg0, by
    rw [hπ]; intro f hf; exact ⟨spanIn_singleton_subset hg hf, 1, by rw [pow_one]; exact hf⟩⟩
  obtain ⟨u, hu, -, hug⟩ := hL.scales g hgM
  let ψ₀ : K →ₐ[k] MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K' := (mapAlgHom i _).comp τ
  obtain ⟨ψ, hψm, hψi, hψv⟩ := hDeformationExtension.ext i v ψ₀ (fun a => C (v a)) hQ.2.1 hQ.2.2
    (fun f => by simp only [ψ₀, AlgHom.comp_apply, constantCoeff_mapAlgHom, hτ0])
    (fun a => by simp)
  have hqchg : cubeChartOfGenerator i R g v N ≤ R' := (hB.spec_iff.mp hR's).2.1
  have hv : ∀ a, v a ∈ R' := fun a =>
    hqchg (le_normalize (adjoinVarsAndPowDivVars i R g v N) (Algebra.subset_adjoin (Or.inl (Or.inr ⟨a, rfl⟩))))
  have hgv : ∀ a, i g ^ N a / v a ∈ R' := fun a =>
    hqchg (le_normalize (adjoinVarsAndPowDivVars i R g v N) (Algebra.subset_adjoin (Or.inr ⟨a, rfl⟩)))
  have hv0 : ∀ a, v a ≠ 0 := fun a => hQ.2.1.ne_zero a
  have hmapu : HasCoeffsIn (R' : Set K') (mapAlgHom i _ u) := hasCoeffsIn_mapAlgHom i hd.1 hu
  have hψg : ψ (i g) = C (i g) * mapAlgHom i _ u := by
    rw [hψi]; simp only [ψ₀, AlgHom.comp_apply, hug, map_mul, mapAlgHom_C]
  have hgen : ∀ f ∈ ((A₀.map i : Set K') ∪ Set.range v ∪ Set.range (fun a => i g ^ N a / v a)),
      HasCoeffsIn (R' : Set K') (ψ f) := by
    rintro f ((⟨a, ha, rfl⟩ | ⟨a, rfl⟩) | ⟨a, rfl⟩)
    · show HasCoeffsIn (R' : Set K') (ψ (i a))
      rw [hψi]; exact hasCoeffsIn_mapAlgHom i hd.1 (hL.keeps a (hA₀R ha))
    · rw [hψv]; exact hasCoeffsIn_C R' (hv a)
    · have hCv : (C (v a) : MvPowerSeries (Fin L.r ⊕ Fin L.c ⊕ Fin L.d) K') * C (v a)⁻¹ = 1 := by
        rw [← map_mul, mul_inv_cancel₀ (hv0 a), map_one]
      have he : ψ (i g ^ N a / v a) = C (i g ^ N a / v a) * (mapAlgHom i _ u) ^ N a := by
        calc ψ (i g ^ N a / v a) = ψ (i g ^ N a / v a) * (C (v a) * C (v a)⁻¹) := by rw [hCv, mul_one]
          _ = ψ (i g ^ N a / v a * v a) * C (v a)⁻¹ := by rw [map_mul, hψv, mul_assoc]
          _ = ψ (i g) ^ N a * C (v a)⁻¹ := by rw [div_mul_cancel₀ _ (hv0 a), map_pow]
          _ = C (i g ^ N a / v a) * (mapAlgHom i _ u) ^ N a := by
            rw [hψg, mul_pow, ← map_pow, div_eq_mul_inv, map_mul]; ring
      rw [he]
      exact hasCoeffsIn_C_mul R' (hgv a) (hasCoeffsIn_pow R' hmapu _)
  have hKq : ∀ f ∈ adjoinVarsAndPowDivVars i A₀ g v N, HasCoeffsIn (R' : Set K') (ψ f) := fun f hf => hK.kadjoin ψ hgen f hf
  have hKeep : PreservesCoeffs ψ (R' : Set K') :=
    hLogChartBallPresentation.into ψ (adjoinVarsAndPowDivVars i A₀ g v N) R' R' hψm hR' (spansFractionField_adjoinVarsAndPowDivVars i A₀ g v N hQ hA₀.2.1) hKq hspec le_rfl
  have hs : ∀ f ∈ Desingularization.LogRegularModels.spanIn R' {i g}, HasCoeffsIn (Desingularization.LogRegularModels.spanIn R' {i g}) (ψ f) := by
    refine hK.kspan ψ hKeep ?_
    rintro f rfl d
    rw [hψg, coeff_C_mul]
    exact mem_spanIn_singleton.mpr ⟨coeff d (mapAlgHom i _ u), hmapu d, by ring⟩
  have hrad : ∀ f ∈ π' R', HasCoeffsIn (Desingularization.LogRegularModels.radical R' (π' R')) (ψ f) := by
    intro f hf d
    rw [hπ'] at hf ⊢
    have h1 := hs f hf d
    exact ⟨spanIn_singleton_subset hig h1, 1, by rw [pow_one]; exact Submodule.subset_span h1⟩
  let s : PowerSeriesMap K' := ⟨Fin L.r ⊕ Fin L.c ⊕ Fin L.d, inferInstance, ψ⟩
  obtain ⟨c, hcN, hc⟩ := (hST π' R' L' τ' hR' hπR' hπne' hτ'0 hτ'T s ψ (fun _ => rfl) hψm hKeep hrad).1
  refine ⟨c, hcN, fun f => ?_⟩
  rw [← mapAlgHom_apply, ← hc, hψi]
  rfl

end Desingularization.SemistableReduction.BallFamilies.CubeTaylorMapsSubstitution
