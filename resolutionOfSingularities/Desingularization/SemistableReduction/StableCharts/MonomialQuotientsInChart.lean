import Desingularization.SemistableReduction.StableCharts.AdjoinImageAffineModel
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace Specialization
namespace RationalRankCharts
attribute [local instance] Classical.propDecidable
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {p N n nA : ℕ} {a : Fin N → Ω} {FF : Fin n → IsometricFamily K a}
  {ℓA : Fin nA → HenselianPointAction k (Desingularization.restrict (normValuation Ω) K) Ω 1} {X : ChartTowerData p K a FF ℓA} {Y : PushedValuation X}

theorem inj {L : IntermediateField k Ω} (φ : L →ₐ[k] Ω) : Function.Injective φ := φ.toRingHom.injective

theorem exists_eq_div_of_mem_chart (Z : LaterGaussExtension Y) {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : GeneratesAffineModel Z H₀) {x : Ω} (hx : x ∈ Z.R₁.R) :
    ∃ n ∈ Algebra.adjoin k (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)), ∃ d ∈ Algebra.adjoin k (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
      ‖Z.Qb d‖ = 1 ∧ x = Z.Qb n / Z.Qb d := by
  have hx' : x ∈ localizationSetAtCenter (normValuation Ω) (Algebra.adjoin k ((fun f => Z.Qb f) '' (H₀ : Set _))) := by
    rw [← hG]; exact hx
  obtain ⟨g, hg, h, hh, hw, rfl⟩ := hx'
  obtain ⟨n, hn, rfl⟩ := exists_mem_adjoin_of_mem_adjoin_image hg
  obtain ⟨d, hd, rfl⟩ := exists_mem_adjoin_of_mem_adjoin_image hh
  refine ⟨n, hn, d, hd, ?_, rfl⟩
  have : ‖Z.Qb d‖₊ = 1 := hw
  simpa using congrArg (fun t : ℝ≥0 => (t : ℝ)) this

theorem exists_eq_div_of_extendedEmbedding_mem_chart (Z : LaterGaussExtension Y) {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} (hG : GeneratesAffineModel Z H₀) {t : adjoinTuple (adjoinTuple K ![Y.u]) Z.b}
    (ht : Z.Qb t ∈ Z.R₁.R) :
    ∃ n ∈ Algebra.adjoin k (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)), ∃ d ∈ Algebra.adjoin k (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)),
      ‖Z.Qb d‖ = 1 ∧ t = n / d := by
  obtain ⟨n, hn, d, hd, h1, he⟩ := exists_eq_div_of_mem_chart Z hG ht
  refine ⟨n, hn, d, hd, h1, inj Z.Qb ?_⟩
  rw [he, map_div₀]

theorem apply_div_mem_localRing_of_norm_eq_one (Z : LaterGaussExtension Y) {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω}
    {C' : MonomialChart (normValuation Ω) ϑ.fieldRange} (hR : HasLocalRingEqLocalizationAtCenterImage Z H₀ ϑ C') {n d : adjoinTuple (adjoinTuple K ![Y.u]) Z.b}
    (hn : n ∈ Algebra.adjoin k (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))) (hd : d ∈ Algebra.adjoin k (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)))
    (h1 : ‖ϑ d‖ = 1) : ϑ (n / d) ∈ C'.R := by
  have : ϑ (n / d) ∈ (C'.R : Set Ω) := by
    rw [hR, map_div₀]
    refine ⟨ϑ n, apply_mem_adjoin_image ϑ hn, ϑ d, apply_mem_adjoin_image ϑ hd, ?_, rfl⟩
    rw [normValuation_eq_nnnorm]; exact NNReal.eq (by simpa using h1)
  exact this

theorem apply_mem_localRing_of_mem_adjoin (Z : LaterGaussExtension Y) {H₀ : Finset (adjoinTuple (adjoinTuple K ![Y.u]) Z.b)} {ϑ : adjoinTuple (adjoinTuple K ![Y.u]) Z.b →ₐ[k] Ω}
    {C' : MonomialChart (normValuation Ω) ϑ.fieldRange} (hR : HasLocalRingEqLocalizationAtCenterImage Z H₀ ϑ C') {n : adjoinTuple (adjoinTuple K ![Y.u]) Z.b}
    (hn : n ∈ Algebra.adjoin k (H₀ : Set (adjoinTuple (adjoinTuple K ![Y.u]) Z.b))) : ϑ n ∈ C'.R := by
  have := apply_div_mem_localRing_of_norm_eq_one Z hR hn (one_mem _) (by simp)
  simpa using this

theorem isMonomial_of_norm_eq_one {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) {e : Ω} (he : e ∈ C.R) (h1 : ‖e‖ = 1) : C.IsMonomial e :=
  ⟨e, he, by rw [normValuation_eq_nnnorm]; exact NNReal.eq (by simpa using h1), 0, by simp⟩

theorem isMonomial_mul {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) {f g : Ω} (hf : C.IsMonomial f) (hg : C.IsMonomial g) :
    C.IsMonomial (f * g) := by
  obtain ⟨e, he, he1, α, rfl⟩ := hf
  obtain ⟨e', he', he1', α', rfl⟩ := hg
  refine ⟨e * e', mul_mem he he', by rw [map_mul, he1, he1', one_mul], α + α', ?_⟩
  have hx0 : ∀ i, C.x i ≠ 0 := fun i => C.valIndep.1 i
  simp only [Pi.add_apply, zpow_add₀ (hx0 _), Finset.prod_mul_distrib]
  ring

theorem isMonomial_pow {L : IntermediateField k Ω} (C : MonomialChart (normValuation Ω) L) {f : Ω} (hf : C.IsMonomial f) (m : ℕ) : C.IsMonomial (f ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact isMonomial_of_norm_eq_one C (one_mem _) (by simp)
  | succ m ih => rw [pow_succ]; exact isMonomial_mul C ih hf

end RationalRankCharts
end Specialization
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
