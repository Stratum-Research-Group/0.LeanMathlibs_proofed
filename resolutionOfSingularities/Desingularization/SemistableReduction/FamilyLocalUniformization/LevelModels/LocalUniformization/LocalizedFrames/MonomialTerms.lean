import Desingularization.SemistableReduction.LevelModels.LocalUniformization.EmbeddedLocalUniformization.PerfectBaseField
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.LocalizedFrames.RadicalOfSingleton
import Desingularization.SemistableReduction.FamilyLocalUniformization.LevelModels.LocalUniformization.Patching.LaurentMonomialRatios
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.FieldOfDefinition
noncomputable section
open scoped BigOperators
namespace Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood
universe u
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Desingularization.SemistableReduction.TerminalPresentations.PerfectBaseField k] {K : Type u} [Field K] [Algebra k K]

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.exists_term_isUnitIn_div_of_mem_monomials (L : Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.AlgebraicLemmas vk) {π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K} {A3 y' : Subalgebra vk.integer K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : Set (k × (Fin r → ℤ))} {yy : Fin c → K} {W : Fin d → K} {a₀ : k × (Fin r → ℤ)}
    (hLC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A3 e Q yy W a₀) (hy' : y' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A3) :
    ∀ m ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomials π y', ∃ q ∈ Q, q.1 ≠ 0 ∧ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsUnitIn y' (m / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q) := by
  have hy'pt : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.IsPoint y' := ⟨A3, hLC.1, hy'⟩
  obtain ⟨C', φ, -, -, hCQ, -⟩ := L.chartGood K π A3 r c d e Q yy W a₀ hLC y' hy'
  intro m hm
  obtain ⟨b, hb, hb0, hbu⟩ := L.monoForm K π y' hy'pt C' m hm
  obtain ⟨q, hq, f, -, hq0, hf0, hfu, hu⟩ := hCQ b hb hb0
  refine ⟨q, hq, hq0, ?_⟩
  have : m / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q = (m / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C'.e b) * (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm C'.e b * Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e f / Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q) * (Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e f)⁻¹ := by
    have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.monomialTerm_ne_zero e hq0; have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.monomialTerm_ne_zero e hf0; have := Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.monomialTerm_ne_zero C'.e hb0; field_simp
  rw [this]; exact Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isUnitIn_mul (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isUnitIn_mul hbu hu) (Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.LogBlowupPoints.isUnitIn_inv hfu)

theorem _root_.Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.term_mem_and_mem_radical_term {π : Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IdealSheaf vk K} {A3 y' : Subalgebra vk.integer K} {r c d : ℕ} {e : Fin r → Kˣ}
    {Q : Set (k × (Fin r → ℤ))} {yy : Fin c → K} {W : Fin d → K} {a₀ : k × (Fin r → ℤ)}
    (hB : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.SpecLocalizationProperties vk) (hLC : Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.IsLogChart π A3 e Q yy W a₀) (hy' : y' ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.spec A3) (hπy' : π y' ⊆ y') :
    (∀ q ∈ Q, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ A3) ∧ ∀ q ∈ Q, q.1 ≠ 0 → ∀ f ∈ π y', f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical y' {Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q} := by
  obtain ⟨-, -, ⟨hPA, -⟩, -, ha₀, -, hord, hrad⟩ := hLC
  have hA3 : A3 ≤ y' := Desingularization.SemistableReduction.TerminalPresentations.BallFamilies.CubeOverGoodPointIsGood.le_of_mem_spec hB hy'
  have hmem : ∀ q ∈ Q, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e q ∈ A3 := fun q hq => hPA (Algebra.subset_adjoin (Or.inl (Or.inl ⟨q, hq, rfl⟩)))
  refine ⟨hmem, fun q hq hq0 f hf => ?_⟩
  have h1 : f ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.radical y' (π y') := ⟨hπy' hf, 1, by rw [pow_one]; exact Submodule.subset_span hf⟩
  rw [hrad y' hy'] at h1
  obtain ⟨n, hn⟩ := hord q hq hq0
  refine Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_radical_singleton_trans h1 (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial.mem_radical_singleton_iff.2 ⟨hA3 (hmem _ ha₀), n, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.monomialTerm e (a₀.1 ^ n / q.1, n • a₀.2 - q.2), hA3 (hmem _ hn), ?_⟩)
  rw [Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.monomialTerm_div e (a₀.1 ^ n, n • a₀.2) q hq0, Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.LogChartsNearGoodPoints.monomialTerm_pow, div_mul_cancel₀ _ (Desingularization.SemistableReduction.FamilyLocalUniformization.TerminalPresentations.CubeTowers.LogBlowupPoints.monomialTerm_ne_zero e hq0)]

end Desingularization.SemistableReduction.TerminalPresentations.CubeTowers.WallWeightIdealIsMonomial
