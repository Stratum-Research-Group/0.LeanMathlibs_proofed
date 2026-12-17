import Desingularization.SemistableReduction.ResidueCharP.Dilatations.CarrierLevelForms.NoetherianPowerMultiples
open scoped NNReal
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LocalSubalgebras Desingularization.SemistableReduction.TerminalPresentations.ValuationSpaceFamilies.StableBlowupConditions Submodule

universe u
namespace Desingularization.SemistableReduction.LevelIdeals.Dilatation

variable {k K : Type u} [Field k] {vk : Valuation k ℝ≥0} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] [Field K] [Algebra k K]

theorem span_eq_of_eq_span {R : Subalgebra vk.integer K} {J S : Set K} (h : J = Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.span R S) : Submodule.span R J = Submodule.span R S := by
  rw [h]
  exact Submodule.span_eq _

theorem exists_pow_mul_mem_span_iUnion_sup_sq (hNo : ∀ A : Subalgebra vk.integer K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → IsNoetherianRing A) {Y : ModelSpace vk K} (hY : IsSeparatedVariety Y)
    {J I : IdealSheaf vk K} {l : ℕ} {𝔥 : Fin l → IdealSheaf vk K} (hJ : IsCoherentIdealSheaf Y J) (hI : IsCoherentIdealSheaf Y I) (hh : ∀ i, IsCoherentIdealSheaf Y (𝔥 i))
    (kill : ∀ R ∈ Y, (1 : K) ∈ J R → ∀ f ∈ I R, f ∈ Submodule.span R (⋃ i, 𝔥 i R) ⊔ Submodule.span R (I R) ^ 2) :
    ∃ c : ℕ, ∀ R ∈ Y, ∀ a ∈ J R, ∀ f ∈ I R, a ^ c * f ∈ Submodule.span R (⋃ i, 𝔥 i R) ⊔ Submodule.span R (I R) ^ 2 := by
  refine exists_pow_mul_mem_of_isSeparatedVariety hNo hY hJ hI (fun R => Submodule.span R (⋃ i, 𝔥 i R) ⊔ Submodule.span R (I R) ^ 2) ?_ kill
  intro A hA hsub
  obtain ⟨SI, -, -, -, hSI⟩ := hI A hA hsub
  choose S hS using fun i => hh i A hA hsub
  refine ⟨Submodule.span A (⋃ i, S i) ⊔ Submodule.span A SI ^ 2, fun R hR => ?_⟩
  have hAR := le_of_mem_spec hR
  rw [span_sup_eq_sup_span hAR, span_coe_pow hAR, span_coe_span hAR, span_coe_span hAR]
  show Submodule.span R (⋃ i, 𝔥 i R) ⊔ Submodule.span R (I R) ^ 2 = _
  rw [span_eq_of_eq_span (hSI R hR), Submodule.span_iUnion, Submodule.span_iUnion]
  congr 2
  funext i
  exact span_eq_of_eq_span ((hS i).2.2.2 R hR)

theorem exists_pow_mul_mem_ideal_mul_span_mul_prod_sup (hNo : ∀ A : Subalgebra vk.integer K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → IsNoetherianRing A) {Y : ModelSpace vk K} (hY : IsSeparatedVariety Y)
    {J I 𝔥s 𝔥0 : IdealSheaf vk K} {l : ℕ} {𝔥 : Fin l → IdealSheaf vk K} (hJ : IsCoherentIdealSheaf Y J) (hI : IsCoherentIdealSheaf Y I) (hs : IsCoherentIdealSheaf Y 𝔥s) (h0 : IsCoherentIdealSheaf Y 𝔥0) (hh : ∀ i, IsCoherentIdealSheaf Y (𝔥 i)) (p : K) (m : Fin l → ℕ)
    (kill : ∀ R ∈ Y, (1 : K) ∈ J R → ∀ f ∈ 𝔥s R, f ∈ Submodule.span R (𝔥0 R) * Submodule.span R {p} * (∏ i, Submodule.span R (𝔥 i R) ^ m i) ⊔ Submodule.span R (I R) * Submodule.span R (𝔥s R)) :
    ∃ c : ℕ, ∀ R ∈ Y, ∀ a ∈ J R, ∀ f ∈ 𝔥s R, a ^ c * f ∈ Submodule.span R (𝔥0 R) * Submodule.span R {p} * (∏ i, Submodule.span R (𝔥 i R) ^ m i) ⊔ Submodule.span R (I R) * Submodule.span R (𝔥s R) := by
  refine exists_pow_mul_mem_of_isSeparatedVariety hNo hY hJ hs (fun R => Submodule.span R (𝔥0 R) * Submodule.span R {p} * (∏ i, Submodule.span R (𝔥 i R) ^ m i) ⊔ Submodule.span R (I R) * Submodule.span R (𝔥s R)) ?_ kill
  intro A hA hsub
  obtain ⟨SI, -, -, -, hSI⟩ := hI A hA hsub
  obtain ⟨Ss, -, -, -, hSs⟩ := hs A hA hsub
  obtain ⟨S0, -, -, -, hS0⟩ := h0 A hA hsub
  choose S hS using fun i => hh i A hA hsub
  refine ⟨Submodule.span A S0 * Submodule.span A {p} * (∏ i, Submodule.span A (S i) ^ m i) ⊔ Submodule.span A SI * Submodule.span A Ss, fun R hR => ?_⟩
  have hAR := le_of_mem_spec hR
  rw [span_sup_eq_sup_span hAR, span_coe_mul hAR, span_coe_mul hAR, span_coe_mul hAR, span_prod_eq_prod_span hAR, span_coe_span hAR, span_coe_span hAR, span_coe_span hAR, span_coe_span hAR]
  show Submodule.span R (𝔥0 R) * Submodule.span R {p} * (∏ i, Submodule.span R (𝔥 i R) ^ m i) ⊔ Submodule.span R (I R) * Submodule.span R (𝔥s R) = _
  rw [span_eq_of_eq_span (hSI R hR), span_eq_of_eq_span (hSs R hR), span_eq_of_eq_span (hS0 R hR)]
  congr 2
  exact Finset.prod_congr rfl fun i _ => by rw [span_coe_pow hAR, span_coe_span hAR, span_eq_of_eq_span ((hS i).2.2.2 R hR)]

theorem exists_pow_mul_mem_span_mul_prod_sup (hNo : ∀ A : Subalgebra vk.integer K, Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.IsAffineChart A → IsNoetherianRing A) {Y : ModelSpace vk K} (hY : IsSeparatedVariety Y)
    {J I 𝔥s : IdealSheaf vk K} {l : ℕ} {𝔥 : Fin l → IdealSheaf vk K} (hJ : IsCoherentIdealSheaf Y J) (hI : IsCoherentIdealSheaf Y I) (hs : IsCoherentIdealSheaf Y 𝔥s) (hh : ∀ i, IsCoherentIdealSheaf Y (𝔥 i)) (p : K) (m : Fin l → ℕ)
    (kill : ∀ R ∈ Y, (1 : K) ∈ J R → ∀ f ∈ 𝔥s R, f ∈ Submodule.span R {p} * (∏ i, Submodule.span R (𝔥 i R) ^ m i) ⊔ Submodule.span R (I R) * Submodule.span R (𝔥s R)) :
    ∃ c : ℕ, ∀ R ∈ Y, ∀ a ∈ J R, ∀ f ∈ 𝔥s R, a ^ c * f ∈ Submodule.span R {p} * (∏ i, Submodule.span R (𝔥 i R) ^ m i) ⊔ Submodule.span R (I R) * Submodule.span R (𝔥s R) := by
  refine exists_pow_mul_mem_of_isSeparatedVariety hNo hY hJ hs (fun R => Submodule.span R {p} * (∏ i, Submodule.span R (𝔥 i R) ^ m i) ⊔ Submodule.span R (I R) * Submodule.span R (𝔥s R)) ?_ kill
  intro A hA hsub
  obtain ⟨SI, -, -, -, hSI⟩ := hI A hA hsub
  obtain ⟨Ss, -, -, -, hSs⟩ := hs A hA hsub
  choose S hS using fun i => hh i A hA hsub
  refine ⟨Submodule.span A {p} * (∏ i, Submodule.span A (S i) ^ m i) ⊔ Submodule.span A SI * Submodule.span A Ss, fun R hR => ?_⟩
  have hAR := le_of_mem_spec hR
  rw [span_sup_eq_sup_span hAR, span_coe_mul hAR, span_coe_mul hAR, span_prod_eq_prod_span hAR, span_coe_span hAR, span_coe_span hAR, span_coe_span hAR]
  show Submodule.span R {p} * (∏ i, Submodule.span R (𝔥 i R) ^ m i) ⊔ Submodule.span R (I R) * Submodule.span R (𝔥s R) = _
  rw [span_eq_of_eq_span (hSI R hR), span_eq_of_eq_span (hSs R hR)]
  congr 2
  exact Finset.prod_congr rfl fun i _ => by rw [span_coe_pow hAR, span_coe_span hAR, span_eq_of_eq_span ((hS i).2.2.2 R hR)]

end Desingularization.SemistableReduction.LevelIdeals.Dilatation
