import Desingularization.SemistableReduction.StableCharts.CloseSubalgebra
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.SemistableReduction.FormalFlows
open Desingularization.SemistableReduction.LocalMonomialization
namespace TowerExtensions
namespace UnitBallLifting
namespace UnitTimesMonomial
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem productChartRing_mono {C C' : MonomialChart (normValuation Ω) L} (h : C.R ≤ C'.R) : productChartRing C a ≤ productChartRing C' a :=
  localizationAtCenterSubalgebra_mono (sup_le_sup_right h _)

theorem localRing_le_productChartRing (C : MonomialChart (normValuation Ω) L) : C.R ≤ productChartRing C a := le_sup_left.trans (le_localizationAtCenterSubalgebra _)

theorem productChartRing_eq_centerSubalgebra_sup {C C' : MonomialChart (normValuation Ω) L} (X : Subalgebra k Ω) (hR : C'.R = localizationAtCenterSubalgebra (normValuation Ω) (C.R ⊔ X)) :
    productChartRing C' a = localizationAtCenterSubalgebra (normValuation Ω) (productChartRing C a ⊔ X) := by
  show localizationAtCenterSubalgebra (normValuation Ω) (C'.R ⊔ _) = localizationAtCenterSubalgebra (normValuation Ω) (localizationAtCenterSubalgebra (normValuation Ω) (C.R ⊔ _) ⊔ X)
  rw [hR, localizationAtCenterSubalgebra_sup_left, localizationAtCenterSubalgebra_sup_left, sup_right_comm]

theorem inv_mem_productChartRing_of_norm_eq_one (C : MonomialChart (normValuation Ω) L) : ∀ e ∈ productChartRing C a, ‖e‖ = 1 → e⁻¹ ∈ productChartRing C a := fun _ he h1 =>
  inv_mem_localizationAtCenterSubalgebra he (NNReal.eq (by simpa using h1))

theorem monomialCoordinates_ne_zero (C : MonomialChart (normValuation Ω) L) : ∀ i, C.x i ≠ 0 := C.valIndep.1

theorem exists_isUnitTimesMonomial_mul_mem_sup_adjoin {C C' : MonomialChart (normValuation Ω) L} (hLE : C.IsDominatedBy C') :
    ∀ g ∈ C'.R ⊔ Algebra.adjoin k (Set.range a), ∃ b ∈ C.R, IsUnitTimesMonomial C'.R C'.x b ∧
      g * b ∈ C.R ⊔ Algebra.adjoin k (Set.range a) := by
  let B₀ := C.R ⊔ Algebra.adjoin k (Set.range a)
  have hCB : ∀ {b}, b ∈ C.R → b ∈ B₀ := fun hb => (le_sup_left : C.R ≤ B₀) hb
  let T : Subalgebra k Ω :=
    { carrier := {g | ∃ b ∈ C.R, IsUnitTimesMonomial C'.R C'.x b ∧ g * b ∈ B₀}
      mul_mem' := by
        rintro g₁ g₂ ⟨b₁, hb₁, hm₁, h₁⟩ ⟨b₂, hb₂, hm₂, h₂⟩
        refine ⟨b₁ * b₂, C.R.mul_mem hb₁ hb₂, hm₁.mul (monomialCoordinates_ne_zero C') hm₂, ?_⟩
        have e : g₁ * g₂ * (b₁ * b₂) = (g₁ * b₁) * (g₂ * b₂) := by ring
        rw [e]; exact B₀.mul_mem h₁ h₂
      add_mem' := by
        rintro g₁ g₂ ⟨b₁, hb₁, hm₁, h₁⟩ ⟨b₂, hb₂, hm₂, h₂⟩
        refine ⟨b₁ * b₂, C.R.mul_mem hb₁ hb₂, hm₁.mul (monomialCoordinates_ne_zero C') hm₂, ?_⟩
        have e : (g₁ + g₂) * (b₁ * b₂) = (g₁ * b₁) * b₂ + (g₂ * b₂) * b₁ := by ring
        rw [e]; exact B₀.add_mem (B₀.mul_mem h₁ (hCB hb₂)) (B₀.mul_mem h₂ (hCB hb₁))
      algebraMap_mem' := fun c =>
        ⟨1, C.R.one_mem, isUnitTimesMonomial_of_norm_eq_one _ C'.R.one_mem norm_one, by rw [mul_one]; exact B₀.algebraMap_mem c⟩ }
  have hle : C'.R ⊔ Algebra.adjoin k (Set.range a) ≤ T := by
    refine sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)
    · obtain ⟨b, hb, hm, hfb⟩ := hLE.1.2 f hf
      exact ⟨b, hb, (isMonomial_iff_isUnitTimesMonomial C' b).1 hm, hCB hfb⟩
    · rintro _ ⟨i, rfl⟩
      refine ⟨1, C.R.one_mem, isUnitTimesMonomial_of_norm_eq_one _ C'.R.one_mem norm_one, ?_⟩
      rw [mul_one]
      exact (le_sup_right : Algebra.adjoin k (Set.range a) ≤ B₀) (Algebra.subset_adjoin ⟨i, rfl⟩)
  exact fun g hg => hle hg

theorem exists_isUnitTimesMonomial_mul_mem_productChartRing {C C' : MonomialChart (normValuation Ω) L} (hLE : C.IsDominatedBy C') :
    ∀ f ∈ productChartRing C' a, ∃ b ∈ productChartRing C a, IsUnitTimesMonomial (productChartRing C' a) C'.x b ∧ f * b ∈ productChartRing C a := by
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  obtain ⟨bg, hbg, hmg, hgb⟩ := exists_isUnitTimesMonomial_mul_mem_sup_adjoin (a := a) hLE g hg
  obtain ⟨bh, hbh, hmh, hhb⟩ := exists_isUnitTimesMonomial_mul_mem_sup_adjoin (a := a) hLE h hh
  have h1' : ‖h‖ = 1 := congrArg NNReal.toReal h1
  have h0 : h ≠ 0 := by intro h0; rw [h0, norm_zero] at h1'; exact zero_ne_one h1'
  refine ⟨bg * (h * bh), (productChartRing C a).mul_mem (localRing_le_productChartRing C hbg) (le_localizationAtCenterSubalgebra _ hhb), ?_, ?_⟩
  · exact (hmg.of_le (localRing_le_productChartRing C')).mul (monomialCoordinates_ne_zero C')
      ((isUnitTimesMonomial_of_norm_eq_one _ (le_localizationAtCenterSubalgebra _ hh) h1').mul (monomialCoordinates_ne_zero C') (hmh.of_le (localRing_le_productChartRing C')))
  · have e : g / h * (bg * (h * bh)) = (g * bg) * bh := by field_simp
    rw [e]; exact (productChartRing C a).mul_mem (le_localizationAtCenterSubalgebra _ hgb) (localRing_le_productChartRing C hbh)

theorem isCentredPoint_comp_inclusion {C C' : MonomialChart (normValuation Ω) L} (hLE : C.IsDominatedBy C') (h : productChartRing C a ≤ productChartRing C' a) (π : productChartRing C' a →ₐ[k] Ω)
    (hπ : IsCentredPoint (productChartRing C' a) C'.x π) : IsCentredPoint (productChartRing C a) C.x (π.comp (Subalgebra.inclusion h)) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · rw [AlgHom.comp_apply]
    obtain ⟨h1, h2⟩ := hπ.1 (Subalgebra.inclusion h f)
    exact ⟨h1, fun hl => h2 (by rw [Subalgebra.coe_inclusion]; exact hl)⟩
  · obtain ⟨e, he, he1, c, hc⟩ := (isMonomial_iff_isUnitTimesMonomial C' _).1 (hLE.2 i)
    have heS : e ∈ productChartRing C' a := localRing_le_productChartRing C' he
    have h0 : e ≠ 0 := by intro h0; rw [h0, norm_zero] at he1; exact zero_ne_one he1
    have heinv := inv_mem_productChartRing_of_norm_eq_one C' e heS he1
    have hμS : e⁻¹ * ((Subalgebra.inclusion h f : productChartRing C' a) : Ω) ∈ productChartRing C' a :=
      (productChartRing C' a).mul_mem heinv (Subalgebra.inclusion h f).2
    have hμ : ((⟨_, hμS⟩ : productChartRing C' a) : Ω) = ∏ j, C'.x j ^ c j := by
      show e⁻¹ * ((Subalgebra.inclusion h f : productChartRing C' a) : Ω) = _
      rw [Subalgebra.coe_inclusion, hf, hc, inv_mul_cancel_left₀ h0]
    have hdec : Subalgebra.inclusion h f = ⟨e, heS⟩ * ⟨_, hμS⟩ := Subtype.ext (by
      show ((Subalgebra.inclusion h f : productChartRing C' a) : Ω)
        = e * (e⁻¹ * ((Subalgebra.inclusion h f : productChartRing C' a) : Ω))
      rw [mul_inv_cancel_left₀ h0])
    rw [AlgHom.comp_apply, hdec, map_mul, norm_mul,
      norm_map_eq_one_of_inv_mem π (fun g => (hπ.1 g).1) ⟨e, heS⟩ h0 heinv, one_mul,
      norm_map_eq_norm_of_eq_prod_zpow C'.x (fun j => localRing_le_productChartRing C' (C'.x_mem j).1) (monomialCoordinates_ne_zero C') π (fun j => hπ.2 j _ rfl) c _ hμ,
      hμ, hc, norm_mul, he1, one_mul]

theorem isCentredPoint_of_inUnitBallOf {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {ρ ρ' : S →ₐ[k] Ω} (hρ : IsCentredPoint S x ρ)
    (hS : InUnitBallOf x ρ ρ') : IsCentredPoint S x ρ' := by
  refine ⟨fun f => ?_, fun i f hf => (norm_eq_of_norm_sub_lt (hS.2 i f hf)).trans (hρ.2 i f hf)⟩
  have e : ρ' f = ρ f + (ρ' f - ρ f) := by ring
  obtain ⟨h1, h2⟩ := hρ.1 f
  refine ⟨?_, fun hl => ?_⟩
  · rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (hS.1 f).le)
  · rw [e]
    exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (h2 hl) (hS.1 f))

theorem isCentredPoint_of_range_subset {S : Subalgebra k Ω} {r r' : ℕ} {x : Fin r → Ω} {y : Fin r' → Ω}
    (h : ∀ i, ∃ j, x i = y j)
    {π : S →ₐ[k] Ω} (hπ : IsCentredPoint S y π) : IsCentredPoint S x π :=
  ⟨hπ.1, fun i f hf => by obtain ⟨j, hj⟩ := h i; rw [hj] at hf ⊢; exact hπ.2 j f hf⟩

end
end UnitTimesMonomial
end UnitBallLifting
end TowerExtensions
end Desingularization.SemistableReduction.FormalFlows
