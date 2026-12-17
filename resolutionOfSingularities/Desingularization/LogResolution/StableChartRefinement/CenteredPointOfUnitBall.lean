import Desingularization.LogResolution.StableChartRefinement.CloseSubalgebra
open IntermediateField
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall
open Desingularization.LogResolution.LocalMonomialization
namespace ChartDynamics
namespace UnitBallMoves
namespace CenteredPointExtension
noncomputable section
variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {L : IntermediateField k Ω} {N : ℕ} {a : Fin N → Ω}

theorem centerSubalgebraAdjoin_mono {C C' : ValuationChart (normValuation Ω) L} (h : C.R ≤ C'.R) : centerSubalgebraSupAdjoin C a ≤ centerSubalgebraSupAdjoin C' a :=
  centerSubalgebra_mono (sup_le_sup_right h _)

theorem centerRing_le_centerSubalgebraAdjoin (C : ValuationChart (normValuation Ω) L) : C.R ≤ centerSubalgebraSupAdjoin C a := le_sup_left.trans (le_centerSubalgebra _)

theorem centerSubalgebraAdjoin_eq_of_eq_centerSubalgebra_sup {C C' : ValuationChart (normValuation Ω) L} (X : Subalgebra k Ω) (hR : C'.R = centerSubalgebra (normValuation Ω) (C.R ⊔ X)) :
    centerSubalgebraSupAdjoin C' a = centerSubalgebra (normValuation Ω) (centerSubalgebraSupAdjoin C a ⊔ X) := by
  show centerSubalgebra (normValuation Ω) (C'.R ⊔ _) = centerSubalgebra (normValuation Ω) (centerSubalgebra (normValuation Ω) (C.R ⊔ _) ⊔ X)
  rw [hR, centerSubalgebra_sup_centerSubalgebra, centerSubalgebra_sup_centerSubalgebra, sup_right_comm]

theorem inv_mem_centerSubalgebraAdjoin_of_norm_eq_one (C : ValuationChart (normValuation Ω) L) : ∀ e ∈ centerSubalgebraSupAdjoin C a, ‖e‖ = 1 → e⁻¹ ∈ centerSubalgebraSupAdjoin C a := fun _ he h1 =>
  inv_mem_centerSubalgebra he (NNReal.eq (by simpa using h1))

theorem monomialCoords_ne_zero (C : ValuationChart (normValuation Ω) L) : ∀ i, C.x i ≠ 0 := C.valIndep.1

theorem exists_isUnitMulLaurentMonomial_mul_mem_sup_adjoin {C C' : ValuationChart (normValuation Ω) L} (hLE : C.IsDominatedBy C') :
    ∀ g ∈ C'.R ⊔ Algebra.adjoin k (Set.range a), ∃ b ∈ C.R, IsUnitMulLaurentMonomial C'.R C'.x b ∧
      g * b ∈ C.R ⊔ Algebra.adjoin k (Set.range a) := by
  let B₀ := C.R ⊔ Algebra.adjoin k (Set.range a)
  have hCB : ∀ {b}, b ∈ C.R → b ∈ B₀ := fun hb => (le_sup_left : C.R ≤ B₀) hb
  let T : Subalgebra k Ω :=
    { carrier := {g | ∃ b ∈ C.R, IsUnitMulLaurentMonomial C'.R C'.x b ∧ g * b ∈ B₀}
      mul_mem' := by
        rintro g₁ g₂ ⟨b₁, hb₁, hm₁, h₁⟩ ⟨b₂, hb₂, hm₂, h₂⟩
        refine ⟨b₁ * b₂, C.R.mul_mem hb₁ hb₂, hm₁.mul (monomialCoords_ne_zero C') hm₂, ?_⟩
        have e : g₁ * g₂ * (b₁ * b₂) = (g₁ * b₁) * (g₂ * b₂) := by ring
        rw [e]; exact B₀.mul_mem h₁ h₂
      add_mem' := by
        rintro g₁ g₂ ⟨b₁, hb₁, hm₁, h₁⟩ ⟨b₂, hb₂, hm₂, h₂⟩
        refine ⟨b₁ * b₂, C.R.mul_mem hb₁ hb₂, hm₁.mul (monomialCoords_ne_zero C') hm₂, ?_⟩
        have e : (g₁ + g₂) * (b₁ * b₂) = (g₁ * b₁) * b₂ + (g₂ * b₂) * b₁ := by ring
        rw [e]; exact B₀.add_mem (B₀.mul_mem h₁ (hCB hb₂)) (B₀.mul_mem h₂ (hCB hb₁))
      algebraMap_mem' := fun c =>
        ⟨1, C.R.one_mem, isUnitMulLaurentMonomial_of_norm_eq_one _ C'.R.one_mem norm_one, by rw [mul_one]; exact B₀.algebraMap_mem c⟩ }
  have hle : C'.R ⊔ Algebra.adjoin k (Set.range a) ≤ T := by
    refine sup_le (fun f hf => ?_) (Algebra.adjoin_le ?_)
    · obtain ⟨b, hb, hm, hfb⟩ := hLE.1.2 f hf
      exact ⟨b, hb, (isMonomial_iff_isUnitMulLaurentMonomial C' b).1 hm, hCB hfb⟩
    · rintro _ ⟨i, rfl⟩
      refine ⟨1, C.R.one_mem, isUnitMulLaurentMonomial_of_norm_eq_one _ C'.R.one_mem norm_one, ?_⟩
      rw [mul_one]
      exact (le_sup_right : Algebra.adjoin k (Set.range a) ≤ B₀) (Algebra.subset_adjoin ⟨i, rfl⟩)
  exact fun g hg => hle hg

theorem exists_isUnitMulLaurentMonomial_mul_mem_centerAdjoin {C C' : ValuationChart (normValuation Ω) L} (hLE : C.IsDominatedBy C') :
    ∀ f ∈ centerSubalgebraSupAdjoin C' a, ∃ b ∈ centerSubalgebraSupAdjoin C a, IsUnitMulLaurentMonomial (centerSubalgebraSupAdjoin C' a) C'.x b ∧ f * b ∈ centerSubalgebraSupAdjoin C a := by
  rintro _ ⟨g, hg, h, hh, h1, rfl⟩
  obtain ⟨bg, hbg, hmg, hgb⟩ := exists_isUnitMulLaurentMonomial_mul_mem_sup_adjoin (a := a) hLE g hg
  obtain ⟨bh, hbh, hmh, hhb⟩ := exists_isUnitMulLaurentMonomial_mul_mem_sup_adjoin (a := a) hLE h hh
  have h1' : ‖h‖ = 1 := congrArg NNReal.toReal h1
  have h0 : h ≠ 0 := by intro h0; rw [h0, norm_zero] at h1'; exact zero_ne_one h1'
  refine ⟨bg * (h * bh), (centerSubalgebraSupAdjoin C a).mul_mem (centerRing_le_centerSubalgebraAdjoin C hbg) (le_centerSubalgebra _ hhb), ?_, ?_⟩
  · exact (hmg.of_le (centerRing_le_centerSubalgebraAdjoin C')).mul (monomialCoords_ne_zero C') ((isUnitMulLaurentMonomial_of_norm_eq_one _ (le_centerSubalgebra _ hh) h1').mul (monomialCoords_ne_zero C') (hmh.of_le (centerRing_le_centerSubalgebraAdjoin C')))
  · have e : g / h * (bg * (h * bh)) = (g * bg) * bh := by field_simp
    rw [e]; exact (centerSubalgebraSupAdjoin C a).mul_mem (le_centerSubalgebra _ hgb) (centerRing_le_centerSubalgebraAdjoin C hbh)

theorem isCenteredPoint_comp_inclusion {C C' : ValuationChart (normValuation Ω) L} (hLE : C.IsDominatedBy C') (h : centerSubalgebraSupAdjoin C a ≤ centerSubalgebraSupAdjoin C' a) (π : centerSubalgebraSupAdjoin C' a →ₐ[k] Ω)
    (hπ : IsCentredPoint (centerSubalgebraSupAdjoin C' a) C'.x π) : IsCentredPoint (centerSubalgebraSupAdjoin C a) C.x (π.comp (Subalgebra.inclusion h)) := by
  refine ⟨fun f => ?_, fun i f hf => ?_⟩
  · rw [AlgHom.comp_apply]
    obtain ⟨h1, h2⟩ := hπ.1 (Subalgebra.inclusion h f)
    exact ⟨h1, fun hl => h2 (by rw [Subalgebra.coe_inclusion]; exact hl)⟩
  · obtain ⟨e, he, he1, c, hc⟩ := (isMonomial_iff_isUnitMulLaurentMonomial C' _).1 (hLE.2 i)
    have heS : e ∈ centerSubalgebraSupAdjoin C' a := centerRing_le_centerSubalgebraAdjoin C' he
    have h0 : e ≠ 0 := by intro h0; rw [h0, norm_zero] at he1; exact zero_ne_one he1
    have heinv := inv_mem_centerSubalgebraAdjoin_of_norm_eq_one C' e heS he1
    have hμS : e⁻¹ * ((Subalgebra.inclusion h f : centerSubalgebraSupAdjoin C' a) : Ω) ∈ centerSubalgebraSupAdjoin C' a :=
      (centerSubalgebraSupAdjoin C' a).mul_mem heinv (Subalgebra.inclusion h f).2
    have hμ : ((⟨_, hμS⟩ : centerSubalgebraSupAdjoin C' a) : Ω) = ∏ j, C'.x j ^ c j := by
      show e⁻¹ * ((Subalgebra.inclusion h f : centerSubalgebraSupAdjoin C' a) : Ω) = _
      rw [Subalgebra.coe_inclusion, hf, hc, inv_mul_cancel_left₀ h0]
    have hdec : Subalgebra.inclusion h f = ⟨e, heS⟩ * ⟨_, hμS⟩ := Subtype.ext (by
      show ((Subalgebra.inclusion h f : centerSubalgebraSupAdjoin C' a) : Ω) = e * (e⁻¹ * ((Subalgebra.inclusion h f : centerSubalgebraSupAdjoin C' a) : Ω))
      rw [mul_inv_cancel_left₀ h0])
    rw [AlgHom.comp_apply, hdec, map_mul, norm_mul, norm_apply_eq_one_of_inv_mem π (fun g => (hπ.1 g).1) ⟨e, heS⟩ h0 heinv, one_mul,
      norm_apply_eq_of_eq_prod_zpow C'.x (fun j => centerRing_le_centerSubalgebraAdjoin C' (C'.x_mem j).1) (monomialCoords_ne_zero C') π (fun j => hπ.2 j _ rfl) c _ hμ, hμ, hc,
      norm_mul, he1, one_mul]

theorem isCenteredPoint_of_isInUnitBallOf {S : Subalgebra k Ω} {r : ℕ} {x : Fin r → Ω} {ρ ρ' : S →ₐ[k] Ω} (hρ : IsCentredPoint S x ρ)
    (hS : IsInUnitBallOf x ρ ρ') : IsCentredPoint S x ρ' := by
  refine ⟨fun f => ?_, fun i f hf => (norm_eq_of_norm_sub_lt (hS.2 i f hf)).trans (hρ.2 i f hf)⟩
  have e : ρ' f = ρ f + (ρ' f - ρ f) := by ring
  obtain ⟨h1, h2⟩ := hρ.1 f
  refine ⟨?_, fun hl => ?_⟩
  · rw [e]; exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le h1 (hS.1.choose_spec.2 f |>.trans hS.1.choose_spec.1.le))
  · rw [e]; exact lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) (max_lt (h2 hl) (hS.1.choose_spec.2 f |>.trans_lt hS.1.choose_spec.1))

theorem isCenteredPoint_of_forall_exists_eq {S : Subalgebra k Ω} {r r' : ℕ} {x : Fin r → Ω} {y : Fin r' → Ω} (h : ∀ i, ∃ j, x i = y j)
    {π : S →ₐ[k] Ω} (hπ : IsCentredPoint S y π) : IsCentredPoint S x π :=
  ⟨hπ.1, fun i f hf => by obtain ⟨j, hj⟩ := h i; rw [hj] at hf ⊢; exact hπ.2 j f hf⟩

end
end CenteredPointExtension
end UnitBallMoves
end ChartDynamics
end Desingularization.LogResolution.PushedBall
