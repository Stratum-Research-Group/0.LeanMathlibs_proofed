import Desingularization.SemistableReduction.EquivariantFamilies.HenselianRepresentationProperties
import Desingularization.SemistableReduction.ChartsOfValuations.GaussTupleAtlasIntegrallyClosed
import Desingularization.SemistableReduction.StableCharts.CenterSubalgebra
open IntermediateField
open scoped NNReal
universe u

namespace Desingularization.SemistableReduction.EquivariantActions.UnitNormMap

variable {k Ω : Type u} [Field k] [NormedField Ω] [Algebra k Ω]

theorem coe_ne_zero_of_norm_apply_eq_one {B : Subalgebra k Ω} (σ₀ : B →ₐ[k] Ω) {q : B} (h : ‖σ₀ q‖ = 1) : (q : Ω) ≠ 0 := fun e => by
  have e' : q = 0 := Subtype.ext e
  rw [e', map_zero, norm_zero] at h
  exact zero_ne_one h

theorem norm_apply_mul_eq_one {B : Subalgebra k Ω} (σ₀ : B →ₐ[k] Ω) {q q' : B} (h : ‖σ₀ q‖ = 1) (h' : ‖σ₀ q'‖ = 1) :
    ‖σ₀ (q * q')‖ = 1 := by
  rw [map_mul, norm_mul, h, h', one_mul]

theorem norm_apply_one {B : Subalgebra k Ω} (σ₀ : B →ₐ[k] Ω) : ‖σ₀ 1‖ = 1 := by
  rw [map_one, norm_one]

end Desingularization.SemistableReduction.EquivariantActions.UnitNormMap

namespace Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall
open Desingularization.SemistableReduction.LocalMonomialization Desingularization.SemistableReduction.FormalFlows Desingularization.HenselianFunctions Desingularization.SemistableReduction.FormalFlows.LawPowerSeries Desingularization.SemistableReduction.EquivariantActions.UnitNormMap

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]

def localizationAtUnitNorm (B : Subalgebra k Ω) (σ₀ : B →ₐ[k] Ω) : Subalgebra k Ω where
  carrier := {f | ∃ p q : B, ‖σ₀ q‖ = 1 ∧ f = (p : Ω) / q}
  mul_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * p', q * q', norm_apply_mul_eq_one σ₀ hq hq', by
      rw [Subalgebra.coe_mul, Subalgebra.coe_mul, div_mul_div_comm]⟩
  add_mem' := by
    rintro _ _ ⟨p, q, hq, rfl⟩ ⟨p', q', hq', rfl⟩
    exact ⟨p * q' + q * p', q * q', norm_apply_mul_eq_one σ₀ hq hq', by
      rw [div_add_div _ _ (coe_ne_zero_of_norm_apply_eq_one σ₀ hq) (coe_ne_zero_of_norm_apply_eq_one σ₀ hq')]
      simp only [Subalgebra.coe_add, Subalgebra.coe_mul]⟩
  algebraMap_mem' c := ⟨algebraMap k B c, 1, norm_apply_one σ₀, by simp⟩

variable {B : Subalgebra k Ω} {σ₀ : B →ₐ[k] Ω}

theorem mem_localizationAtUnitNorm {f : Ω} : f ∈ localizationAtUnitNorm B σ₀ ↔ ∃ p q : B, ‖σ₀ q‖ = 1 ∧ f = (p : Ω) / q := Iff.rfl

theorem le_localizationAtUnitNorm : B ≤ localizationAtUnitNorm B σ₀ := fun f hf => ⟨⟨f, hf⟩, 1, norm_apply_one σ₀, by simp⟩

theorem localizationAtUnitNorm_le_centerSubalgebra (hle : ∀ q : B, ‖(q : Ω)‖ ≤ 1) (hsm : ∀ q : B, ‖(q : Ω)‖ < 1 → ‖σ₀ q‖ < 1) :
    localizationAtUnitNorm B σ₀ ≤ localizationAtCenterSubalgebra (normValuation Ω) B := by
  rintro _ ⟨p, q, hq, rfl⟩
  have h1 : ‖(q : Ω)‖ = 1 := le_antisymm (hle q) (not_lt.1 fun h => (hsm q h).ne hq)
  exact ⟨p, p.2, q, q.2, normValuation_eq_one_iff.2 h1, rfl⟩

theorem isIntegrallyClosed_localizationAtUnitNorm [IsIntegrallyClosed B] : IsIntegrallyClosed (localizationAtUnitNorm B σ₀) := by
  let _ : Algebra B (localizationAtUnitNorm B σ₀) := (Subalgebra.inclusion le_localizationAtUnitNorm).toRingHom.toAlgebra
  let M : Submonoid B :=
    { carrier := {q | ‖σ₀ q‖ = 1}
      mul_mem' := fun {x y} hx hy => norm_apply_mul_eq_one σ₀ hx hy
      one_mem' := norm_apply_one σ₀ }
  have hM : M ≤ nonZeroDivisors B := fun h hh => mem_nonZeroDivisors_of_ne_zero (by
    rintro rfl
    exact coe_ne_zero_of_norm_apply_eq_one σ₀ (q := 0) hh rfl)
  have : IsLocalization M (localizationAtUnitNorm B σ₀) := by
    rw [isLocalization_iff]
    refine ⟨fun y => ?_, fun z => ?_, @fun x y hxy => ⟨1, ?_⟩⟩
    · have hy : ‖σ₀ (y : B)‖ = 1 := y.2
      refine isUnit_iff_exists_inv.2 ⟨⟨((y : B) : Ω)⁻¹, 1, (y : B), hy, by simp⟩, ?_⟩
      exact Subtype.ext (mul_inv_cancel₀ (coe_ne_zero_of_norm_apply_eq_one σ₀ hy))
    · obtain ⟨p, q, hq, hz⟩ := mem_localizationAtUnitNorm.1 z.2
      refine ⟨(p, ⟨q, hq⟩), Subtype.ext ?_⟩
      change (z : Ω) * q = p
      rw [hz, div_mul_cancel₀ _ (coe_ne_zero_of_norm_apply_eq_one σ₀ hq)]
    · have : (x : Ω) = y := congrArg (fun t : localizationAtUnitNorm B σ₀ => (t : Ω)) hxy
      rw [Subtype.ext this]
  exact isIntegrallyClosed_of_isLocalization (localizationAtUnitNorm B σ₀) M hM

theorem exists_extension_localizationAtUnitNorm (σ : B →ₐ[k] Ω) (hσ : ∀ q : B, ‖σ₀ q‖ = 1 → σ q ≠ 0) :
    ∃ σ' : localizationAtUnitNorm B σ₀ →ₐ[k] Ω, ∀ (p q : B) (f : localizationAtUnitNorm B σ₀), ‖σ₀ q‖ = 1 → (f : Ω) = p / q → σ' f = σ p / σ q := by
  classical
  have wd : ∀ {p q p' q' : B}, ‖σ₀ q‖ = 1 → ‖σ₀ q'‖ = 1 → (p : Ω) / q = (p' : Ω) / q' →
      σ p / σ q = σ p' / σ q' := by
    intro p q p' q' hq hq' he
    rw [div_eq_div_iff (coe_ne_zero_of_norm_apply_eq_one σ₀ hq) (coe_ne_zero_of_norm_apply_eq_one σ₀ hq')] at he
    rw [div_eq_div_iff (hσ q hq) (hσ q' hq'), ← map_mul, ← map_mul]
    congr 1
    exact Subtype.ext he
  let V : localizationAtUnitNorm B σ₀ → Ω := fun f =>
    σ (Classical.choose (mem_localizationAtUnitNorm.1 f.2)) / σ (Classical.choose (Classical.choose_spec (mem_localizationAtUnitNorm.1 f.2)))
  have hV : ∀ (p q : B) (f : localizationAtUnitNorm B σ₀), ‖σ₀ q‖ = 1 → (f : Ω) = p / q → V f = σ p / σ q := by
    intro p q f hq hf
    have hs := Classical.choose_spec (Classical.choose_spec (mem_localizationAtUnitNorm.1 f.2))
    exact wd hs.1 hq (hs.2.symm.trans hf)
  have e1 := norm_apply_one σ₀
  let P : localizationAtUnitNorm B σ₀ →ₐ[k] Ω :=
    { toFun := V
      map_one' := by
        rw [hV 1 1 1 e1 (by simp), map_one, div_one]
      map_mul' := by
        intro f g
        obtain ⟨pf, qf, hqf, hf⟩ := mem_localizationAtUnitNorm.1 f.2
        obtain ⟨pg, qg, hqg, hg⟩ := mem_localizationAtUnitNorm.1 g.2
        rw [hV pf qf f hqf hf, hV pg qg g hqg hg, hV (pf * pg) (qf * qg) (f * g) (norm_apply_mul_eq_one σ₀ hqf hqg) (by
          rw [Subalgebra.coe_mul, hf, hg, Subalgebra.coe_mul, Subalgebra.coe_mul,
            div_mul_div_comm]), map_mul, map_mul, div_mul_div_comm]
      map_zero' := by
        rw [hV 0 1 0 e1 (by simp), map_zero, zero_div]
      map_add' := by
        intro f g
        obtain ⟨pf, qf, hqf, hf⟩ := mem_localizationAtUnitNorm.1 f.2
        obtain ⟨pg, qg, hqg, hg⟩ := mem_localizationAtUnitNorm.1 g.2
        rw [hV pf qf f hqf hf, hV pg qg g hqg hg, hV (pf * qg + qf * pg) (qf * qg) (f + g)
          (norm_apply_mul_eq_one σ₀ hqf hqg) (by
          rw [Subalgebra.coe_add, hf, hg, div_add_div _ _ (coe_ne_zero_of_norm_apply_eq_one σ₀ hqf) (coe_ne_zero_of_norm_apply_eq_one σ₀ hqg)]
          simp only [Subalgebra.coe_add, Subalgebra.coe_mul]),
          div_add_div _ _ (hσ qf hqf) (hσ qg hqg), map_add, map_mul, map_mul, map_mul]
      commutes' := by
        intro c
        rw [hV (algebraMap k B c) 1 _ e1 (by simp), map_one, div_one, AlgHom.commutes] }
  exact ⟨P, hV⟩

theorem isAdmissible_idealNormLtOne_of_norm_le_one (A : Subalgebra k Ω) (χ : A →ₐ[k] Ω) (h1 : ∀ f, ‖χ f‖ ≤ 1)
    (h2 : ∀ f : A, ‖(f : Ω)‖ < 1 → ‖χ f‖ < 1) : Desingularization.HenselianFunctions.IsAdmissible (HenselianRepresentation.idealNormLtOne A) (χ : A →+* Ω) := by
  refine ⟨fun f => h1 f, fun a ha => ?_⟩
  change ‖χ a‖ < 1
  refine Submodule.span_induction (p := fun a _ => ‖χ a‖ < 1) (fun x hx => h2 x hx) (by simp)
    (fun x y _ _ hx hy => ?_) (fun c x _ hx => ?_) ha
  · rw [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt hx hy)
  · rw [smul_eq_mul, map_mul, norm_mul]
    calc ‖χ c‖ * ‖χ x‖ ≤ 1 * ‖χ x‖ := mul_le_mul_of_nonneg_right (h1 c) (norm_nonneg _)
      _ < 1 := by rwa [one_mul]

theorem localizationAtUnitNorm_norm_le_one_and_isAdmissible (hle : ∀ q : B, ‖(q : Ω)‖ ≤ 1) (hsm : ∀ q : B, ‖(q : Ω)‖ < 1 → ‖σ₀ q‖ < 1)
    (σ : B →ₐ[k] Ω) (hσle : ∀ q, ‖σ q‖ ≤ 1) (hσsm : ∀ q : B, ‖(q : Ω)‖ < 1 → ‖σ q‖ < 1)
    (hσu : ∀ q : B, ‖σ₀ q‖ = 1 → ‖σ q‖ = 1) (σ' : localizationAtUnitNorm B σ₀ →ₐ[k] Ω)
    (hσ' : ∀ (p q : B) (f : localizationAtUnitNorm B σ₀), ‖σ₀ q‖ = 1 → (f : Ω) = p / q → σ' f = σ p / σ q) :
    (∀ f, ‖σ' f‖ ≤ 1) ∧ Desingularization.HenselianFunctions.IsAdmissible (HenselianRepresentation.idealNormLtOne (localizationAtUnitNorm B σ₀)) (σ' : localizationAtUnitNorm B σ₀ →+* Ω) := by
  have b : ∀ f, ‖σ' f‖ ≤ 1 := fun f => by
    obtain ⟨p, q, hq, hf⟩ := mem_localizationAtUnitNorm.1 f.2
    rw [hσ' p q f hq hf, norm_div, hσu q hq, div_one]
    exact hσle p
  refine ⟨b, isAdmissible_idealNormLtOne_of_norm_le_one _ σ' b fun f hfn => ?_⟩
  obtain ⟨p, q, hq, hf⟩ := mem_localizationAtUnitNorm.1 f.2
  have hq1 : ‖(q : Ω)‖ = 1 := le_antisymm (hle q) (not_lt.1 fun h => (hsm q h).ne hq)
  rw [hf, norm_div, hq1, div_one] at hfn
  rw [hσ' p q f hq hf, norm_div, hσu q hq, div_one]
  exact hσsm p hfn

end Desingularization.SemistableReduction.EquivariantActions.MapsOntoGaussBall
