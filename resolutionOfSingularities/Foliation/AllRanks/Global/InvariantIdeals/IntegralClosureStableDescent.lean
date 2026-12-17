import Mathlib
import Foliation.AllRanks.Global.InvariantIdeals.ConjugateIntoValuationRing
import Foliation.AllRanks.Global.InvariantIdeals.DerivationConjugation
import Foliation.AllRanks.Global.InvariantIdeals.FinerAdmissibleCovers
import Foliation.Compat.Algebra.ValuativeBlowupProperties

universe u

open Desingularization.LogRegularModels Foliation.Compat.Torification

namespace Foliation.AllRanks.Global.InvariantIdeals

open InvariantIdeals

variable {k E : Type u} [Field k] [Field E] [Algebra k E]

theorem mem_intermediateField_map_symm_iff (ρ : E ≃ₐ[k] E) (L : IntermediateField k E) (z : E) :
    z ∈ L.map ρ.symm.toAlgHom ↔ ρ z ∈ L := by
  rw [IntermediateField.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨ρ z, h, by simp⟩

theorem mapsTo_fractionFieldIn_of_mapsTo (ρ : E ≃ₐ[k] E) (B : Subalgebra k E) (L : IntermediateField k E)
    (h : ∀ z ∈ B, ρ z ∈ L) : ∀ z ∈ fractionFieldIn B, ρ z ∈ L := by
  have hle : fractionFieldIn B ≤ L.map ρ.symm.toAlgHom := by
    unfold fractionFieldIn
    rw [IntermediateField.adjoin_le_iff]
    intro z hz
    exact (mem_intermediateField_map_symm_iff ρ L z).2 (h z hz)
  intro z hz
  exact (mem_intermediateField_map_symm_iff ρ L z).1 (hle hz)

theorem mapsTo_sup_of_mapsTo (ρ : E ≃ₐ[k] E) (L₁ L₂ L : IntermediateField k E) (h₁ : ∀ z ∈ L₁, ρ z ∈ L)
    (h₂ : ∀ z ∈ L₂, ρ z ∈ L) : ∀ z ∈ L₁ ⊔ L₂, ρ z ∈ L := by
  have hle : L₁ ⊔ L₂ ≤ L.map ρ.symm.toAlgHom :=
    sup_le (fun z hz => (mem_intermediateField_map_symm_iff ρ L z).2 (h₁ z hz)) (fun z hz => (mem_intermediateField_map_symm_iff ρ L z).2 (h₂ z hz))
  intro z hz
  exact (mem_intermediateField_map_symm_iff ρ L z).1 (hle hz)

theorem mapsTo_normalizationIn_of_mapsTo (ρ : E ≃ₐ[k] E) (B B' : Subalgebra k E) (L L' : IntermediateField k E)
    (hB : ∀ z ∈ B, ρ z ∈ B') (hL : ∀ z ∈ L, ρ z ∈ L') : ∀ z ∈ normalizationIn B L, ρ z ∈ normalizationIn B' L' := by
  intro z hz
  have hi := isIntegral_of_mem_normalizationIn hz
  have hl := mem_field_of_mem_normalizationIn hz
  refine Algebra.mem_inf.2 ⟨?_, hL z hl⟩
  show IsIntegral B' (ρ z)
  let f : B →+* B' :=
    { toFun := fun b => ⟨ρ b, hB b b.2⟩
      map_one' := Subtype.ext (map_one ρ)
      map_mul' := fun x y => Subtype.ext (map_mul ρ (x : E) (y : E))
      map_zero' := Subtype.ext (map_zero ρ)
      map_add' := fun x y => Subtype.ext (map_add ρ (x : E) (y : E)) }
  exact IsIntegral.map_of_comp_eq f (ρ : E →+* E) (by ext b; rfl) hi

theorem mapsTo_spanIn_of_mapsTo_of_fixes (ρ : E ≃ₐ[k] E) (B B' : Subalgebra k E) (I : Set E) (hB : ∀ z ∈ B, ρ z ∈ B')
    (hI : ∀ z ∈ I, ρ z = z) : ∀ z ∈ spanIn B I, ρ z ∈ spanIn B' I := by
  intro z hz
  change z ∈ Submodule.span B I at hz
  change ρ z ∈ Submodule.span B' I
  induction hz using Submodule.span_induction with
  | mem y hy => rw [hI y hy]; exact Submodule.subset_span hy
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu hv => rw [map_add]; exact Submodule.add_mem _ hu hv
  | smul c y _ hy =>
    have e : ρ (c • y) = (⟨ρ c, hB c c.2⟩ : B') • ρ y := by
      show ρ ((c : E) * y) = ρ (c : E) * ρ y
      exact map_mul ρ _ _
    rw [e]
    exact Submodule.smul_mem _ _ hy

theorem isValuationSubalgebra_comap_algEquiv (ρ : E ≃ₐ[k] E) (O : Subalgebra k E) (hO : Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra O) :
    Desingularization.SemistableReduction.BirationalAlgebra.IsValuationSubalgebra (O.comap ρ.toAlgHom) := by
  intro z
  rcases hO (ρ z) with h | h
  · left
    exact h
  · right
    show ρ z⁻¹ ∈ O
    rw [map_inv₀]
    exact h

theorem algEquiv_fractionFieldIn_apply_of_mem (A : Subalgebra k E) (σ : E ≃ₐ[fractionFieldIn A] E) {a : E} (ha : a ∈ fractionFieldIn A) : σ a = a :=
  σ.commutes ⟨a, ha⟩

end Foliation.AllRanks.Global.InvariantIdeals

namespace Foliation.AllRanks.Global.InvariantIdeals

open InvariantIdeals

theorem integralClosure_stable_of_etale_jointlySurjective : IntegralClosureStableDescent.{u} := by
  intro k E _ _ _ _ _ _ K hK F A A₁ P hA hKA hPA hP0 hgood c hcA hcos ι A' hA' hcov hstab
  classical
  intro θ hθ x hxA₁ hxi
  have hIcl := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.integralClosureAxioms k
  have hbase := Desingularization.SemistableReduction.BirationalAlgebra.ChartProperties.subalgebraSpectrumProperties k
  have hAA₁ : A ≤ A₁ := base_le_of_isAdmissibleCover hgood.1
  have hPA₁ : P ⊆ A₁ := fun z hz => hAA₁ (hPA hz)
  have hfixA : ∀ (ρ : E ≃ₐ[fractionFieldIn A] E) (a : E), a ∈ A → ρ a = a :=
    fun ρ a ha => algEquiv_fractionFieldIn_apply_of_mem A ρ (mem_fractionFieldIn_of_mem A ha)
  have halg : ∀ z : E, IsAlgebraic (fractionFieldIn A) z := fun z => (isIntegral_of_isAlgebraic_of_le K (fractionFieldIn A) hK hKA z).isAlgebraic
  rw [hIcl.val]
  intro O hO hA₁O
  let V := subalgebraValuationSubring O hO
  let jAV : A →+* V :=
    { toFun := fun a => ⟨a, hA₁O (hAA₁ a.2)⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let p : Ideal A := (IsLocalRing.maximalIdeal V).comap jAV
  haveI : p.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨b, q, hq, hqx⟩ := hcov p inferInstance
  obtain ⟨hAb, hEt⟩ := (hA' b).1
  haveI : IsIntegrallyClosed (A' b) := (hA' b).2
  have hflat : (letI : Algebra A (A' b) := (Subalgebra.inclusion hAb).toRingHom.toAlgebra; Module.Flat A (A' b)) := by
    letI : Algebra A (A' b) := (Subalgebra.inclusion hAb).toRingHom.toAlgebra
    haveI : Algebra.Etale A (A' b) := hEt
    infer_instance
  have hqp : ∀ a : A, (a : E) ∈ V.nonunits ↔ (⟨a, hAb a.2⟩ : A' b) ∈ q := by
    intro a
    rw [ValuationSubring.mem_nonunits_iff]
    have h2 : a ∈ p ↔ V.valuation (a : E) < 1 := by
      show jAV a ∈ IsLocalRing.maximalIdeal V ↔ _
      rw [ValuationSubring.valuation_lt_one_iff]
      rfl
    rw [← h2, hqx a]
    exact ⟨fun h => h (hAb a.2), fun h _ => h⟩
  obtain ⟨σ, hσ⟩ := exists_algEquiv_map_le_valuationSubring A (A' b) hAb hflat halg V (fun a ha => hA₁O (hAA₁ ha)) q hq hqp

  let τ : E ≃ₐ[fractionFieldIn A] E := σ.symm
  let σk : E ≃ₐ[k] E := σ.restrictScalars k
  let τk : E ≃ₐ[k] E := τ.restrictScalars k
  let S' : Subalgebra k E := (A' b).map σk.toAlgHom
  let C' : Subalgebra k E := normalizationIn S' (fractionFieldIn S' ⊔ fractionFieldIn A₁)
  let Cτ : Subalgebra k E := normalizationIn (A' b) (fractionFieldIn (A' b) ⊔ (fractionFieldIn A₁).map (τ.toAlgHom.restrictScalars k))
  have hστ : ∀ z, σ (τ z) = z := fun z => σ.apply_symm_apply z
  have hτσ : ∀ z, τ (σ z) = z := fun z => σ.symm_apply_apply z

  have hS'A : A ≤ S' := fun a ha => Subalgebra.mem_map.2 ⟨a, hAb ha, hfixA σ a ha⟩
  have hS'O : S' ≤ O := by
    intro z hz
    obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hz
    exact hσ y hy
  have hEO : IsEtaleOver A S' := by
    let e0 : A' b ≃ₐ[k] S' := Subalgebra.equivMapOfInjective (A' b) σk.toAlgHom σk.injective
    letI iAb : Algebra A (A' b) := (Subalgebra.inclusion hAb).toRingHom.toAlgebra
    letI iAS' : Algebra A S' := (Subalgebra.inclusion hS'A).toRingHom.toAlgebra
    haveI : Algebra.Etale A (A' b) := hEt
    let e : A' b ≃ₐ[A] S' := AlgEquiv.ofRingEquiv (f := e0.toRingEquiv) (fun a => Subtype.ext (hfixA σ a a.2))
    exact ⟨hS'A, Algebra.Etale.of_equiv e⟩
  have hic : IsIntegrallyClosed S' :=
    IsIntegrallyClosed.of_equiv (Subalgebra.equivMapOfInjective (A' b) σk.toAlgHom σk.injective).toRingEquiv
  obtain ⟨hEt1, -, -⟩ := etaleBaseChangeGoodCover_unfolded k E K hK F A A₁ P hA hKA hPA hP0 hgood S' hEO hic
  have hA₁C' : A₁ ≤ C' := by
    obtain ⟨h, -⟩ := hEt1
    exact h
  have hθC' : θ ∈ foliationLogDerivationExtensions K F C' P := foliationLogDerivationExtensions_subset_of_isEtaleOver K F A₁ C' P hPA₁ hEt1 θ hθ
  have hθ' : conjDerivation τk θ ∈ foliationLogDerivationExtensions K F (C'.map τk.toAlgHom) P :=
    conjDerivation_mem_foliationLogDerivationExtensions_of_fixes K F τk (fun a ha => algEquiv_fractionFieldIn_apply_of_mem A τ (hKA ha)) C' P (fun z hz => hfixA τ z (hPA hz)) θ hθC'

  have T1 : ∀ z ∈ C', τ z ∈ Cτ := by
    refine mapsTo_normalizationIn_of_mapsTo τk S' (A' b) (fractionFieldIn S' ⊔ fractionFieldIn A₁)
      (fractionFieldIn (A' b) ⊔ (fractionFieldIn A₁).map (τ.toAlgHom.restrictScalars k)) ?_ ?_
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hz
      show τ (σ y) ∈ A' b
      rw [hτσ]
      exact hy
    · refine mapsTo_sup_of_mapsTo τk _ _ _ ?_ ?_
      · refine mapsTo_fractionFieldIn_of_mapsTo τk S' _ (fun z hz => ?_)
        obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hz
        show τ (σ y) ∈ _
        rw [hτσ]
        exact (le_sup_left : fractionFieldIn (A' b) ≤ _) (mem_fractionFieldIn_of_mem (A' b) hy)
      · refine mapsTo_fractionFieldIn_of_mapsTo τk A₁ _ (fun z hz => ?_)
        exact (le_sup_right : (fractionFieldIn A₁).map (τ.toAlgHom.restrictScalars k) ≤ _)
          ((IntermediateField.mem_map _).2 ⟨z, mem_fractionFieldIn_of_mem A₁ hz, rfl⟩)
  have T2 : ∀ z ∈ Cτ, σ z ∈ C' := by
    refine mapsTo_normalizationIn_of_mapsTo σk (A' b) S' (fractionFieldIn (A' b) ⊔ (fractionFieldIn A₁).map (τ.toAlgHom.restrictScalars k))
      (fractionFieldIn S' ⊔ fractionFieldIn A₁) (fun z hz => Subalgebra.mem_map.2 ⟨z, hz, rfl⟩) ?_
    refine mapsTo_sup_of_mapsTo σk _ _ _ ?_ ?_
    · refine mapsTo_fractionFieldIn_of_mapsTo σk (A' b) _ (fun z hz => ?_)
      exact (le_sup_left : fractionFieldIn S' ≤ _) (mem_fractionFieldIn_of_mem S' (Subalgebra.mem_map.2 ⟨z, hz, rfl⟩))
    · intro z hz
      obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map _).1 hz
      show σ (τ y) ∈ _
      rw [hστ]
      exact (le_sup_right : fractionFieldIn A₁ ≤ _) hy
  have hCeq : C'.map τk.toAlgHom = Cτ := by
    ext z
    constructor
    · intro hz
      obtain ⟨y, hy, rfl⟩ := Subalgebra.mem_map.1 hz
      exact T1 y hy
    · intro hz
      refine Subalgebra.mem_map.2 ⟨σ z, T2 z hz, ?_⟩
      show τ (σ z) = z
      exact hτσ z
  rw [hCeq] at hθ'

  have hC'O : C' ≤ O := by
    intro z hz
    have hint : IsIntegral O z := isIntegral_mono_subalgebra hS'O (isIntegral_of_mem_normalizationIn hz)
    exact (hbase.val hO).2.1 z hint
  have hx' : τ x ∈ Cτ := T1 x (hA₁C' hxA₁)
  have hxi' : τ x ∈ Desingularization.LogRegularModels.integralClosureIdeal Cτ c := by
    rw [hIcl.val]
    intro O' hO' hCτO'
    have hA₁O'' : A₁ ≤ O'.comap τk.toAlgHom := fun z hz => hCτO' (T1 z (hA₁C' hz))
    have h1 := (hIcl.val.1 hxi) (O'.comap τk.toAlgHom) (isValuationSubalgebra_comap_algEquiv τk O' hO') hA₁O''
    exact mapsTo_spanIn_of_mapsTo_of_fixes τk (O'.comap τk.toAlgHom) O' c (fun z hz => hz) (fun z hz => hfixA τ z (hcA hz)) x h1
  have hy := hstab b τ (conjDerivation τk θ) hθ' (τ x) hx' hxi'
  have e : conjDerivation τk θ (τ x) = τ (θ x) := by
    rw [conjDerivation_apply]
    show τk (θ (τk.symm (τk x))) = τk (θ x)
    rw [AlgEquiv.symm_apply_apply]
  rw [e] at hy
  have hCτO' : Cτ ≤ O.comap σk.toAlgHom := fun z hz => hC'O (T2 z hz)
  have h2 := (hIcl.val.1 hy) (O.comap σk.toAlgHom) (isValuationSubalgebra_comap_algEquiv σk O hO) hCτO'
  have h3 := mapsTo_spanIn_of_mapsTo_of_fixes σk (O.comap σk.toAlgHom) O c (fun z hz => hz) (fun z hz => hfixA σ z (hcA hz)) _ h2
  have e2 : σk (τ (θ x)) = θ x := hστ (θ x)
  rw [e2] at h3
  exact h3

end Foliation.AllRanks.Global.InvariantIdeals
