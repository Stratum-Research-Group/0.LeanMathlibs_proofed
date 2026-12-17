import Foliation.AllRanks.Local.IndEtale.StandardFacts

universe u v

namespace Foliation.AllRanks.Local.IndEtale

set_option linter.style.haveILetI false
set_option linter.unusedSimpArgs false

theorem exists_algEquiv_comp_eq_of_normal {k E Ω : Type*} [Field k] [Field E] [Field Ω] [Algebra k E] [Normal k E]
    (ι₁ ι₂ : E →+* Ω) (h : ι₁.comp (algebraMap k E) = ι₂.comp (algebraMap k E)) :
    ∃ τ : E ≃ₐ[k] E, ∀ e, ι₁ (τ e) = ι₂ e := by
  letI : Algebra k Ω := (ι₁.comp (algebraMap k E)).toAlgebra
  let ι₁A : E →ₐ[k] Ω := { ι₁ with commutes' := fun r => rfl }
  let ι₂A : E →ₐ[k] Ω := { ι₂ with commutes' := fun r => (RingHom.congr_fun h r).symm }
  let F := ι₁A.fieldRange
  let e₁ : E ≃ₐ[k] F := AlgEquiv.ofInjectiveField ι₁A
  haveI : Normal k F := Normal.of_algEquiv e₁
  let f : F →ₐ[k] Ω := ι₂A.comp e₁.symm.toAlgHom
  have hfr : f.fieldRange = F := AlgHom.fieldRange_of_normal f
  have hmem : ∀ e : E, ι₂A e ∈ F.toSubalgebra := by
    intro e
    have h1 : ι₂A e ∈ f.fieldRange := ⟨e₁ e, by simp [f]⟩
    rw [hfr] at h1; exact h1
  let τ₀ : E →ₐ[k] E := e₁.symm.toAlgHom.comp (ι₂A.codRestrict F.toSubalgebra hmem)
  have h2 : ∀ z : E, ι₁ z = ((e₁ z : F) : Ω) := fun z => rfl
  have hτ₀ : ∀ e, ι₁ (τ₀ e) = ι₂ e := by
    intro e
    rw [h2]
    show ((e₁ (e₁.symm ((ι₂A.codRestrict F.toSubalgebra hmem) e)) : F) : Ω) = ι₂ e
    erw [AlgEquiv.apply_symm_apply]
    rfl
  exact ⟨AlgEquiv.ofBijective τ₀ (Algebra.IsAlgebraic.algHom_bijective τ₀), hτ₀⟩

set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 100000 in
theorem embeddingsOfIntegralClosureConjugate : EmbeddingsOfIntegralClosureConjugate.{u, v} := by
  intro B K L _ _ _ _ _ _ _ _ _ _ _ _ _ Ω _ φ₁ φ₂ hφ
  classical
  let B' := integralClosure B L
  haveI : IsFractionRing B' L := integralClosure.isFractionRing_of_finite_extension K L
  let G := B' ≃ₐ[B] B'
  haveI : Finite G := Finite.of_equiv _ (galRestrict B K L B').toEquiv
  haveI : Algebra.IsInvariant B B' G := Algebra.isInvariant_of_isGalois' B K L B'
  let Q₁ : Ideal B' := RingHom.ker φ₁
  let Q₂ : Ideal B' := RingHom.ker φ₂
  haveI : Q₁.IsPrime := RingHom.ker_isPrime φ₁
  haveI : Q₂.IsPrime := RingHom.ker_isPrime φ₂
  have hunder : Q₁.under B = Q₂.under B := by
    ext b; simp only [Ideal.under, Ideal.mem_comap, Q₁, Q₂, RingHom.mem_ker]
    rw [show φ₁ ((algebraMap B B') b) = φ₂ ((algebraMap B B') b) from hφ b]
  obtain ⟨g, hg⟩ := Algebra.IsInvariant.exists_smul_of_under_eq B B' G Q₁ Q₂ hunder

  let ψ : B' →+* Ω := φ₁.comp (g⁻¹ : G).toRingEquiv.toRingHom
  have hψapp : ∀ x, ψ x = φ₁ ((g⁻¹ : G) x) := fun x => rfl
  have hψ : ∀ x, ψ x = 0 ↔ x ∈ Q₂ := by
    intro x
    rw [hg, Ideal.mem_pointwise_smul_iff_inv_smul_mem, hψapp, AlgEquiv.smul_def]
    rfl
  have hψB : ∀ b : B, ψ (algebraMap B B' b) = φ₂ (algebraMap B B' b) := by
    intro b; rw [hψapp, AlgEquiv.commutes]; exact hφ b

  let P : Ideal B := Q₂.under B
  haveI : Q₂.LiesOver P := ⟨rfl⟩
  let k := FractionRing (B ⧸ P)
  let E := FractionRing (B' ⧸ Q₂)
  letI := FractionRing.liftAlgebra (B ⧸ P) E
  haveI := FractionRing.isScalarTower_liftAlgebra (B ⧸ P) E
  haveI : Normal k E := Ideal.IsFractionRing.normal G P Q₂ k E
  have hsurj := IsFractionRing.stabilizerHom_surjective G P Q₂ k E

  let ψb : B' ⧸ Q₂ →+* Ω := Ideal.Quotient.lift Q₂ ψ (fun x hx => (hψ x).2 hx)
  let φb : B' ⧸ Q₂ →+* Ω := Ideal.Quotient.lift Q₂ φ₂ (fun x hx => hx)
  have hψb : Function.Injective ψb := by
    rw [injective_iff_map_eq_zero]; intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hψ x).1 hz)
  have hφb : Function.Injective φb := by
    rw [injective_iff_map_eq_zero]; intro z hz
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact Ideal.Quotient.eq_zero_iff_mem.2 hz
  let ι₁ : E →+* Ω := IsFractionRing.lift hψb
  let ι₂ : E →+* Ω := IsFractionRing.lift hφb
  have hι₁ : ∀ x : B', ι₁ (algebraMap (B' ⧸ Q₂) E (Ideal.Quotient.mk Q₂ x)) = ψ x := by
    intro x; simp only [ι₁, IsFractionRing.lift_algebraMap]; exact Ideal.Quotient.lift_mk _ _ _
  have hι₂ : ∀ x : B', ι₂ (algebraMap (B' ⧸ Q₂) E (Ideal.Quotient.mk Q₂ x)) = φ₂ x := by
    intro x; simp only [ι₂, IsFractionRing.lift_algebraMap]; exact Ideal.Quotient.lift_mk _ _ _

  have hagree : ι₁.comp (algebraMap k E) = ι₂.comp (algebraMap k E) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (B ⧸ P))
    apply Ideal.Quotient.ringHom_ext
    ext b
    simp only [RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply (B ⧸ P) (B' ⧸ Q₂) E,
      Ideal.Quotient.algebraMap_mk_of_liesOver, hι₁, hι₂, hψB]
  obtain ⟨τ, hτ₀⟩ := exists_algEquiv_comp_eq_of_normal (k := k) ι₁ ι₂ hagree
  obtain ⟨h, hh⟩ := hsurj τ
  have key : ∀ x : B', φ₂ x = φ₁ ((g⁻¹ * h.1) x) := by
    intro x
    have h2 : τ (algebraMap (B' ⧸ Q₂) E (Ideal.Quotient.mk Q₂ x)) =
        algebraMap (B' ⧸ Q₂) E (Ideal.Quotient.mk Q₂ (h.1 • x)) := by
      rw [← hh]; exact IsFractionRing.stabilizerHom_apply_apply_mk G P Q₂ k E h x
    rw [← hι₂, ← hτ₀, h2, hι₁, hψapp, AlgEquiv.smul_def, AlgEquiv.mul_apply]
  refine ⟨(galRestrict B K L B').symm (g⁻¹ * h.1), fun x y hxy => ?_⟩
  rw [key x]; congr 1
  apply Subtype.ext
  rw [hxy]
  have := algebraMap_galRestrict_apply B ((galRestrict B K L B').symm (g⁻¹ * h.1)) x
  rw [MulEquiv.apply_symm_apply] at this
  exact this

end Foliation.AllRanks.Local.IndEtale
