import Desingularization.SemistableReduction.ValuedFields.AdditiveCurves.NormBounds
namespace Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton

variable {E P : Type*} [Field E] [Field P] [IsAlgClosed P] [Algebra E P]

theorem exists_extension_of_isAlgebraic (τ : algebraicClosure E P ≃ₐ[E] algebraicClosure E P) :
    ∃ g : P ≃ₐ[E] P, ∀ a : algebraicClosure E P, g a = τ a := by
  let A := algebraicClosure E P
  haveI : IsAlgClosed A := IsAlgClosure.isAlgClosed E
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis A P
  let R := Algebra.adjoin A (Set.range ((↑) : s → P))
  haveI : IsAlgClosure R P := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let e : R ≃+* R := hs.1.aevalEquiv.symm.toRingEquiv.trans
    ((MvPolynomial.mapEquiv s τ.toRingEquiv).trans hs.1.aevalEquiv.toRingEquiv)
  let g0 : P ≃+* P := IsAlgClosure.equivOfEquiv P P e
  have hg0 : ∀ a : A, g0 a = τ a := by
    intro a
    have h1 : ∀ b : A, (b : P) = algebraMap R P (hs.1.aevalEquiv (MvPolynomial.C b)) := by
      intro b
      rw [AlgebraicIndependent.algebraMap_aevalEquiv, MvPolynomial.aeval_C]; rfl
    rw [h1 a, IsAlgClosure.equivOfEquiv_algebraMap, h1 (τ a)]
    have he : e (hs.1.aevalEquiv (MvPolynomial.C a)) =
        hs.1.aevalEquiv (MvPolynomial.C (τ a)) := by
      show hs.1.aevalEquiv (MvPolynomial.mapEquiv s τ.toRingEquiv
        (hs.1.aevalEquiv.symm (hs.1.aevalEquiv (MvPolynomial.C a)))) = _
      rw [AlgEquiv.symm_apply_apply]
      simp [MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
    rw [he]
  refine ⟨{ g0 with commutes' := ?_ }, hg0⟩
  intro c
  have h := hg0 (algebraMap E A c)
  rw [τ.commutes] at h
  exact h

theorem exists_extension (H : IntermediateField E P) [Algebra.IsAlgebraic E H] (σ : H →ₐ[E] P) :
    ∃ g : P ≃ₐ[E] P, ∀ x : H, g x = σ x := by
  let A := algebraicClosure E P
  have hHA : H ≤ A := fun x hx =>
    mem_algebraicClosure_iff.2
      ((Algebra.IsAlgebraic.isAlgebraic (⟨x, hx⟩ : H)).algHom (IsScalarTower.toAlgHom E H P))
  let f : IntermediateField.restrict hHA →ₐ[E] P :=
    σ.comp (IntermediateField.restrictAlgEquiv hHA).symm.toAlgHom
  obtain ⟨φ, hφ⟩ := IntermediateField.exists_algHom_of_splits (K := P)
    (L := IntermediateField.restrict hHA)
    (fun s => ⟨(Algebra.IsAlgebraic.isAlgebraic s).isIntegral, IsAlgClosed.splits _⟩) f
  let φ' : A →ₐ[E] A := φ.codRestrict A.toSubalgebra
    (fun a => mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic a).algHom φ))
  let τ := AlgEquiv.ofBijective φ' (Algebra.IsAlgebraic.algHom_bijective φ')
  obtain ⟨g, hg⟩ := exists_extension_of_isAlgebraic τ
  refine ⟨g, fun x => ?_⟩
  have hx : (x : P) = ((⟨x, hHA x.2⟩ : A) : P) := rfl
  rw [hx, hg]
  show φ ⟨x, hHA x.2⟩ = σ x
  have hm : (⟨x, hHA x.2⟩ : A) ∈ IntermediateField.restrict hHA :=
    (IntermediateField.mem_restrict hHA _).2 x.2
  have h2 := congrArg (fun F => F ⟨⟨x, hHA x.2⟩, hm⟩) hφ
  simp only [AlgHom.comp_apply] at h2
  rw [show (⟨x, hHA x.2⟩ : A) = (IntermediateField.restrict hHA).val ⟨⟨x, hHA x.2⟩, hm⟩ from rfl,
    h2]
  simp only [f, AlgHom.comp_apply]
  congr 1
  apply (IntermediateField.restrictAlgEquiv hHA).injective
  simp
  apply Subtype.ext; apply Subtype.ext; rfl

end Desingularization.SemistableReduction.RegularModels.AdditiveCurves.EtaleNewton
