import Desingularization.SemistableReduction.ChartsOfValuations.MonicStandardPresentation
import Desingularization.SemistableReduction.ChartsOfValuations.ValuationIndependence
open IntermediateField Polynomial
open scoped NNReal Pointwise

universe u
namespace Desingularization.SemistableReduction.Charts.StandardCoordinates
open Desingularization.SemistableReduction.LocalMonomialization

variable {k : Type u} [Field k] {Ω : Type u} [Field Ω] [Algebra k Ω]

theorem eval_derivative_mul_mem_adjoin_of_isIntegral {σ : Type} {t : σ → Ω} (hind : AlgebraicIndependent k t) {θ : Ω}
    {G : (MvPolynomial σ k)[X]} (hGm : G.Monic) (hGirr : Irreducible G)
    (hG0 : (G.map (MvPolynomial.aeval t).toRingHom).eval θ = 0)
    (hG1 : (derivative (G.map (MvPolynomial.aeval t).toRingHom)).eval θ ≠ 0) {z : Ω}
    (hzK : z ∈ IntermediateField.adjoin k (insert θ (Set.range t)))
    (hz : IsIntegral (Algebra.adjoin k (Set.range t)) z) :
    (derivative (G.map (MvPolynomial.aeval t).toRingHom)).eval θ * z ∈
      Algebra.adjoin k (insert θ (Set.range t)) := by
  classical
  set P := Algebra.adjoin k (Set.range t) with hPdef
  set F0 := IntermediateField.adjoin k (Set.range t) with hF0def
  have hPF : ∀ a ∈ P, a ∈ F0 := fun a ha => (IntermediateField.algebra_adjoin_le_adjoin k _) ha
  let iPF : P →+* F0 :=
    { toFun := fun a => ⟨a.1, hPF a.1 a.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  let _ : Algebra P F0 := iPF.toAlgebra
  have hinj : Function.Injective (algebraMap P F0) := fun a b h =>
    Subtype.ext (congrArg (fun x : F0 => (x : Ω)) h)
  have : FaithfulSMul P F0 := (faithfulSMul_iff_algebraMap_injective P F0).mpr hinj
  have : IsFractionRing P F0 := IsFractionRing.of_field _ _ (fun z => by
    have hz2 : (z : Ω) ∈ IntermediateField.adjoin k (P : Set Ω) := by
      rw [hPdef, IntegerSubalgebra.intermediateFieldAdjoin_algebraAdjoin]; exact z.2
    rw [IntegerSubalgebra.mem_adjoin_iff_exists_div] at hz2
    obtain ⟨g, hg, h, hh, e⟩ := hz2
    exact ⟨⟨g, hg⟩, ⟨h, hh⟩, Subtype.ext (by rw [e]; rfl)⟩)
  have : IsIntegrallyClosed P := IsIntegrallyClosed.of_equiv hind.aevalEquiv.toRingEquiv
  set L := IntermediateField.adjoin F0 {θ} with hLdef
  let _ : Algebra P L := ((algebraMap F0 L).comp (algebraMap P F0)).toAlgebra
  have : IsScalarTower P F0 L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let τ : σ → P := fun i => ⟨t i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  set Gp : P[X] := G.map (MvPolynomial.aeval (R := k) τ).toRingHom with hGpdef
  have hGpm : Gp.Monic := hGm.map _
  have hGpirr : Irreducible Gp := by
    have he : (MvPolynomial.aeval (R := k) τ).toRingHom = hind.aevalEquiv.toRingEquiv.toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro a; simp
      · intro i; apply Subtype.ext; simp [τ, AlgebraicIndependent.aevalEquiv]
    rw [hGpdef, he]
    show Irreducible (Polynomial.mapEquiv hind.aevalEquiv.toRingEquiv G)
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv hind.aevalEquiv.toRingEquiv).toMulEquiv).mpr hGirr
  set Gk : F0[X] := Gp.map (algebraMap P F0) with hGkdef
  have hcompk : (algebraMap F0 Ω).comp ((algebraMap P F0).comp (MvPolynomial.aeval (R := k) τ).toRingHom) =
      (MvPolynomial.aeval t).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      show ((MvPolynomial.aeval (R := k) τ (MvPolynomial.C a) : P) : Ω) = _
      simp
    · intro i
      show ((MvPolynomial.aeval (R := k) τ (MvPolynomial.X i) : P) : Ω) = _
      simp [τ]
  have hevk : ∀ Q : (MvPolynomial σ k)[X],
      aeval θ ((Q.map (MvPolynomial.aeval (R := k) τ).toRingHom).map (algebraMap P F0)) =
        (Q.map (MvPolynomial.aeval t).toRingHom).eval θ := fun Q => by
    rw [Polynomial.map_map, aeval_def, eval₂_map, hcompk, eval_map]
  have hGk0 : aeval θ Gk = 0 := by rw [hGkdef, hGpdef, hevk]; exact hG0
  have hGk1 : aeval θ (derivative Gk) ≠ 0 := by
    rw [hGkdef, hGpdef, derivative_map, derivative_map, hevk, ← derivative_map]; exact hG1
  have hsep : IsSeparable F0 θ := ResidueAndValueIndependence.isSeparable_of_aeval_derivative_ne_zero Gk θ hGk0 hGk1
  have hθF : IsIntegral F0 θ := hsep.isIntegral
  have : FiniteDimensional F0 L := IntermediateField.adjoin.finiteDimensional hθF
  have : Algebra.IsSeparable F0 L :=
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable F0 Ω).mpr hsep
  set θ' : L := IntermediateField.AdjoinSimple.gen F0 θ
  have hx : Algebra.adjoin F0 {θ'} = ⊤ := by
    have h := (IntermediateField.adjoin.powerBasis hθF).adjoin_gen_eq_top
    rwa [IntermediateField.adjoin.powerBasis_gen] at h
  have hevL : ∀ q : F0[X], ((aeval θ' q : L) : Ω) = aeval θ q := fun q =>
    (aeval_algHom_apply L.val θ' q).symm
  have hGk0' : aeval θ' Gk = 0 := Subtype.ext (by rw [hevL, hGk0]; rfl)
  have hAx : IsIntegral P θ' := ⟨Gp, hGpm, by
    rw [← aeval_def, ← aeval_map_algebraMap F0]; exact hGk0'⟩
  have hmin : Gk = minpoly F0 θ' :=
    minpoly.eq_of_irreducible_of_monic
      ((Monic.irreducible_iff_irreducible_map_fraction_map hGpm).mp hGpirr) hGk0' (hGpm.map _)
  have hdual := traceForm_dualSubmodule_adjoin P F0 hx hAx
  have hzL : z ∈ L := by
    have e : insert θ (Set.range t) = Set.range t ∪ {θ} := by rw [Set.insert_eq, Set.union_comm]
    rw [e, ← IntermediateField.adjoin_adjoin_left] at hzK
    exact hzK
  set zL : L := ⟨z, hzL⟩
  let φ : L →ₐ[P] Ω := { L.val.toRingHom with commutes' := fun a => rfl }
  have hzint : IsIntegral P zL := (isIntegral_algHom_iff φ Subtype.val_injective).mp hz
  have hmemd : zL ∈ (Algebra.traceForm F0 L).dualSubmodule
      (Subalgebra.toSubmodule (Algebra.adjoin P {θ'})) := by
    rw [LinearMap.BilinForm.mem_dualSubmodule]
    intro y hy
    rw [Algebra.traceForm_apply, Submodule.mem_one]
    have hyint : IsIntegral P y :=
      IsIntegral.of_mem_of_fg _ hAx.fg_adjoin_singleton y hy
    exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace (hzint.mul hyint))
  have : SMulCommClass L P L := ⟨fun a b c => by simp only [smul_eq_mul, Algebra.smul_def]; ring⟩
  rw [hdual, Submodule.mem_smul_pointwise_iff_exists] at hmemd
  obtain ⟨b, hb, hbz⟩ := hmemd
  set d := aeval θ' (derivative (minpoly F0 θ'))
  have hd : (d : Ω) = (derivative (G.map (MvPolynomial.aeval t).toRingHom)).eval θ := by
    rw [show d = aeval θ' (derivative Gk) by rw [hmin], hevL, hGkdef, hGpdef, derivative_map,
      derivative_map, hevk, ← derivative_map]
  have hd0 : d ≠ 0 := fun h => hG1 (by rw [← hd, h]; rfl)
  have hbd : b = d * zL := by
    rw [← hbz, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hd0, one_mul]
  have hbB : ∀ b' : L, b' ∈ Algebra.adjoin P {θ'} →
      (b' : Ω) ∈ Algebra.adjoin k (insert θ (Set.range t)) := by
    intro b' hb'
    induction hb' using Algebra.adjoin_induction with
    | mem a ha =>
      rw [Set.mem_singleton_iff.mp ha]; exact Algebra.subset_adjoin (Set.mem_insert _ _)
    | algebraMap a => exact Algebra.adjoin_mono (Set.subset_insert _ _) a.2
    | add a b _ _ ha hb => exact add_mem ha hb
    | mul a b _ _ ha hb => exact mul_mem ha hb
  have h := hbB b hb
  rw [hbd] at h
  rw [← hd]
  exact h

end Desingularization.SemistableReduction.Charts.StandardCoordinates
