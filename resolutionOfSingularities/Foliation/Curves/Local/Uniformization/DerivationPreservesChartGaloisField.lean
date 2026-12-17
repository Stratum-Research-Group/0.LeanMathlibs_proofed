import Foliation.Curves.Local.Uniformization.LocalUniformizationInputs

universe u

namespace Foliation.Curves.Local.Uniformization

open Derivations Uniformization Polynomial

theorem derivation_aeval_sub_derivative_mem {k E A : Type*} [CommRing k] [Field E] [Field A] [Algebra k A]
    [Algebra E A] (D : Derivation k A A) (TA : IntermediateField E A) {z : A} (hz : z ∈ TA)
    (hD : ∀ c : E, D (algebraMap E A c) ∈ TA) (p : E[X]) :
    D (aeval z p) - aeval z (derivative p) * D z ∈ TA := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have : D (aeval z (p + q)) - aeval z (derivative (p + q)) * D z =
        (D (aeval z p) - aeval z (derivative p) * D z) +
          (D (aeval z q) - aeval z (derivative q) * D z) := by
      simp only [_root_.map_add]; ring
    rw [this]; exact add_mem hp hq
  | monomial n c =>
    have : D (aeval z (monomial n c)) - aeval z (derivative (monomial n c)) * D z =
        z ^ n * D (algebraMap E A c) := by
      rw [aeval_monomial, derivative_monomial, aeval_monomial, D.leibniz, D.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul, _root_.map_mul, _root_.map_natCast]
      rcases n with _ | n
      · simp
      · simp only [Nat.cast_succ, Nat.add_sub_cancel]; ring
    rw [this]; exact mul_mem (pow_mem hz n) (hD c)

theorem forallDerivationMapsToChartGaloisField : ForallDerivationMapsToChartGaloisField.{u} := by
  intro k Ω _ _ _ _ K F T K₀ _ _ ι D₀ ν₀ c G D γ Φ₀ h5
  classical
  have : CharZero k := h5.isStandardFramedSetup.1.1
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨hfin, -, -⟩ := finiteDimensional_isGalois_chartGaloisField h5.isStandardFramedSetup h5.valueGroupAndRankBounds h5.descentConditions

  have hDK : ∀ a : algClosureInCompletion K, (a : Ω) ∈ K → ((D a : algClosureInCompletion K) : Ω) ∈ K := by
    intro a ha
    obtain ⟨b, hb⟩ := h5.embedding_surj _ ha
    have h := h5.derivation_comp_embedding b
    unfold derivationToFun at h
    rw [dif_pos (by rw [hb]; exact a.2)] at h
    have : (⟨ι b, by rw [hb]; exact a.2⟩ : algClosureInCompletion K) = a := Subtype.ext hb
    rw [this] at h
    rw [h]; exact h5.embedding_mem _

  have hint : ∀ z : chartGaloisField c, IsIntegral K (z : Ω) := fun z =>
    (Algebra.IsIntegral.isIntegral z).map (chartGaloisField c).val
  have hKa : ∀ z : chartGaloisField c, (z : Ω) ∈ algClosureInCompletion K := fun z => (mem_relAlgClosure_iff K _).2 (hint z)

  let A := algClosureInCompletion K
  let incl : K →+* A := (IntermediateField.inclusion (fun x hx => (mem_relAlgClosure_iff K x).2
    (isIntegral_algebraMap (x := (⟨x, hx⟩ : K)))) : K →ₐ[k] A).toRingHom
  let _ : Algebra K A := incl.toAlgebra
  let valK : A →ₐ[K] Ω := { (A.val : A →+* Ω) with commutes' := fun _ => rfl }
  let TA : IntermediateField K A :=
    { carrier := {a | (a : Ω) ∈ chartGaloisField c}
      mul_mem' := fun ha hb => by
        simp only [Set.mem_ofPred_eq, IntermediateField.coe_mul] at *; exact mul_mem ha hb
      add_mem' := fun ha hb => by
        simp only [Set.mem_ofPred_eq, IntermediateField.coe_add] at *; exact add_mem ha hb
      algebraMap_mem' := fun x => (chartGaloisField c).algebraMap_mem x
      inv_mem' := fun a ha => by
        simp only [Set.mem_ofPred_eq, IntermediateField.coe_inv] at *; exact inv_mem ha }
  have hmemD : ∀ z : chartGaloisField c, derivationToFun D (z : Ω) ∈ chartGaloisField c := by
    intro z
    let z' : A := ⟨z, hKa z⟩
    have hz' : z' ∈ TA := z.2
    have hintz : IsIntegral K z' := (isIntegral_algHom_iff valK A.val.toRingHom.injective).1 (hint z)
    have hsep : IsSeparable K z' := PerfectField.separable_of_irreducible (minpoly.irreducible hintz)
    have hD' : ∀ x : K, D (algebraMap K A x) ∈ TA := fun x =>
      mem_chartGaloisField_of_mem c (hDK _ x.2)
    have h := derivation_aeval_sub_derivative_mem D TA hz' hD' (minpoly K z')
    rw [minpoly.aeval, _root_.map_zero, zero_sub] at h
    have hne : aeval z' (derivative (minpoly K z')) ≠ 0 :=
      hsep.aeval_derivative_ne_zero (minpoly.aeval K z')
    have hmem1 : aeval z' (derivative (minpoly K z')) ∈ TA :=
      (Algebra.adjoin_le (Set.singleton_subset_iff.2 hz') :
        Algebra.adjoin K {z'} ≤ TA.toSubalgebra) (Polynomial.aeval_mem_adjoin_singleton K z')
    have h2 : D z' = -(-(aeval z' (derivative (minpoly K z')) * D z')) *
        (aeval z' (derivative (minpoly K z')))⁻¹ := by
      field_simp
    have h3 : D z' ∈ TA := by
      rw [h2]; exact mul_mem (neg_mem h) (inv_mem hmem1)
    unfold derivationToFun
    rw [dif_pos (hKa z)]
    exact h3
  have hc : ∀ z : chartGaloisField c, derivationToFun D (z : Ω) = ((D ⟨z, hKa z⟩ : algClosureInCompletion K) : Ω) := fun z => by
    unfold derivationToFun; rw [dif_pos (hKa z)]
  refine ⟨
    { toFun := fun z => ⟨derivationToFun D (z : Ω), hmemD z⟩
      map_add' := fun a b => by
        apply Subtype.ext
        show derivationToFun D ((a + b : chartGaloisField c) : Ω) = derivationToFun D (a : Ω) + derivationToFun D (b : Ω)
        have e : (⟨((a + b : chartGaloisField c) : Ω), hKa (a + b)⟩ : algClosureInCompletion K) = ⟨a, hKa a⟩ + ⟨b, hKa b⟩ := rfl
        rw [hc, hc, hc, e, _root_.map_add]; rfl
      map_smul' := fun r a => by
        apply Subtype.ext
        show derivationToFun D ((r • a : chartGaloisField c) : Ω) = r • derivationToFun D (a : Ω)
        have e : (⟨((r • a : chartGaloisField c) : Ω), hKa (r • a)⟩ : algClosureInCompletion K) = r • ⟨a, hKa a⟩ := rfl
        rw [hc, hc, e, D.map_smul]; rfl
      map_one_eq_zero' := by
        apply Subtype.ext
        show derivationToFun D ((1 : chartGaloisField c) : Ω) = 0
        have e : (⟨((1 : chartGaloisField c) : Ω), hKa 1⟩ : algClosureInCompletion K) = 1 := rfl
        rw [hc, e, D.map_one_eq_zero]; rfl
      leibniz' := fun a b => by
        apply Subtype.ext
        show derivationToFun D ((a * b : chartGaloisField c) : Ω) = (a : Ω) * derivationToFun D (b : Ω) + (b : Ω) * derivationToFun D (a : Ω)
        have e : (⟨((a * b : chartGaloisField c) : Ω), hKa (a * b)⟩ : algClosureInCompletion K) = ⟨a, hKa a⟩ * ⟨b, hKa b⟩ := rfl
        rw [hc, hc, hc, e, D.leibniz]; rfl }, fun z => rfl⟩

end Foliation.Curves.Local.Uniformization
