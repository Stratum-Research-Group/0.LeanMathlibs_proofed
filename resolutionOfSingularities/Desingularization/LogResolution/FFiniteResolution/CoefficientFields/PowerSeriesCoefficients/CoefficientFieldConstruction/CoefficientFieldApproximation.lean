import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CoefficientFieldConstruction.ResidueLift
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CoefficientFieldConstruction.CompletionFactorization
import Desingularization.LogResolution.UniformizationStates.AlgebraicIndependenceCriterion
import Desingularization.LogResolution.FFiniteResolution.CoefficientFields.PowerSeriesCoefficients.CoefficientFieldConstruction.ValuationClosure
open scoped NNReal IntermediateField
open Filter Topology

universe u
namespace Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.LogResolution.AlgClosedValuedFields.GaussNorm

variable {p : ℕ} [Fact p.Prime] {Ω : Type u} [Field Ω] [CharP Ω p] {w : Valuation Ω ℝ≥0}

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_coefficientField_approx_of_essFiniteType (hc : ThickLocalUniformization.IsCompleteValuation w) (κ : Subfield Ω) (L : IntermediateField κ Ω) (hL : Desingularization.IsRankOneFunctionFieldValuation κ (Desingularization.restrict w L))
    {θ : L →+* PowerSeries L} {ρ c : ℝ≥0} {A : Subalgebra κ L} {W : L}
    (hS : IsAlmostIterativeAtRadius (Desingularization.restrict w L) θ ρ A.toSubring c) (hDv : DividesUpToIndexZero (Desingularization.restrict w L) θ ρ A.toSubring W)
    (hm : ∃ c' : ℝ≥0, c' < 1 ∧ ∀ a : κ, a ≠ 0 → ∀ m, 0 < m → Desingularization.restrict w L (powerSeriesCoeff θ m (algebraMap κ L a)) * ρ ^ m ≤ c')
    (hO : letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv); HasBoundedPBasisDecomposition (p := p) (residueValuation (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv))) (hA : Algebra.EssFiniteType κ A) :
    ∃ (κ' : Subfield Ω) (ι : κ ≃+* κ') (ρ' : ℝ≥0) (l : IntermediateField κ' Ω),
      ρ' < 1 ∧ (∀ a : κ, w (((ι a : κ') : Ω) - a) ≤ ρ') ∧ IsTriviallyValued w κ' ∧ Algebra.EssFiniteType κ' l ∧
      (∀ (n : ℕ) (x : Fin n → l), AlgebraicIndependent κ' x → ∃ y : Option (Fin n) → L, AlgebraicIndependent κ y) ∧
      ThickLocalUniformization.InValuationClosure w (l : Set Ω) (L : Set Ω) ∧
      (∀ s ∈ A, IsConstantTermDominant (Desingularization.restrict w L) θ ρ s → ∃ t ∈ l, w (t - (s : Ω)) < w (s : Ω)) ∧
      (∀ g ∈ A, ∀ ε : ℝ≥0, 0 < ε → ∃ f ∈ (l ⊔ κ'⟮(W : Ω)⟯ : IntermediateField κ' Ω), w ((g : Ω) - f) < ε) ∧
      (letI := fieldQuotient (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv); ThickLocalUniformization.IsThick p (residueValuation (weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv)) → ThickLocalUniformization.IsThick p (Desingularization.restrict w l)) ∧
      ∃ (n : ℕ) (u : Fin n → l), ThickLocalUniformization.IsPBasis p u ∧ ∀ i, ((u i : l) : Ω) ∈ L := by
  classical
  haveI : CharP L p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 (Subtype.ext (by simp))
  set σ0 : L →+* Desingularization.LogResolution.Henselization.SpectralValuation.ValuationCompletion w := (toCompletion w).comp (algebraMap L Ω) with hσ0def
  have hσ0 : ∀ x, ‖σ0 x‖₊ = Desingularization.restrict w L x := fun x => nnnorm_toCompletion w (x : Ω)
  haveI : CharP (Desingularization.LogResolution.Henselization.SpectralValuation.ValuationCompletion w) p := charP_of_injective_ringHom (toCompletion w).injective p
  obtain ⟨ρ', t, jH, ht, O, closeLe, hU⟩ := exists_isResidueLift hS hDv σ0 hσ0 hO
  let h := weierstrassDivisionData_primeFieldAlgHom_of_dividesUpToIndexZero hS hDv
  letI := fieldQuotient h
  obtain ⟨jO, hjO⟩ := exists_ringHom_factor_toCompletion (H := subalgebraOfSubring p A.toSubring ⧸ residueZeroIdeal h) hc jH (fun y δ hδ => by
    obtain ⟨a, -, ha, -⟩ := O.seq y δ hδ
    exact ⟨((a : L) : Ω), ha⟩)
  let gκ : κ →+* subalgebraOfSubring p A.toSubring :=
    (algebraMap κ L).codRestrict (subalgebraOfSubring p A.toSubring) (fun a => A.algebraMap_mem a)
  let φ : κ →+* Ω := jO.comp ((Ideal.Quotient.mk (residueZeroIdeal h)).comp gκ)
  have hv1 : ∀ a : κ, a ≠ 0 → Desingularization.restrict w L (algebraMap κ L a) = 1 := hL.2.1
  have hidx : ∀ a : κ, a ≠ 0 → IsConstantTermDominant (Desingularization.restrict w L) θ ρ ((gκ a : subalgebraOfSubring p A.toSubring) : L) := by
    intro a ha
    obtain ⟨c', hc', hcm⟩ := hm
    refine ⟨fun h0 => ?_, fun m hm0 => ?_⟩
    · have := hv1 a ha; change Desingularization.restrict w L (algebraMap κ L a) = 1 at this
      change algebraMap κ L a = 0 at h0
      rw [h0, map_zero] at this; exact zero_ne_one this
    · change _ < Desingularization.restrict w L (algebraMap κ L a)
      rw [hv1 a ha]; exact lt_of_le_of_lt (hcm a ha m hm0) hc'
  have hφ : ∀ a : κ, toCompletion w (φ a) = jH (Ideal.Quotient.mk (residueZeroIdeal h) (gκ a)) := fun a => hjO _
  have hmarg : ∀ a : κ, w (φ a - a) ≤ t := by
    intro a
    by_cases ha : a = 0
    · subst ha; simp
    have h1 := closeLe (gκ a) (hidx a ha)
    have h2 : Desingularization.restrict w L ((gκ a : subalgebraOfSubring p A.toSubring) : L) = 1 := hv1 a ha
    rw [h2, mul_one] at h1
    rw [← nnnorm_toCompletion w, map_sub, hφ]
    exact h1
  let ι : κ ≃+* φ.fieldRange := RingEquiv.ofBijective φ.rangeRestrictField
    ⟨fun x y hxy => φ.injective (congrArg Subtype.val hxy), fun ⟨_, ⟨a, rfl⟩⟩ => ⟨a, rfl⟩⟩
  have hι : ∀ a : κ, ((ι a : φ.fieldRange) : Ω) = φ a := fun a => rfl
  have htriv : IsTriviallyValued w φ.fieldRange := by
    rintro ⟨_, ⟨a, rfl⟩⟩ hb
    have ha : a ≠ 0 := by rintro rfl; exact hb (map_zero φ)
    show w (φ a) = 1
    rw [← nnnorm_toCompletion w, hφ, O.iso, residueValuation_mk, residueSeminorm_eq_valuation_of_isIndexZero h (gκ a).2 (hidx a ha)]
    exact hv1 a ha
  have hsub : ∀ x : φ.fieldRange, algebraMap φ.fieldRange Ω x ∈ jO.fieldRange := by
    rintro ⟨_, ⟨a, rfl⟩⟩
    exact ⟨_, rfl⟩
  let l : IntermediateField φ.fieldRange Ω := jO.fieldRange.toIntermediateField hsub
  let e0 : A →+* subalgebraOfSubring p A.toSubring :=
    { toFun := fun x => ⟨x, x.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let ψ0 : A →+* l := (jO.comp ((Ideal.Quotient.mk (residueZeroIdeal h)).comp e0)).codRestrict l (fun x => ⟨_, rfl⟩)
  have hsurj : Function.Surjective ψ0 := by
    rintro ⟨_, ⟨z, rfl⟩⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨⟨a, a.2⟩, rfl⟩
  have hK1 : ∀ (n : ℕ) (x : Fin n → l), AlgebraicIndependent φ.fieldRange x →
      ∃ y : Option (Fin n) → L, AlgebraicIndependent κ y := by
    intro n x hx
    letI : Algebra κ l := ((algebraMap φ.fieldRange l).comp ι.toRingHom).toAlgebra
    letI : Algebra κ φ.fieldRange := ι.toRingHom.toAlgebra
    haveI : IsScalarTower κ φ.fieldRange l := IsScalarTower.of_algebraMap_eq' rfl
    have hxκ : AlgebraicIndependent κ x := hx.restrictScalars (K := φ.fieldRange) ι.injective
    choose a ha using fun i => hsurj (x i)
    let ψ : A →ₐ[κ] l := { ψ0 with commutes' := fun a => rfl }
    have hI : AlgebraicIndependent κ (fun i => Ideal.Quotient.mk (RingHom.ker ψ) (a i)) := by
      apply AlgebraicIndependent.of_comp (Ideal.kerLiftAlg ψ)
      convert hxκ using 1
      funext i
      simp only [Function.comp_apply, Ideal.kerLiftAlg_mk]
      exact ha i
    have hWA : (W : L) ∈ A := hDv.1
    have hW0 : (W : L) ≠ 0 := by
      intro h0; have := h.Wlt; rw [h0, map_zero, gaussNorm_zero] at this; exact lt_irrefl _ this
    have hWI : ∀ x : A, (⟨W * x, A.mul_mem hWA x.2⟩ : A) ∈ RingHom.ker ψ := by
      intro x
      rw [RingHom.mem_ker]
      apply Subtype.ext
      have hQ : residueSeminorm (Desingularization.restrict w L) (primeFieldAlgHom p θ) ρ (subalgebraOfSubring p A.toSubring) W (W * (x : L)) = 0 :=
        residueSeminorm_W_mul_eq_zero (A := subalgebraOfSubring p A.toSubring) (W := W) (v := Desingularization.restrict w L) (θ := primeFieldAlgHom p θ) (ρ := ρ) (x := (x : L)) x.2
      have hz : Ideal.Quotient.mk (residueZeroIdeal h) (e0 ⟨W * x, A.mul_mem hWA x.2⟩) = 0 :=
        (mk_eq_zero_iff_residueSeminorm_eq_zero h (e0 ⟨W * x, A.mul_mem hWA x.2⟩)).2 hQ
      show jO (Ideal.Quotient.mk (residueZeroIdeal h) (e0 ⟨W * x, A.mul_mem hWA x.2⟩)) = 0
      rw [hz, map_zero]
    exact ⟨_, algebraicIndependent_option_of_mul_mem A (RingHom.ker ψ) a hWA hW0 hWI hI⟩
  have hEssFiniteType : Algebra.EssFiniteType φ.fieldRange l := by
    letI : Algebra κ l := ((algebraMap φ.fieldRange l).comp ι.toRingHom).toAlgebra
    let ψ : A →ₐ[κ] l := { ψ0 with commutes' := fun a => rfl }
    haveI : Algebra.EssFiniteType κ l := Algebra.EssFiniteType.of_surjective ψ hsurj
    letI : Algebra κ φ.fieldRange := ι.toRingHom.toAlgebra
    haveI : IsScalarTower κ φ.fieldRange l := IsScalarTower.of_algebraMap_eq' rfl
    exact Algebra.EssFiniteType.of_comp κ φ.fieldRange l
  let ψH : (subalgebraOfSubring p A.toSubring ⧸ residueZeroIdeal h) →+* l := jO.codRestrict l (fun y => ⟨y, rfl⟩)
  have hψH : Function.Bijective ψH :=
    ⟨fun x y hxy => jO.injective (congrArg Subtype.val hxy), by rintro ⟨_, ⟨y, rfl⟩⟩; exact ⟨y, rfl⟩⟩
  let eH := RingEquiv.ofBijective ψH hψH
  have heH : ∀ y, Desingularization.restrict w l (eH y) = residueValuation h y := fun y => by
    show w (jO y) = _
    rw [← nnnorm_toCompletion w, hjO, O.iso]
  have hThick : ThickLocalUniformization.IsThick p (residueValuation h) → ThickLocalUniformization.IsThick p (Desingularization.restrict w l) := isThick_of_ringEquiv_isometry eH heH
  have hPBl : ∃ (n : ℕ) (u : Fin n → l), ThickLocalUniformization.IsPBasis p u ∧ ∀ i, ((u i : l) : Ω) ∈ L := by
    obtain ⟨n, u, hPB, hlift⟩ := hU
    refine ⟨n, fun i => eH (u i), isPBasis_map_ringEquiv eH hPB, fun i => ?_⟩
    obtain ⟨a, -, ha⟩ := hlift i
    have : jO (u i) = ((a : L) : Ω) := (toCompletion w).injective (by rw [hjO, ha]; rfl)
    show jO (u i) ∈ L
    rw [this]; exact (a : L).2
  refine ⟨φ.fieldRange, ι, t, l, ht, fun a => by rw [hι]; exact hmarg a, htriv, hEssFiniteType, hK1, ?_, ?_, ?_, hThick, hPBl⟩
  · rintro _ ⟨y, rfl⟩ ε hε
    obtain ⟨b, -, hb2, -⟩ := O.seq y (ε / 2) (half_pos hε)
    refine ⟨((b : L) : Ω), (b : L).2, ?_⟩
    rw [← nnnorm_toCompletion w, map_sub, hjO]
    exact lt_of_le_of_lt hb2 (half_lt_self hε)
  · intro s hs hs0
    refine ⟨jO (Ideal.Quotient.mk (residueZeroIdeal h) ⟨s, hs⟩), ⟨_, rfl⟩, ?_⟩
    rw [← nnnorm_toCompletion w, map_sub, hjO]
    exact O.close ⟨s, hs⟩ hs0
  · intro g hg ε hε
    obtain ⟨M, ys, hM⟩ := exists_nnnorm_sub_sum_pow_mul_lt hσ0 O ⟨g, hg⟩ hε
    refine ⟨∑ i ∈ Finset.range M, (W : Ω) ^ i * jO (ys i), ?_, ?_⟩
    · refine sum_mem fun i _ => mul_mem (pow_mem ?_ _) ?_
      · exact le_sup_right (a := l) (IntermediateField.mem_adjoin_simple_self φ.fieldRange (W : Ω))
      · exact le_sup_left (b := φ.fieldRange⟮(W : Ω)⟯) (show jO (ys i) ∈ jO.fieldRange from ⟨ys i, rfl⟩)
    · rw [← nnnorm_toCompletion w, map_sub, map_sum]
      simp only [map_mul, map_pow, hjO]
      exact hM

theorem isFFinite_of_ringEquiv {κ κ' : Type u} [Field κ] [Field κ'] [CharP κ p] [CharP κ' p] (ι : κ ≃+* κ')
    (h : ThickLocalUniformization.IsFFinite κ p) : ThickLocalUniformization.IsFFinite κ' p := by
  have e : frobenius κ' p = ι.toRingHom.comp ((frobenius κ p).comp ι.symm.toRingHom) := by
    ext x; simp [frobenius_def, map_pow]
  unfold ThickLocalUniformization.IsFFinite
  rw [e]
  exact (RingHom.Finite.of_surjective _ ι.surjective).comp
    (h.comp (RingHom.Finite.of_surjective _ ι.symm.surjective))

theorem restrict_algebraMap_eq_one_and_exists_ne_one {κ' : Subfield Ω} (l : IntermediateField κ' Ω) (ht : IsTriviallyValued w κ')
    {s : Ω} (hs0 : s ≠ 0) (hs1 : w s ≠ 1) {t : Ω} (htl : t ∈ l) (hts : w (t - s) < w s) :
    (∀ c : κ', c ≠ 0 → Desingularization.restrict w l (algebraMap κ' l c) = 1) ∧ ∃ x : l, Desingularization.restrict w l x ≠ 0 ∧ Desingularization.restrict w l x ≠ 1 := by
  refine ⟨fun c hc => ht c (by simpa using hc), ⟨t, htl⟩, ?_⟩
  have e : w t = w s := by
    have := Valuation.map_add_eq_of_lt_left w (x := s) (y := t - s) hts
    simpa using this
  change w t ≠ 0 ∧ w t ≠ 1
  rw [e]; exact ⟨(Valuation.ne_zero_iff w).2 hs0, hs1⟩

end Desingularization.LogResolution.FFiniteRings.ApproximatingSubalgebraRegularModel.CoefficientFields
