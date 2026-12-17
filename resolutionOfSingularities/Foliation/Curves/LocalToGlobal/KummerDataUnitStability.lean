import Foliation.Curves.LocalToGlobal.KummerUnitStabilityStatements
import Foliation.Curves.LocalToGlobal.KummerDataTransportAllMaximal
import Foliation.Curves.LocalToGlobal.KummerDataUnitMultiples
import Foliation.Curves.LocalToGlobal.KummerDataAscent
import Foliation.Curves.LocalToGlobal.KummerDataDescent

namespace Foliation.Curves.LocalToGlobal
open Desingularization.LogRegularModels Compat.Torification Statement.CompleteModels GlobalStep

universe u

set_option linter.style.haveILetI false

attribute [local instance] isScalarTower_subalgebra

set_option maxHeartbeats 1000000 in

theorem vgDataAt_unit_multiples_in_galoisClosure {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] (D : Derivation k K K)
    (y : Subalgebra k K) [IsLocalRing y] [IsNoetherianRing y] [IsIntegrallyClosed y] [IsFractionRing y K] (l fπ : K)
    {r m : ℕ} (G : Fin r → K) (hm : 0 < m) (a : Fin r → ℕ) (c0 : Fin r → ℤ)
    {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] (n : Fin r → L) (ζ : L)
    (hn : ∀ i, n i ^ m = algebraMap K L (G i)) (hζ : IsPrimitiveRoot ζ m)
    (hadj : IntermediateField.adjoin K (insert ζ (Set.range n)) = ⊤) (Ot : Subalgebra k L)
    (hOt : (Ot : Set L) = integralClosureSet (L := L) y)
    (hVG : ∀ M : Ideal Ot, M.IsMaximal → KummerVeryGoodDataAt D l fπ n a c0 Ot M)
    (υ : Fin r → K) (hυ : ∀ i, υ i ∈ y ∧ υ i ≠ 0 ∧ (υ i)⁻¹ ∈ y)
    {L' : Type u} [Field L'] [Algebra K L'] [Algebra k L'] [IsScalarTower k K L'] (n' : Fin r → L') (ζ' : L')
    (hn' : ∀ i, n' i ^ m = algebraMap K L' (υ i * G i)) (hζ' : IsPrimitiveRoot ζ' m)
    (hadj' : IntermediateField.adjoin K (insert ζ' (Set.range n')) = ⊤) (Ot' : Subalgebra k L')
    (hOt' : (Ot' : Set L') = integralClosureSet (L := L') y)
    {T : Type u} [Field T] [Algebra K T] [Algebra k T] [IsScalarTower k K T] [FiniteDimensional K T] [IsGalois K T]
    (σ1 : L →ₐ[K] T) (σ2 : L' →ₐ[K] T)
    (htop : ∀ X : IntermediateField K T, (∀ x, σ1 x ∈ X) → (∀ x, σ2 x ∈ X) → X = ⊤) :
    ∀ M' : Ideal Ot', M'.IsMaximal → KummerVeryGoodDataAt D l fπ n' a c0 Ot' M' := by
  intro M' hM'
  classical
  haveI : NeZero m := ⟨hm.ne'⟩

  obtain ⟨M0, hM0⟩ := Ideal.exists_maximal Ot
  have hn0 : ∀ i, n i ≠ 0 := by
    obtain ⟨-, -, -, -, hv2b, -⟩ := hVG M0 hM0
    intro i h0
    have hsq : (∑ j, (fun j => if j = i then (1 : L) else 0) j * n j) ∈ maximalIdealSqSet (Desingularization.LogRegularModels.localizationAt Ot M0) := by
      simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, h0]
      exact ⟨0, Ideal.zero_mem _, by simp⟩
    have := hv2b (fun j => if j = i then (1 : L) else 0)
      (fun j => by split_ifs; exacts [(Desingularization.LogRegularModels.localizationAt Ot M0).one_mem, (Desingularization.LogRegularModels.localizationAt Ot M0).zero_mem]) hsq i
    have h1 : IsNonunitIn ((Desingularization.LogRegularModels.localizationAt Ot M0 : Subalgebra k L) : Set L) (1 : L) := by simpa using this
    rcases h1 with h | h
    · exact one_ne_zero h
    · exact h (by rw [inv_one]; exact (Desingularization.LogRegularModels.localizationAt Ot M0).one_mem)
  have hG0 : ∀ i, G i ≠ 0 := fun i h0 => by
    have := hn i; rw [h0, map_zero] at this; exact hn0 i (pow_eq_zero_iff hm.ne' |>.1 this)
  have hυ0 : ∀ i, υ i ≠ 0 := fun i => (hυ i).2.1
  have hn'0 : ∀ i, n' i ≠ 0 := fun i h0 => by
    have := hn' i
    rw [h0, zero_pow hm.ne', eq_comm, map_eq_zero_iff _ (algebraMap K L').injective] at this
    exact mul_ne_zero (hυ0 i) (hG0 i) this
  have hσ1n : ∀ i, σ1 (n i) ≠ 0 := fun i => (map_ne_zero_iff σ1 σ1.injective).2 (hn0 i)
  have hσ2n : ∀ i, σ2 (n' i) ≠ 0 := fun i => (map_ne_zero_iff σ2 σ2.injective).2 (hn'0 i)

  let w : Fin r → T := fun i => σ2 (n' i) / σ1 (n i)
  let w' : Fin r → T := fun i => σ1 (n i) / σ2 (n' i)
  have hGT : ∀ i, algebraMap K T (G i) ≠ 0 := fun i => (map_ne_zero_iff _ (algebraMap K T).injective).2 (hG0 i)
  have hw : ∀ i, w i ^ m = algebraMap K T (υ i) := by
    intro i
    show (σ2 (n' i) / σ1 (n i)) ^ m = _
    rw [div_pow, ← map_pow, ← map_pow, hn', hn, AlgHom.commutes, AlgHom.commutes, map_mul]
    field_simp [hGT i]
  have hw' : ∀ i, w' i ^ m = algebraMap K T (υ i)⁻¹ := by
    intro i
    show (σ1 (n i) / σ2 (n' i)) ^ m = _
    rw [div_pow, ← map_pow, ← map_pow, hn', hn, AlgHom.commutes, AlgHom.commutes, map_mul, map_inv₀]
    have : algebraMap K T (υ i) ≠ 0 := (map_ne_zero_iff _ (algebraMap K T).injective).2 (hυ0 i)
    field_simp [hGT i]

  let F1 : IntermediateField K T := σ1.fieldRange
  let F2 : IntermediateField K T := σ2.fieldRange
  have hζ1 : IsPrimitiveRoot (σ1 ζ) m := hζ.map_of_injective σ1.injective
  have hζ2 : IsPrimitiveRoot (σ2 ζ') m := hζ'.map_of_injective σ2.injective
  have hrange : ∀ {E : Type u} [Field E] [Algebra K E] (τ : E →ₐ[K] T) (S : Set E) (X : IntermediateField K T),
      IntermediateField.adjoin K S = ⊤ → (∀ z ∈ S, τ z ∈ X) → ∀ x, τ x ∈ X := by
    intro E _ _ τ S X hS hX x
    have hle : τ.fieldRange ≤ X := by
      rw [AlgHom.fieldRange_eq_map, ← hS, IntermediateField.adjoin_map, IntermediateField.adjoin_le_iff]
      rintro _ ⟨z, hz, rfl⟩; exact hX z hz
    exact hle (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)
  have hsup1 : F1 ⊔ IntermediateField.adjoin K (Set.range w) = ⊤ := by
    refine htop _ (fun x => le_sup_left (a := F1) (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)) ?_
    refine hrange σ2 _ _ hadj' ?_
    rintro z (rfl | ⟨i, rfl⟩)
    · obtain ⟨j, -, hj⟩ := hζ1.eq_pow_of_pow_eq_one (hζ2.pow_eq_one)
      rw [← hj, ← map_pow]
      exact le_sup_left (a := F1) (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)
    · have e : σ2 (n' i) = w i * σ1 (n i) := by
        show σ2 (n' i) = σ2 (n' i) / σ1 (n i) * σ1 (n i); field_simp [hσ1n i]
      rw [e]
      exact (F1 ⊔ IntermediateField.adjoin K (Set.range w)).mul_mem
        (le_sup_right (a := F1) (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩))
        (le_sup_left (a := F1) (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩))
  have hsup2 : F2 ⊔ IntermediateField.adjoin K (Set.range w') = ⊤ := by
    refine htop _ ?_ (fun x => le_sup_left (a := F2) (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩))
    refine hrange σ1 _ _ hadj ?_
    rintro z (rfl | ⟨i, rfl⟩)
    · obtain ⟨j, -, hj⟩ := hζ2.eq_pow_of_pow_eq_one (hζ1.pow_eq_one)
      rw [← hj, ← map_pow]
      exact le_sup_left (a := F2) (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩)
    · have e : σ1 (n i) = w' i * σ2 (n' i) := by
        show σ1 (n i) = σ1 (n i) / σ2 (n' i) * σ2 (n' i); field_simp [hσ2n i]
      rw [e]
      exact (F2 ⊔ IntermediateField.adjoin K (Set.range w')).mul_mem
        (le_sup_right (a := F2) (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩))
        (le_sup_left (a := F2) (AlgHom.mem_fieldRange.2 ⟨_, rfl⟩))
  let e1 : L ≃ₐ[K] F1 := AlgEquiv.ofInjectiveField σ1
  let e2 : L' ≃ₐ[K] F2 := AlgEquiv.ofInjectiveField σ2
  have he1 : ∀ x, ((e1 x : F1) : T) = σ1 x := fun _ => rfl
  have he2 : ∀ x, ((e2 x : F2) : T) = σ2 x := fun _ => rfl

  have hV1 := vgDataAt_all_maximal_of_algEquiv y e1 D l fπ n a c0 Ot (integralClosureSubalgebra y F1) hOt (coe_integralClosureSubalgebra y F1) hVG

  have hV2 := vgDataAt_ascend_intermediateField y F1 υ w hm hυ hw hsup1 D l fπ (fun i => e1 (n i)) a c0 hV1

  have hyT : ∀ c : y, ∀ M : Ideal (integralClosureSubalgebra y T), algebraMap K T (c : K) ∈ Desingularization.LogRegularModels.localizationAt (integralClosureSubalgebra y T) M := fun c M =>
    mem_localizationAt_of_mem _ _ ((mem_integralClosureSubalgebra y T).2 (isIntegral_algebraMap (x := c)))
  have hV3 : ∀ M : Ideal (integralClosureSubalgebra y T), M.IsMaximal →
      KummerVeryGoodDataAt D l fπ (fun i => ((e2 (n' i) : F2) : T)) a c0 (integralClosureSubalgebra y T) M := by
    intro M hM
    have h := vgDataAt_mul_units D l fπ _ a c0 (integralClosureSubalgebra y T) M hm w υ hw (fun i => ⟨?_, ?_, ?_⟩)
      (fun i => ⟨hyT ⟨υ i, (hυ i).1⟩ M, by rw [← map_inv₀]; exact hyT ⟨(υ i)⁻¹, (hυ i).2.2⟩ M⟩) (hV2 M hM)
    · have e : (fun i => w i * ((e1 (n i) : F1) : T)) = fun i => ((e2 (n' i) : F2) : T) := by
        funext i; rw [he1, he2]; show σ2 (n' i) / σ1 (n i) * σ1 (n i) = _; field_simp [hσ1n i]
      rwa [e] at h
    · exact div_ne_zero (hσ2n i) (hσ1n i)
    · exact mem_localizationAt_of_mem _ _ ((mem_integralClosureSubalgebra y T).2 (IsIntegral.of_pow hm (by
        rw [hw i]; exact isIntegral_algebraMap (x := (⟨υ i, (hυ i).1⟩ : y)))))
    · exact mem_localizationAt_of_mem _ _ ((mem_integralClosureSubalgebra y T).2 (IsIntegral.of_pow hm (by
        rw [inv_pow, hw i, ← map_inv₀]; exact isIntegral_algebraMap (x := (⟨(υ i)⁻¹, (hυ i).2.2⟩ : y)))))

  have hυi : ∀ j, (υ j)⁻¹ ∈ y ∧ (υ j)⁻¹ ≠ 0 ∧ ((υ j)⁻¹)⁻¹ ∈ y := fun j =>
    ⟨(hυ j).2.2, inv_ne_zero (hυ0 j), by rw [inv_inv]; exact (hυ j).1⟩
  have hV4 := vgDataAt_descend_intermediateField y F2 (fun j => (υ j)⁻¹) w' hm hυi hw' hsup2 D l fπ
    (fun i => e2 (n' i)) a c0 hV3

  have hV5 := vgDataAt_all_maximal_of_algEquiv y e2.symm D l fπ (fun i => e2 (n' i)) a c0 (integralClosureSubalgebra y F2) Ot'
    (coe_integralClosureSubalgebra y F2) hOt' hV4 M' hM'
  have e : (fun i => e2.symm (e2 (n' i))) = n' := funext fun i => e2.symm_apply_apply _
  rwa [e] at hV5

set_option maxHeartbeats 1000000 in

theorem vgDataAtStableUnderUnitMultiples : KummerVeryGoodDataUnderUnitMultiples.{u} := by
  intro k K _ _ _ _ D y l fπ hyl hyno hyic hyfr r m G hr hm hGy a c0 ha L _ _ _ _ n ζ hn hζ hadj Ot hOt hVG υ hυ
    L' _ _ _ _ n' ζ' hn' hζ' hadj' Ot' hOt' M' hM'
  haveI : IsLocalRing y := hyl
  haveI : IsNoetherianRing y := hyno
  haveI : IsIntegrallyClosed y := hyic
  haveI : IsFractionRing y K := Desingularization.SemistableReduction.BirationalAlgebra.Localizations.isFractionRing_of_spansFractionField hyfr
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨hGal, hFin⟩ := isGalois_finiteDimensional_adjoin_primitiveRoot_radicals hm G n ζ hn hζ hadj
  obtain ⟨hGal', hFin'⟩ := isGalois_finiteDimensional_adjoin_primitiveRoot_radicals hm (fun i => υ i * G i) n' ζ' hn' hζ' hadj'
  haveI := hGal; haveI := hFin; haveI := hGal'; haveI := hFin'

  let Ω := AlgebraicClosure L'
  let σ : L →ₐ[K] Ω := IsAlgClosed.lift
  let σ' : L' →ₐ[K] Ω := IsScalarTower.toAlgHom K L' Ω
  let E1 : IntermediateField K Ω := σ.fieldRange
  let E2 : IntermediateField K Ω := σ'.fieldRange
  haveI : IsGalois K E1 := IsGalois.of_algEquiv (AlgEquiv.ofInjectiveField σ)
  haveI : IsGalois K E2 := IsGalois.of_algEquiv (AlgEquiv.ofInjectiveField σ')
  haveI : FiniteDimensional K E1 := (AlgEquiv.ofInjectiveField σ).toLinearEquiv.finiteDimensional
  haveI : FiniteDimensional K E2 := (AlgEquiv.ofInjectiveField σ').toLinearEquiv.finiteDimensional
  let Tf : IntermediateField K Ω := E1 ⊔ E2
  let σ1 : L →ₐ[K] Tf :=
    { toFun := fun x => ⟨σ x, le_sup_left (a := E1) (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)⟩
      map_one' := Subtype.ext (map_one σ), map_mul' := fun a b => Subtype.ext (map_mul σ a b),
      map_zero' := Subtype.ext (map_zero σ), map_add' := fun a b => Subtype.ext (map_add σ a b),
      commutes' := fun c => Subtype.ext (σ.commutes c) }
  let σ2 : L' →ₐ[K] Tf :=
    { toFun := fun x => ⟨σ' x, le_sup_right (a := E1) (AlgHom.mem_fieldRange.2 ⟨x, rfl⟩)⟩
      map_one' := Subtype.ext (map_one σ'), map_mul' := fun a b => Subtype.ext (map_mul σ' a b),
      map_zero' := Subtype.ext (map_zero σ'), map_add' := fun a b => Subtype.ext (map_add σ' a b),
      commutes' := fun c => Subtype.ext (σ'.commutes c) }
  have htop : ∀ X : IntermediateField K Tf, (∀ x, σ1 x ∈ X) → (∀ x, σ2 x ∈ X) → X = ⊤ := by
    intro X h1 h2
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_top]
    refine le_antisymm (IntermediateField.lift_le X) (sup_le ?_ ?_)
    · intro z hz
      obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      exact (IntermediateField.mem_lift (σ1 x)).2 (h1 x)
    · intro z hz
      obtain ⟨x, rfl⟩ := AlgHom.mem_fieldRange.1 hz
      exact (IntermediateField.mem_lift (σ2 x)).2 (h2 x)
  exact vgDataAt_unit_multiples_in_galoisClosure D y l fπ G hm a c0 n ζ hn hζ hadj Ot hOt hVG υ hυ n' ζ' hn' hζ' hadj' Ot' hOt' σ1 σ2 htop M' hM'

end Foliation.Curves.LocalToGlobal
