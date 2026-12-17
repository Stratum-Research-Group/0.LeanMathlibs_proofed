import LargeCharacteristic.Excellent.FormalFibreAux
import LargeCharacteristic.Foundations.CompletionQuotient
import LargeCharacteristic.CharZero.CompletionFacts

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic.CharZero

variable {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]

theorem formalFibreZero_comap_eq (y : Ideal O) [y.IsPrime]
    (y' : Ideal (AdicCompletion (maximalIdeal O) O))
    (hy' : y' ∈ (y.map (algebraMap O (AdicCompletion (maximalIdeal O) O))).minimalPrimes) :
    y'.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = y := by
  have : y'.IsPrime := hy'.1.1
  have hle : y ≤ y'.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) :=
    Ideal.map_le_iff_le_comap.mp hy'.1.2
  have : (y'.comap (algebraMap O (AdicCompletion (maximalIdeal O) O))).IsPrime :=
    Ideal.comap_isPrime _ _
  have : y'.LiesOver (y'.comap (algebraMap O (AdicCompletion (maximalIdeal O) O))) := ⟨rfl⟩
  obtain ⟨P, hPle, hP, hPy⟩ := Ideal.exists_ideal_le_liesOver_of_le
    (S := AdicCompletion (maximalIdeal O) O) y' hle
  have hPc : P.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = y := hPy.over.symm
  have hmap : y.map (algebraMap O (AdicCompletion (maximalIdeal O) O)) ≤ P :=
    Ideal.map_le_iff_le_comap.mpr hPc.ge
  have hPy' : y' ≤ P := hy'.2 ⟨hP, hmap⟩ hPle
  rw [← hPc, le_antisymm hPle hPy']

private theorem formalFibreZero_eq_one {x : WithBot ℕ∞} (h0 : 0 < x) (h1 : x ≤ 1) : x = 1 := by
  induction x using WithBot.recBotCoe with
  | bot => exact absurd h0 (by simp)
  | coe e =>
    induction e using ENat.recTopCoe with
    | top => exact absurd (WithBot.coe_le_coe.mp h1) (not_le.mpr ENat.one_lt_top)
    | coe m =>
      have h0' : 0 < m := by exact_mod_cast h0
      have h1' : m ≤ 1 := by exact_mod_cast h1
      have : m = 1 := by omega
      subst this
      rfl

theorem formalFibreZero_ringKrullDim_quotient (y : Ideal O) [y.IsPrime]
    (hy : ringKrullDim (O ⧸ y) = 1) (y' : Ideal (AdicCompletion (maximalIdeal O) O)) [y'.IsPrime]
    (hy' : y' ∈ (y.map (algebraMap O (AdicCompletion (maximalIdeal O) O))).minimalPrimes) :
    ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y') = 1 := by
  have : IsLocalRing (O ⧸ y) := IsLocalRing.of_surjective' (Ideal.Quotient.mk y)
    Ideal.Quotient.mk_surjective
  have : IsNoetherianRing (AdicCompletion (maximalIdeal O) O) := completion_isNoetherianRing O
  obtain ⟨e, -⟩ := completionQuotient_exists_ringEquiv (Ideal.Quotient.mk y)
    Ideal.Quotient.mk_surjective (maximalIdeal O) (maximalIdeal (O ⧸ y))
    (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective)
  rw [Ideal.mk_ker] at e
  have hdimyD : ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸
      y.map (algebraMap O (AdicCompletion (maximalIdeal O) O))) = 1 := by
    rw [ringKrullDim_eq_of_ringEquiv e, completion_ringKrullDim (O ⧸ y), hy]
  have hle : ringKrullDim (AdicCompletion (maximalIdeal O) O ⧸ y') ≤ 1 := by
    rw [← hdimyD]
    exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hy'.1.2)
      (Ideal.Quotient.factor_surjective hy'.1.2)
  have hc := formalFibreZero_comap_eq y y' hy'
  have hym : y' ≠ maximalIdeal (AdicCompletion (maximalIdeal O) O) := by
    intro h
    have hm : y = maximalIdeal O := by
      refine le_antisymm (le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) ?_
      rw [← hc, h, AdicCompletion.maximalIdeal_eq_map]
      exact Ideal.le_comap_map
    rw [hm, ringKrullDim_eq_zero_of_isField
      ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp inferInstance)] at hy
    exact zero_ne_one hy
  have : IsLocalRing (AdicCompletion (maximalIdeal O) O ⧸ y') :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk y') Ideal.Quotient.mk_surjective
  have hne : maximalIdeal (AdicCompletion (maximalIdeal O) O ⧸ y') ≠ ⊥ := by
    intro h
    apply hym
    refine le_antisymm (le_maximalIdeal (Ideal.IsPrime.ne_top ‹_›)) fun x hx => ?_
    have hx' : Ideal.Quotient.mk y' x ∈ maximalIdeal (AdicCompletion (maximalIdeal O) O ⧸ y') := by
      rw [← map_maximalIdeal_of_surjective (Ideal.Quotient.mk y') Ideal.Quotient.mk_surjective]
      exact Ideal.mem_map_of_mem _ hx
    rw [h, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hx'
    exact hx'
  have hlt := ringKrullDim_quotient_lt (maximalIdeal (AdicCompletion (maximalIdeal O) O ⧸ y')) hne
    (hle.trans_lt (WithBot.coe_lt_coe.mpr ENat.one_lt_top))
  rw [ringKrullDim_eq_zero_of_isField
    ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).mp inferInstance)] at hlt
  exact formalFibreZero_eq_one hlt hle

set_option maxHeartbeats 800000 in

theorem formalFibreZero_isRegularLocalRing (hG : IsGRing O) (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P) :
    IsRegularLocalRing (Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y))) := by
  classical
  set D := AdicCompletion (maximalIdeal O) O with hD
  set Dy := Localization.AtPrime y with hDy
  set a := P.map (algebraMap O Dy) with ha
  set S := Dy ⧸ a with hS
  set ρ := Excellent.excFormalFibreAux_rho P y hy with hρ
  have haP : a ≤ maximalIdeal Dy := by
    rw [ha, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply O D Dy,
      IsLocalization.AtPrime.to_map_mem_maximal_iff Dy y, ← Ideal.mem_comap, hy]
    exact hx
  have : Nontrivial S := Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top
    (IsLocalRing.maximalIdeal.isMaximal _).ne_top haP)
  have : IsLocalRing S := IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective
  have hT : IsRegularRing (TensorProduct O D P.ResidueField) :=
    Excellent.excFormalFibreAux_gSelf hG P P.ResidueField (Field.toIsField _)
  have hρO : ∀ x : O, ρ (algebraMap O P.ResidueField x) = algebraMap O S x :=
    Excellent.excFormalFibreAux_rho_algebraMap P y hy
  let g₁ : D →+* S := (Ideal.Quotient.mk a).comp (algebraMap D Dy)
  have hg₁ : ∀ x : O, g₁ (algebraMap O D x) = algebraMap O S x := by
    intro x
    simp only [g₁, RingHom.comp_apply]
    rw [← IsScalarTower.algebraMap_apply, Ideal.Quotient.mk_algebraMap]
  let f₁ : D →ₐ[O] S := { g₁ with commutes' := hg₁ }
  let f₂ : P.ResidueField →ₐ[O] S := { ρ with commutes' := hρO }
  let φ : TensorProduct O D P.ResidueField →ₐ[O] S :=
    Algebra.TensorProduct.lift f₁ f₂ (fun _ _ => Commute.all _ _)
  set T := TensorProduct O D P.ResidueField with hTdef
  set Q : Ideal T := (maximalIdeal S).comap (φ : T →+* S) with hQ
  have : Q.IsPrime := Ideal.comap_isPrime _ _
  set TQ := Localization.AtPrime Q with hTQ
  have hunitQ : ∀ t : Q.primeCompl, IsUnit ((φ : T →+* S) t) := by
    intro t
    by_contra h
    exact t.2 ((IsLocalRing.mem_maximalIdeal _).mpr h)
  let φQ : TQ →+* S := IsLocalization.lift (M := Q.primeCompl) hunitQ
  have hφQ : ∀ t : T, φQ (algebraMap T TQ t) = φ t := fun t => IsLocalization.lift_eq hunitQ t
  have hunity : ∀ d : y.primeCompl, IsUnit (((algebraMap T TQ).comp
      (Algebra.TensorProduct.includeLeftRingHom : D →+* T)) d) := by
    intro d
    have h1 : (d : D) ⊗ₜ[O] (1 : P.ResidueField) ∈ Q.primeCompl := by
      show φ ((d : D) ⊗ₜ[O] (1 : P.ResidueField)) ∉ maximalIdeal S
      rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      intro hm
      apply (IsLocalRing.mem_maximalIdeal _).mp hm
      exact (IsLocalization.map_units Dy d).map (Ideal.Quotient.mk a)
    exact IsLocalization.map_units TQ ⟨_, h1⟩
  let σ₀ : Dy →+* TQ := IsLocalization.lift (M := y.primeCompl) hunity
  have hσ₀ : ∀ d : D, σ₀ (algebraMap D Dy d) =
      algebraMap T TQ (d ⊗ₜ[O] (1 : P.ResidueField)) :=
    fun d => IsLocalization.lift_eq hunity d
  have haker : a ≤ RingHom.ker σ₀ := by
    rw [ha, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, IsScalarTower.algebraMap_apply O D Dy, hσ₀,
      ← Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply',
      (Ideal.algebraMap_residueField_eq_zero).mpr hx, TensorProduct.tmul_zero, map_zero]
  let σ : S →+* TQ := Ideal.Quotient.lift a σ₀ haker
  have hσ : ∀ d : D, σ (Ideal.Quotient.mk a (algebraMap D Dy d)) =
      algebraMap T TQ (d ⊗ₜ[O] (1 : P.ResidueField)) := fun d => hσ₀ d
  have hσg₁ : ∀ d : D, σ (g₁ d) = algebraMap T TQ (d ⊗ₜ[O] (1 : P.ResidueField)) := hσ
  have hσρ : ∀ c : P.ResidueField, σ (ρ c) = algebraMap T TQ ((1 : D) ⊗ₜ[O] c) := by
    have key : (σ.comp ρ).comp (residue (Localization.AtPrime P)) =
        ((algebraMap T TQ).comp (Algebra.TensorProduct.includeRight.toRingHom :
          P.ResidueField →+* T)).comp (residue (Localization.AtPrime P)) := by
      apply IsLocalization.ringHom_ext P.primeCompl
      ext x
      simp only [RingHom.comp_apply]
      rw [← IsLocalRing.ResidueField.algebraMap_eq, ← IsScalarTower.algebraMap_apply, hρO,
        IsScalarTower.algebraMap_apply O Dy S, IsScalarTower.algebraMap_apply O D Dy,
        Ideal.Quotient.algebraMap_eq, hσ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        Algebra.TensorProduct.includeRight_apply,
        ← Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
    intro c
    obtain ⟨z, rfl⟩ := IsLocalRing.residue_surjective c
    exact congrArg (fun F => F z) key
  have hφ₁ : ∀ d : D, φ (d ⊗ₜ[O] (1 : P.ResidueField)) = g₁ d := fun d => by
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]; rfl
  have hφ₂ : ∀ l : P.ResidueField, φ ((1 : D) ⊗ₜ[O] l) = ρ l := fun l => by
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]; rfl
  have hA : φQ.comp σ = RingHom.id S := by
    have key : (φQ.comp σ).comp (Ideal.Quotient.mk a) = (RingHom.id S).comp (Ideal.Quotient.mk a) := by
      apply IsLocalization.ringHom_ext y.primeCompl
      refine RingHom.ext fun d => ?_
      simp only [RingHom.comp_apply, RingHom.id_apply]
      exact (congrArg φQ (hσ d)).trans ((hφQ _).trans (hφ₁ d))
    exact Ideal.Quotient.ringHom_ext key
  have hkey : ∀ t : T, σ (φ t) = algebraMap T TQ t := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul d l =>
      have e : d ⊗ₜ[O] l = (d ⊗ₜ[O] (1 : P.ResidueField)) * ((1 : D) ⊗ₜ[O] l) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
      rw [e, map_mul, map_mul, map_mul, hφ₁, hφ₂, hσg₁, hσρ]
    | add x z hx hz => rw [map_add φ, RingHom.map_add σ, RingHom.map_add (algebraMap T TQ), hx, hz]
  have hB : σ.comp φQ = RingHom.id TQ := by
    apply IsLocalization.ringHom_ext Q.primeCompl
    refine RingHom.ext fun t => ?_
    simp only [RingHom.comp_apply, RingHom.id_apply]
    rw [hφQ, hkey]
  let e : S ≃+* TQ := RingEquiv.ofRingHom σ φQ hB hA
  exact IsRegularLocalRing.of_ringEquiv e.symm

abbrev formalFibreZeroMap (y : Ideal O) [y.IsPrime]
    (y' : Ideal (AdicCompletion (maximalIdeal O) O)) [y'.IsPrime]
    (hc : y'.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = y) :
    Localization.AtPrime y →+*
      AdicCompletion (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y') :=
  (algebraMap (Localization.AtPrime y')
    (AdicCompletion (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y'))).comp
    (Localization.localRingHom y y' (algebraMap O (AdicCompletion (maximalIdeal O) O)) hc.symm)

theorem formalFibreZero_flat (y : Ideal O) [y.IsPrime]
    (y' : Ideal (AdicCompletion (maximalIdeal O) O)) [y'.IsPrime]
    (hc : y'.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = y) :
    (formalFibreZeroMap y y' hc).Flat := by
  have : IsNoetherianRing (AdicCompletion (maximalIdeal O) O) := completion_isNoetherianRing O
  have : IsNoetherianRing (Localization.AtPrime y') :=
    IsLocalization.isNoetherianRing y'.primeCompl _ inferInstance
  have h1 : (algebraMap O (AdicCompletion (maximalIdeal O) O)).Flat :=
    RingHom.flat_algebraMap_iff.mpr inferInstance
  exact (h1.localRingHom y' y hc.symm).comp (RingHom.flat_algebraMap_iff.mpr inferInstance)

theorem formalFibreZero_closedFibre_isRegularLocalRing (hG : IsGRing O) (y : Ideal O) [y.IsPrime]
    (y' : Ideal (AdicCompletion (maximalIdeal O) O)) [y'.IsPrime]
    (hc : y'.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = y) :
    IsRegularLocalRing
      (AdicCompletion (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y') ⧸
        (maximalIdeal (Localization.AtPrime y)).map (formalFibreZeroMap y y' hc)) := by
  have hreg := formalFibreZero_isRegularLocalRing hG y y' hc
  have : IsLocalRing (Localization.AtPrime y' ⧸ y.map (algebraMap O (Localization.AtPrime y'))) :=
    hreg.toIsLocalRing
  have : IsNoetherianRing (AdicCompletion (maximalIdeal O) O) := completion_isNoetherianRing O
  have : IsNoetherianRing (Localization.AtPrime y') :=
    IsLocalization.isNoetherianRing y'.primeCompl _ inferInstance
  have hm : y.map (algebraMap O (Localization.AtPrime y)) = maximalIdeal (Localization.AtPrime y) :=
    Localization.AtPrime.map_eq_maximalIdeal
  have hJ : (maximalIdeal (Localization.AtPrime y)).map (formalFibreZeroMap y y' hc) =
      (RingHom.ker (Ideal.Quotient.mk (y.map (algebraMap O (Localization.AtPrime y'))))).map
        (algebraMap (Localization.AtPrime y')
          (AdicCompletion (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y'))) := by
    rw [Ideal.mk_ker, ← hm, Ideal.map_map, Ideal.map_map]
    congr 1
    refine RingHom.ext fun x => ?_
    show algebraMap (Localization.AtPrime y')
        (AdicCompletion (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y'))
        (Localization.localRingHom y y' (algebraMap O (AdicCompletion (maximalIdeal O) O)) hc.symm
          (algebraMap O (Localization.AtPrime y) x)) = algebraMap (Localization.AtPrime y')
        (AdicCompletion (maximalIdeal (Localization.AtPrime y')) (Localization.AtPrime y'))
        (algebraMap O (Localization.AtPrime y') x)
    rw [Localization.localRingHom_to_map,
      ← IsScalarTower.algebraMap_apply O (AdicCompletion (maximalIdeal O) O) (Localization.AtPrime y')]
  obtain ⟨e, -⟩ := completionQuotient_exists_ringEquiv
    (Ideal.Quotient.mk (y.map (algebraMap O (Localization.AtPrime y'))))
    Ideal.Quotient.mk_surjective (maximalIdeal (Localization.AtPrime y'))
    (maximalIdeal (Localization.AtPrime y' ⧸ y.map (algebraMap O (Localization.AtPrime y'))))
    (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective)
  have hcompl : IsRegularLocalRing (AdicCompletion
      (maximalIdeal (Localization.AtPrime y' ⧸ y.map (algebraMap O (Localization.AtPrime y'))))
      (Localization.AtPrime y' ⧸ y.map (algebraMap O (Localization.AtPrime y')))) :=
    (completion_isRegularLocalRing_iff _).mpr hreg
  rw [hJ]
  exact IsRegularLocalRing.of_ringEquiv e.symm

end LargeCharacteristic.CharZero

end
