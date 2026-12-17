import Foliation.Algebra.InertiaFieldCriterionStatement

universe u

namespace Foliation.Algebra

open IsLocalRing

section Aux

variable {P K L N : Type u} [CommRing P] [Field K] [Field L] [Field N] [Algebra P K] [Algebra K L]
  [Algebra P L] [IsScalarTower P K L] [Algebra K N] [Algebra P N] [IsScalarTower P K N]

noncomputable def integralClosureInEquivFieldRange (F : IntermediateField K L) (g : F →ₐ[K] N) :
    integralClosureIn P F ≃ₐ[P] integralClosureIn P g.fieldRange := by
  have hint : ∀ x : integralClosureIn P F, IsIntegral P (g ⟨x, (mem_integralClosureIn.1 x.2).2⟩) := by
    intro x
    have h1 : IsIntegral P ((x : L)) := (mem_integralClosureIn.1 x.2).1
    have hinj : Function.Injective (F.val.restrictScalars P) := Subtype.val_injective
    have h2 : IsIntegral P (⟨x, (mem_integralClosureIn.1 x.2).2⟩ : F) :=
      (isIntegral_algHom_iff _ hinj).1 h1
    exact h2.map (g.restrictScalars P)
  let f : integralClosureIn P F →ₐ[P] integralClosureIn P g.fieldRange :=
    { toFun := fun x => ⟨g ⟨x, (mem_integralClosureIn.1 x.2).2⟩,
        mem_integralClosureIn.2 ⟨hint x, ⟨_, rfl⟩⟩⟩
      map_one' := Subtype.ext (map_one g)
      map_mul' := fun x y => Subtype.ext (map_mul g ⟨x, _⟩ ⟨y, _⟩)
      map_zero' := Subtype.ext (map_zero g)
      map_add' := fun x y => Subtype.ext (map_add g ⟨x, _⟩ ⟨y, _⟩)
      commutes' := fun p => Subtype.ext ((g.restrictScalars P).commutes p) }
  refine AlgEquiv.ofBijective f ⟨fun x y hxy => ?_, fun y => ?_⟩
  · have h := congrArg (fun w : integralClosureIn P g.fieldRange => (w : N)) hxy
    have h1 := g.toRingHom.injective h
    have h2 : (x : L) = (y : L) := congrArg (fun w : F => (w : L)) h1
    exact Subtype.ext h2
  · obtain ⟨hyi, z, hz⟩ := mem_integralClosureIn.1 y.2
    have hz' : g z = y := hz
    have hzi : IsIntegral P (z : L) := by
      have hinj : Function.Injective (g.restrictScalars P) := g.toRingHom.injective
      have : IsIntegral P (g.restrictScalars P z) := by
        change IsIntegral P (g z); rw [hz']; exact hyi
      exact ((isIntegral_algHom_iff _ hinj).1 this).map (F.val.restrictScalars P)
    refine ⟨⟨z, mem_integralClosureIn.2 ⟨hzi, z.2⟩⟩, Subtype.ext ?_⟩
    exact hz'

noncomputable def localizationAtPrimeEquivOfEq {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    (I J : Ideal A) [I.IsPrime] [J.IsPrime] (h : I = J) :
    Localization.AtPrime I ≃ₐ[R] Localization.AtPrime J := by
  subst h; exact AlgEquiv.refl

lemma formallyUnramified_localization_of_algEquiv {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (φ : A ≃ₐ[R] B) (I : Ideal A) [I.IsPrime]
    [Algebra.FormallyUnramified R (Localization.AtPrime I)] :
    Algebra.FormallyUnramified R (Localization.AtPrime (I.comap φ.symm.toRingHom)) := by
  have H : Submonoid.map φ.toAlgHom I.primeCompl = (I.comap φ.symm.toRingHom).primeCompl := by
    ext y
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff, Ideal.mem_comap]
    constructor
    · rintro ⟨x, hx, rfl⟩; simpa using hx
    · intro hy; exact ⟨φ.symm y, hy, by simp⟩
  exact Algebra.FormallyUnramified.of_equiv
    (IsLocalization.algEquivOfAlgEquiv (Localization.AtPrime I)
      (Localization.AtPrime (I.comap φ.symm.toRingHom)) φ H)

end Aux

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 400000 in
theorem unramifiedDescendsIntegralClosure_of_unramifiedIffLeInertiaField (hE30 : UnramifiedIffLeInertiaField.{u}) : UnramifiedDescendsIntegralClosure.{u} := by
  intro P K L _ _ _ _ _ _ _ _ _ _ _ _ F₁ F₂ _ h q₂ _ q₁ _ hq hU

  let Ω' := AlgebraicClosure F₂
  let N : IntermediateField K Ω' := IntermediateField.normalClosure K F₂ Ω'
  have : IsScalarTower P K N := inferInstance
  have : IsGalois K N := ⟨⟩

  let j0 : F₂ →ₐ[K] Ω' := IsScalarTower.toAlgHom K F₂ Ω'
  let j : F₂ →ₐ[K] N := (IntermediateField.inclusion (AlgHom.fieldRange_le_normalClosure j0)).comp
    (AlgEquiv.ofInjectiveField j0).toAlgHom
  let j1 : F₁ →ₐ[K] N := j.comp (IntermediateField.inclusion h)
  have h12' : j1.fieldRange ≤ j.fieldRange := by rintro _ ⟨x, rfl⟩; exact ⟨_, rfl⟩
  let φ₂ := integralClosureInEquivFieldRange (P := P) F₂ j
  let φ₁ := integralClosureInEquivFieldRange (P := P) F₁ j1

  let inc₂ : integralClosureIn P j.fieldRange →ₐ[P] integralClosure P N :=
    Subalgebra.inclusion inf_le_left
  let inc₁ : integralClosureIn P j1.fieldRange →ₐ[P] integralClosure P N :=
    Subalgebra.inclusion inf_le_left
  let _ : Algebra (integralClosureIn P j.fieldRange) (integralClosure P N) := inc₂.toAlgebra
  have : IsScalarTower P (integralClosureIn P j.fieldRange) (integralClosure P N) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsIntegral (integralClosureIn P j.fieldRange) (integralClosure P N) := by
    refine ⟨fun y => ?_⟩
    have hy : IsIntegral P y := by
      have h1 : IsIntegral P (y : N) := y.2
      exact (isIntegral_algHom_iff (integralClosure P N).val Subtype.val_injective).1 h1
    exact hy.tower_top
  let q₂' : Ideal (integralClosureIn P j.fieldRange) := q₂.comap φ₂.symm.toRingHom
  have : q₂'.IsPrime := Ideal.comap_isPrime _ _
  obtain ⟨NN, -, hNNp, hNN⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q₂'
      (⊥ : Ideal (integralClosure P N)) (by
    intro x hx
    rw [Ideal.mem_comap, Ideal.mem_bot] at hx
    have h1 : (x : N) = 0 := congrArg (fun w : integralClosure P N => (w : N)) hx
    have : x = 0 := Subtype.ext h1
    rw [this]; exact zero_mem _)

  let I : Subgroup (N ≃ₐ[K] N) :=
    { carrier := {σ | ∀ x y : integralClosure P N, (y : N) = σ (x : N) → y - x ∈ NN}
      mul_mem' := by
        intro σ τ hσ hτ x y hxy
        have hτx : IsIntegral P (τ (x : N)) := x.2.map (τ.toAlgHom.restrictScalars P)
        let z : integralClosure P N := ⟨τ (x : N), hτx⟩
        have e1 := hσ z y hxy
        have e2 := hτ x z rfl
        have : y - x = (y - z) + (z - x) := by ring
        rw [this]; exact NN.add_mem e1 e2
      one_mem' := by
        intro x y hxy
        have : y = x := Subtype.ext hxy
        rw [this, sub_self]; exact zero_mem _
      inv_mem' := by
        intro σ hσ x y hxy
        have hx : (x : N) = σ (y : N) := by rw [hxy]; simp
        have := hσ y x hx
        have h2 : y - x = -(x - y) := by ring
        rw [h2]; exact NN.neg_mem this }
  have hI : ∀ σ : N ≃ₐ[K] N,
      σ ∈ I ↔ ∀ x y : integralClosure P N, (y : N) = σ (x : N) → y - x ∈ NN := fun σ => Iff.rfl
  have H := hE30 P K N NN I hI

  have hcomap2 : NN.comap inc₂ = q₂' := hNN
  have : (NN.comap inc₂).IsPrime := Ideal.comap_isPrime _ _
  have : (NN.comap inc₁).IsPrime := Ideal.comap_isPrime _ _
  have hU2' : Algebra.FormallyUnramified P (Localization.AtPrime q₂') :=
    formallyUnramified_localization_of_algEquiv φ₂ q₂
  have hU2'' : Algebra.FormallyUnramified P (Localization.AtPrime (NN.comap inc₂)) :=
    Algebra.FormallyUnramified.of_equiv (localizationAtPrimeEquivOfEq (R := P) _ _ hcomap2.symm)
  have hF2 : j.fieldRange ≤ IntermediateField.fixedField I := (H j.fieldRange).2 hU2''

  have hU1' : Algebra.FormallyUnramified P (Localization.AtPrime (NN.comap inc₁)) :=
    (H j1.fieldRange).1 (h12'.trans hF2)
  have hz : ∀ z, inc₂ (φ₂ z) ∈ NN ↔ z ∈ q₂ := by
    intro z
    have h1 : φ₂ z ∈ NN.comap inc₂ ↔ φ₂ z ∈ q₂' := by rw [hcomap2]
    refine h1.trans ?_
    change φ₂.symm (φ₂ z) ∈ q₂ ↔ z ∈ q₂
    rw [AlgEquiv.symm_apply_apply]
  let q₁' : Ideal (integralClosureIn P j1.fieldRange) := q₁.comap φ₁.symm.toRingHom
  have : q₁'.IsPrime := Ideal.comap_isPrime _ _
  have hcomap1 : NN.comap inc₁ = q₁' := by
    ext y
    obtain ⟨x, rfl⟩ := φ₁.surjective y
    change inc₁ (φ₁ x) ∈ NN ↔ φ₁.symm (φ₁ x) ∈ q₁
    rw [AlgEquiv.symm_apply_apply, hq x]
    have key : inc₁ (φ₁ x) = inc₂ (φ₂ (Subalgebra.inclusion (integralClosureIn_mono h) x)) :=
      Subtype.ext rfl
    rw [key]
    exact hz _
  have hU1'' : Algebra.FormallyUnramified P (Localization.AtPrime q₁') :=
    Algebra.FormallyUnramified.of_equiv (localizationAtPrimeEquivOfEq (R := P) _ _ hcomap1)

  let q₁'' : Ideal (integralClosureIn P F₁) := q₁'.comap φ₁.symm.symm.toRingHom
  have : q₁''.IsPrime := Ideal.comap_isPrime _ _
  have h3 : Algebra.FormallyUnramified P (Localization.AtPrime q₁'') :=
    formallyUnramified_localization_of_algEquiv φ₁.symm q₁'
  have hq1 : q₁'' = q₁ := by
    ext x
    change φ₁.symm (φ₁.symm.symm x) ∈ q₁ ↔ x ∈ q₁
    rw [AlgEquiv.symm_symm, AlgEquiv.symm_apply_apply]
  exact Algebra.FormallyUnramified.of_equiv (localizationAtPrimeEquivOfEq (R := P) _ _ hq1)

end Foliation.Algebra
