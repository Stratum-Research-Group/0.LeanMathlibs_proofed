import Foliation.Algebra.InertiaFieldCriterionStatement

universe u

namespace Foliation.Algebra

section

open IsLocalRing

theorem algHom_eq_of_formallyUnramified {R A C : Type*} [CommRing R] [CommRing A] [CommRing C]
    [Algebra R A] [Algebra R C] [IsNoetherianRing C] [IsLocalRing C]
    (q : Ideal A) [q.IsPrime] (hU : Algebra.FormallyUnramified R (Localization.AtPrime q))
    (f g : A →ₐ[R] C) (hf : ∀ a ∉ q, IsUnit (f a)) (hg : ∀ a ∉ q, IsUnit (g a))
    (hfg : ∀ a, f a - g a ∈ maximalIdeal C) : f = g := by
  let f' : Localization.AtPrime q →ₐ[R] C :=
    IsLocalization.liftAlgHom (M := q.primeCompl) (f := f) (fun y => hf y y.2)
  let g' : Localization.AtPrime q →ₐ[R] C :=
    IsLocalization.liftAlgHom (M := q.primeCompl) (f := g) (fun y => hg y y.2)
  have hf' : ∀ a, f' (algebraMap A _ a) = f a := fun a => IsLocalization.lift_eq _ _
  have hg' : ∀ a, g' (algebraMap A _ a) = g a := fun a => IsLocalization.lift_eq _ _
  have h1 : (Ideal.Quotient.mk (maximalIdeal C)).comp (f' : Localization.AtPrime q →+* C) =
      (Ideal.Quotient.mk (maximalIdeal C)).comp (g' : Localization.AtPrime q →+* C) := by
    apply IsLocalization.ringHom_ext q.primeCompl
    ext a
    simp only [RingHom.comp_apply, AlgHom.coe_toRingHom, hf', hg']
    exact Ideal.Quotient.eq.2 (hfg a)
  have key : f' = g' :=
    @Algebra.FormallyUnramified.ext_of_iInf R _ _ _ _ C _ _ (maximalIdeal C) hU
      (Ideal.iInf_pow_eq_bot_of_isLocalRing _ (maximalIdeal.isMaximal C).ne_top) f' g'
      (fun x => RingHom.congr_fun h1 x)
  ext a
  rw [← hf', ← hg', key]

variable {P F N : Type u} [CommRing P] [IsDomain P] [IsIntegrallyClosed P] [Field F] [Field N]
  [Algebra P F] [IsFractionRing P F] [Algebra F N] [Algebra P N] [IsScalarTower P F N]

noncomputable def galoisRestrictIntegralClosure (σ : N ≃ₐ[F] N) : integralClosure P N →ₐ[P] integralClosure P N :=
  ((σ.toAlgHom.restrictScalars P).comp (integralClosure P N).val).codRestrict
    (integralClosure P N)
    (fun x => (mem_integralClosure_iff P N).2 (((mem_integralClosure_iff P N).1 x.2).map
      (σ.toAlgHom.restrictScalars P)))

@[simp] lemma galoisRestrictIntegralClosure_apply (σ : N ≃ₐ[F] N) (x : integralClosure P N) :
    ((galoisRestrictIntegralClosure σ x : integralClosure P N) : N) = σ (x : N) := rfl

lemma exists_ne_zero_isIntegral_smul [FiniteDimensional F N] (x : N) :
    ∃ y : P, y ≠ 0 ∧ IsIntegral P (y • x) := by
  have hx : IsAlgebraic P x :=
    (IsFractionRing.isAlgebraic_iff P F N).2 (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨y, hy, hint⟩ := hx.exists_integral_multiple
  exact ⟨y, hy, hint⟩

theorem le_inertiaField_of_formallyUnramified [IsNoetherianRing P] [FiniteDimensional F N] [IsGalois F N]
    (NN : Ideal (integralClosure P N)) [NN.IsPrime]
    (I : Subgroup (N ≃ₐ[F] N))
    (hI : ∀ σ : N ≃ₐ[F] N, σ ∈ I ↔
      ∀ x y : integralClosure P N, (y : N) = σ (x : N) → y - x ∈ NN)
    (F' : IntermediateField F N)
    (hU : Algebra.FormallyUnramified P (Localization.AtPrime (NN.comap
          (Subalgebra.inclusion (inf_le_left : integralClosureIn P F' ≤ integralClosure P N))))) :
    F' ≤ IntermediateField.fixedField I := by
  let B := integralClosure P N
  let incl := Subalgebra.inclusion (inf_le_left : integralClosureIn P F' ≤ integralClosure P N)
  let q := NN.comap incl
  have : IsNoetherianRing B := IsIntegralClosure.isNoetherianRing P F N B
  let C := Localization.AtPrime NN
  have : IsNoetherianRing C := IsLocalization.isNoetherianRing NN.primeCompl C this
  intro x hx
  rw [IntermediateField.mem_fixedField_iff]
  intro σ hσ
  have hσB : ∀ b : B, galoisRestrictIntegralClosure σ b - b ∈ NN := fun b => (hI σ).1 hσ b _ rfl
  have hfix : ∀ b : integralClosureIn P F', σ (b : N) = b := by
    let f : integralClosureIn P F' →ₐ[P] C := (IsScalarTower.toAlgHom P B C).comp incl
    let g : integralClosureIn P F' →ₐ[P] C :=
      ((IsScalarTower.toAlgHom P B C).comp (galoisRestrictIntegralClosure σ)).comp incl
    have key : f = g := by
      refine algHom_eq_of_formallyUnramified q hU f g ?_ ?_ ?_
      · intro a ha
        exact (IsLocalization.AtPrime.isUnit_to_map_iff C NN (incl a)).2 ha
      · intro a ha
        refine (IsLocalization.AtPrime.isUnit_to_map_iff C NN (galoisRestrictIntegralClosure σ (incl a))).2 ?_
        intro hmem
        apply ha
        show incl a ∈ NN
        have := NN.sub_mem hmem (hσB (incl a))
        simpa using this
      · intro a
        change algebraMap B C (incl a) - algebraMap B C (galoisRestrictIntegralClosure σ (incl a)) ∈ _
        rw [← map_sub, IsLocalization.AtPrime.to_map_mem_maximal_iff C NN]
        have := NN.neg_mem_iff.2 (hσB (incl a))
        simpa using this
    intro b
    have h1 : algebraMap B C (incl b) = algebraMap B C (galoisRestrictIntegralClosure σ (incl b)) :=
      congrArg (fun φ => φ b) key
    have hinj : Function.Injective (algebraMap B C) :=
      IsLocalization.injective C (Ideal.primeCompl_le_nonZeroDivisors NN)
    have h2 := congrArg Subtype.val (hinj h1)
    exact h2.symm
  obtain ⟨y, hy, hint⟩ := exists_ne_zero_isIntegral_smul (P := P) (F := F) x
  have hyx : y • x ∈ integralClosureIn P F' := by
    refine mem_integralClosureIn.2 ⟨hint, ?_⟩
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply P F N]
    exact F'.mul_mem (F'.algebraMap_mem _) hx
  have h3 := hfix ⟨y • x, hyx⟩
  simp only [Algebra.smul_def, map_mul] at h3
  have hyF : σ (algebraMap P N y) = algebraMap P N y := by
    rw [IsScalarTower.algebraMap_apply P F N, AlgEquiv.commutes]
  rw [hyF] at h3
  have hy' : algebraMap P N y ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply P F N]
    exact (map_ne_zero _).2 ((map_ne_zero_iff _ (IsFractionRing.injective P F)).2 hy)
  exact mul_left_cancel₀ hy' h3

end

end Foliation.Algebra
