import LargeCharacteristic.Excellent.FormalFibreAux3

noncomputable section

universe u

open IsLocalRing

namespace LargeCharacteristic

namespace Excellent

variable {O : Type u} [CommRing O] [IsLocalRing O] [IsNoetherianRing O]

set_option maxHeartbeats 2000000 in

theorem excFormalFibreRegular_fib (P : Ideal O) [P.IsPrime]
    (y : Ideal (AdicCompletion (maximalIdeal O) O)) [y.IsPrime]
    (hy : y.comap (algebraMap O (AdicCompletion (maximalIdeal O) O)) = P)
    (hG : excFormalFibreAux_GAt O P) :
    IsRegularLocalRing (Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y))) := by
  classical
  have hT : IsRegularRing (TensorProduct O (AdicCompletion (maximalIdeal O) O) P.ResidueField) :=
    hG P.ResidueField (Field.toIsField _)
  have haP : P.map (algebraMap O (Localization.AtPrime y)) ≤ maximalIdeal (Localization.AtPrime y) := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, IsScalarTower.algebraMap_apply O (AdicCompletion (maximalIdeal O) O)
      (Localization.AtPrime y), IsLocalization.AtPrime.to_map_mem_maximal_iff _ y, ← Ideal.mem_comap,
      hy]
    exact hx
  have : Nontrivial (Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y))) :=
    Ideal.Quotient.nontrivial_iff.mpr (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top haP)
  have : IsLocalRing (Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y))) :=
    IsLocalRing.of_surjective' _ Ideal.Quotient.mk_surjective

  let f₁ : AdicCompletion (maximalIdeal O) O →ₐ[O]
      Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y)) :=
    { toRingHom := (Ideal.Quotient.mk _).comp (algebraMap _ (Localization.AtPrime y))
      commutes' := fun x => by
        change Ideal.Quotient.mk _ (algebraMap _ (Localization.AtPrime y)
          (algebraMap O (AdicCompletion (maximalIdeal O) O) x)) = _
        rw [← IsScalarTower.algebraMap_apply, Ideal.Quotient.mk_algebraMap] }
  let f₂ : P.ResidueField →ₐ[O]
      Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y)) :=
    { toRingHom := excFormalFibreAux_rho P y hy
      commutes' := excFormalFibreAux_rho_algebraMap P y hy }
  let φ : TensorProduct O (AdicCompletion (maximalIdeal O) O) P.ResidueField →ₐ[O]
      Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y)) :=
    Algebra.TensorProduct.lift f₁ f₂ fun _ _ => Commute.all _ _
  have hφ : ∀ (d : AdicCompletion (maximalIdeal O) O) (c : P.ResidueField),
      φ (d ⊗ₜ c) = f₁ d * excFormalFibreAux_rho P y hy c := fun d c =>
    Algebra.TensorProduct.lift_tmul _ _ _ d c
  let Q : Ideal (TensorProduct O (AdicCompletion (maximalIdeal O) O) P.ResidueField) :=
    (maximalIdeal _).comap (φ : TensorProduct O (AdicCompletion (maximalIdeal O) O) P.ResidueField →+*
      Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y)))
  have hunitQ : ∀ t : Q.primeCompl, IsUnit (φ (t : TensorProduct O
      (AdicCompletion (maximalIdeal O) O) P.ResidueField)) := fun t => by
    by_contra h
    exact t.2 ((mem_maximalIdeal _).2 h)
  let φQ : Localization.AtPrime Q →+*
      Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y)) :=
    IsLocalization.lift (M := Q.primeCompl) (g := (φ : TensorProduct O
      (AdicCompletion (maximalIdeal O) O) P.ResidueField →+* _)) hunitQ
  have hφQ : ∀ t, φQ (algebraMap _ (Localization.AtPrime Q) t) = φ t := fun t =>
    IsLocalization.lift_eq hunitQ t

  have hunity : ∀ d : y.primeCompl, IsUnit (((algebraMap _ (Localization.AtPrime Q)).comp
      (Algebra.TensorProduct.includeLeftRingHom : AdicCompletion (maximalIdeal O) O →+*
        TensorProduct O (AdicCompletion (maximalIdeal O) O) P.ResidueField)) d) := by
    intro d
    refine IsLocalization.map_units (Localization.AtPrime Q)
      (⟨(d : AdicCompletion (maximalIdeal O) O) ⊗ₜ[O] (1 : P.ResidueField), ?_⟩ : Q.primeCompl)
    change φ _ ∉ maximalIdeal _
    rw [hφ, map_one, mul_one]
    intro hm
    refine (mem_maximalIdeal _).1 hm ?_
    change IsUnit (Ideal.Quotient.mk (P.map (algebraMap O (Localization.AtPrime y)))
      (algebraMap _ (Localization.AtPrime y) (d : AdicCompletion (maximalIdeal O) O)))
    exact (IsLocalization.map_units (Localization.AtPrime y) d).map _
  let σ₀ : Localization.AtPrime y →+* Localization.AtPrime Q :=
    IsLocalization.lift (M := y.primeCompl) hunity
  have hσ₀ : ∀ d, σ₀ (algebraMap _ (Localization.AtPrime y) d) =
      algebraMap _ (Localization.AtPrime Q) (d ⊗ₜ[O] (1 : P.ResidueField)) := fun d =>
    IsLocalization.lift_eq hunity d
  have hO : ∀ x : O, ((algebraMap O (AdicCompletion (maximalIdeal O) O) x) ⊗ₜ[O]
      (1 : P.ResidueField) : TensorProduct O (AdicCompletion (maximalIdeal O) O) P.ResidueField) =
      (1 : AdicCompletion (maximalIdeal O) O) ⊗ₜ[O] algebraMap O P.ResidueField x := by
    intro x
    rw [← Algebra.TensorProduct.algebraMap_apply, Algebra.TensorProduct.algebraMap_apply']
  have hker : P.map (algebraMap O (Localization.AtPrime y)) ≤ RingHom.ker σ₀ := by
    rw [Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, RingHom.mem_ker, IsScalarTower.algebraMap_apply O
      (AdicCompletion (maximalIdeal O) O) (Localization.AtPrime y), hσ₀]
    refine (congrArg _ (hO x)).trans ?_
    rw [(Ideal.algebraMap_residueField_eq_zero).2 hx, TensorProduct.tmul_zero, map_zero]
  let σ : Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y)) →+*
      Localization.AtPrime Q := Ideal.Quotient.lift _ σ₀ hker
  have hσ : ∀ d, σ (f₁ d) = algebraMap _ (Localization.AtPrime Q) (d ⊗ₜ[O] (1 : P.ResidueField)) :=
    fun d => hσ₀ d
  have hσO : ∀ x : O, σ (algebraMap O
      (Localization.AtPrime y ⧸ P.map (algebraMap O (Localization.AtPrime y))) x) =
      algebraMap _ (Localization.AtPrime Q)
        ((1 : AdicCompletion (maximalIdeal O) O) ⊗ₜ[O] algebraMap O P.ResidueField x) := by
    intro x
    rw [IsScalarTower.algebraMap_apply O (Localization.AtPrime y), Ideal.Quotient.algebraMap_eq]
    change σ₀ (algebraMap O (Localization.AtPrime y) x) = _
    have e1 : algebraMap O (Localization.AtPrime y) x = algebraMap (AdicCompletion (maximalIdeal O) O)
        (Localization.AtPrime y) (algebraMap O (AdicCompletion (maximalIdeal O) O) x) :=
      IsScalarTower.algebraMap_apply O (AdicCompletion (maximalIdeal O) O) (Localization.AtPrime y) x
    exact (congrArg σ₀ e1).trans ((hσ₀ _).trans (congrArg _ (hO x)))
  have hσρ : ∀ c : P.ResidueField, σ (excFormalFibreAux_rho P y hy c) =
      algebraMap _ (Localization.AtPrime Q) ((1 : AdicCompletion (maximalIdeal O) O) ⊗ₜ[O] c) := by
    have key : σ.comp (excFormalFibreAux_rho P y hy) =
        (algebraMap _ (Localization.AtPrime Q)).comp
          (Algebra.TensorProduct.includeRight.toRingHom : P.ResidueField →+*
            TensorProduct O (AdicCompletion (maximalIdeal O) O) P.ResidueField) := by
      refine Ideal.Quotient.ringHom_ext (IsLocalization.ringHom_ext P.primeCompl
        (RingHom.ext fun x => ?_))
      change σ (excFormalFibreAux_rho P y hy (algebraMap O P.ResidueField x)) =
        algebraMap _ (Localization.AtPrime Q)
          ((1 : AdicCompletion (maximalIdeal O) O) ⊗ₜ[O] algebraMap O P.ResidueField x)
      rw [excFormalFibreAux_rho_algebraMap, hσO]
    intro c
    exact congrArg (fun F => F c) key
  have h1 : φQ.comp σ = RingHom.id _ := by
    refine Ideal.Quotient.ringHom_ext (IsLocalization.ringHom_ext y.primeCompl
      (RingHom.ext fun d => ?_))
    simp only [RingHom.comp_apply, RingHom.id_apply]
    change φQ (σ (f₁ d)) = f₁ d
    rw [hσ, hφQ, hφ, map_one, mul_one]
  have h2 : σ.comp φQ = RingHom.id _ := by
    refine IsLocalization.ringHom_ext Q.primeCompl (RingHom.ext fun t => ?_)
    simp only [RingHom.comp_apply, RingHom.id_apply, hφQ]
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul d c =>
      have e2 : (d ⊗ₜ[O] c : TensorProduct O (AdicCompletion (maximalIdeal O) O) P.ResidueField) =
          (d ⊗ₜ[O] (1 : P.ResidueField)) * ((1 : AdicCompletion (maximalIdeal O) O) ⊗ₜ[O] c) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      calc σ (φ (d ⊗ₜ[O] c)) = σ (f₁ d * excFormalFibreAux_rho P y hy c) := congrArg σ (hφ d c)
        _ = σ (f₁ d) * σ (excFormalFibreAux_rho P y hy c) := map_mul _ _ _
        _ = algebraMap _ (Localization.AtPrime Q) (d ⊗ₜ[O] (1 : P.ResidueField)) *
            algebraMap _ (Localization.AtPrime Q) ((1 : AdicCompletion (maximalIdeal O) O) ⊗ₜ[O] c) := by
          rw [hσ, hσρ]
        _ = algebraMap _ (Localization.AtPrime Q) (d ⊗ₜ[O] c) := by rw [← map_mul, ← e2]
    | add t₁ t₂ h₁ h₂ =>
      have e3 : φ (t₁ + t₂) = φ t₁ + φ t₂ := map_add φ t₁ t₂
      rw [e3, σ.map_add, h₁, h₂, (algebraMap _ _).map_add]
  exact IsRegularLocalRing.of_ringEquiv (RingEquiv.ofRingHom φQ σ h1 h2)

end Excellent

end LargeCharacteristic

end
