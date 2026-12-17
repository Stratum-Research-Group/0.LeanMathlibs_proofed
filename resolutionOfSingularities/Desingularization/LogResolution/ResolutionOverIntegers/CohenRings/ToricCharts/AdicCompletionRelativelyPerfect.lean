import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.AdicCompletionFrobenius
import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ToricCharts.NoncompleteToricFPair
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
namespace CompletionRelativelyPerfect

variable {p : ℕ} [Fact p.Prime]

noncomputable def algebraMapFrobeniusTwist (B : Type*) (B' : Type*) [CommRing B] [CommRing B'] [CharP B p] [CharP B' p] [Algebra B B'] :
    FrobeniusTwist p B →ₐ[B] FrobeniusTwist p B' :=
  { toRingHom := (algebraMap B B' : FrobeniusTwist p B →+* FrobeniusTwist p B'),
    commutes' := fun b => by
      show algebraMap B B' (frobenius B p (algebraMap B B b)) = frobenius B' p (algebraMap B B' b)
      simp [frobenius_def, map_pow] }

noncomputable def relativeFrobenius (B : Type*) (B' : Type*) [CommRing B] [CommRing B'] [CharP B p] [CharP B' p] [Algebra B B'] :
    TensorProduct B B' (FrobeniusTwist p B) →ₐ[B] FrobeniusTwist p B' :=
  Algebra.TensorProduct.lift
    ({ toRingHom := (frobenius B' p : B' →+* FrobeniusTwist p B'),
       commutes' := fun _ => rfl } : B' →ₐ[B] FrobeniusTwist p B')
    (algebraMapFrobeniusTwist (p := p) B B')
    (fun _ _ => Commute.all _ _)

theorem relativeFrobenius_tmul (B : Type*) (B' : Type*) [CommRing B] [CommRing B'] [CharP B p] [CharP B' p] [Algebra B B']
    (b : B') (a : FrobeniusTwist p B) : relativeFrobenius (p := p) B B' (b ⊗ₜ[B] a) = (b ^ p * algebraMap B B' a : B') := by
  simp only [relativeFrobenius, Algebra.TensorProduct.lift_tmul]
  show frobenius B' p b * algebraMap B B' a = _
  rw [frobenius_def]

theorem algebraMap_comp_frobenius (B : Type*) (B' : Type*) [CommRing B] [CommRing B'] [CharP B p] [CharP B' p] [Algebra B B'] :
    (algebraMap B B').comp (frobenius B p) = (frobenius B' p).comp (algebraMap B B') :=
  RingHom.ext fun x => by simp [frobenius_def, map_pow]

theorem adicCompletion_of_relativeFrobenius_tmul {B : Type*} {B' : Type*} [CommRing B] [CommRing B'] [CharP B p] [CharP B' p] [Algebra B B']
    (J : Ideal B) (b' : B') (x : AdicCompletion J B)
    (hx : AdicCompletion.of J B' b' = AdicCompletion.map J (Algebra.linearMap B B') x) (a : FrobeniusTwist p B) :
    AdicCompletion.of J (FrobeniusTwist p B') (relativeFrobenius (p := p) B B' (b' ⊗ₜ a)) =
      AdicCompletion.map J (algebraMapFrobeniusTwist (p := p) B B').toLinearMap (x • AdicCompletion.of J (FrobeniusTwist p B) a) := by
  rw [map_smul, AdicCompletion.map_of]
  apply AdicCompletion.ext
  intro n
  obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (x.val n)
  have hxn := congrArg (fun z => z.val n) hx
  simp only [AdicCompletion.of_apply, AdicCompletion.map_val_apply, ← hc, LinearMap.reduceModIdeal_apply,
    Submodule.mkQ_apply] at hxn
  have hmem : b' - algebraMap B B' c ∈ (J ^ n).map (algebraMap B B') := by
    have := (Submodule.Quotient.eq _).1 hxn
    rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] at this
    simpa using this
  rw [AdicCompletion.smul_eval, ← hc, AdicCompletion.of_apply, AdicCompletion.of_apply, Submodule.mkQ_apply,
    Submodule.mkQ_apply]
  rw [show (Submodule.Quotient.mk c : B ⧸ (J ^ n • ⊤ : Submodule B B)) •
      (Submodule.Quotient.mk ((algebraMapFrobeniusTwist (p := p) B B').toLinearMap a) :
        FrobeniusTwist p B' ⧸ (J ^ n • ⊤ : Submodule B (FrobeniusTwist p B'))) =
      Submodule.Quotient.mk (c • (algebraMapFrobeniusTwist (p := p) B B').toLinearMap a) from rfl]
  rw [Submodule.Quotient.eq, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
  have key : ((b' - algebraMap B B' c) ^ p * algebraMap B B' a : B') ∈
      (J ^ n).map ((frobenius B' p).comp (algebraMap B B')) :=
    Ideal.mul_mem_right _ _ (pow_mem_map_frobenius_comp _ _ hmem)
  have e : (relativeFrobenius (p := p) B B' (b' ⊗ₜ a) - c • (algebraMapFrobeniusTwist (p := p) B B').toLinearMap a : FrobeniusTwist p B') =
      ((b' - algebraMap B B' c) ^ p * algebraMap B B' a : B') := by
    rw [relativeFrobenius_tmul, Algebra.smul_def]
    show b' ^ p * algebraMap B B' a - frobenius B' p (algebraMap B B' c) * algebraMap B B' a = _
    rw [frobenius_def, sub_pow_char, sub_mul]
  rw [e]
  exact key

theorem isRelativelyPerfect_of_isAdicComplete {B : Type u} {B' : Type u} [CommRing B] [CommRing B'] [CharP B p] [CharP B' p] [Algebra B B']
    [IsNoetherianRing B] (J : Ideal B) (hF : (frobenius B p).Finite)
    (hc : IsAdicComplete (J.map (algebraMap B B')) B')
    (hsurj : ∀ (n : ℕ) (b' : B'), ∃ b : B, b' - algebraMap B B' b ∈ (J.map (algebraMap B B')) ^ n)
    (hinj : ∀ (n : ℕ) (b : B), algebraMap B B' b ∈ (J.map (algebraMap B B')) ^ n → b ∈ J ^ n) :
    IsRelativelyPerfect p B B' := by
  classical
  have : Module.Finite B (FrobeniusTwist p B) := hF
  have hcB : IsAdicComplete J B' :=
    { toIsHausdorff := (IsHausdorff.map_algebraMap_iff (I := J) (S := B')).mp hc.toIsHausdorff,
      toIsPrecomplete := (IsPrecomplete.map_algebraMap_iff (I := J) (S := B')).mp hc.toIsPrecomplete }
  have hc2 : IsAdicComplete (J.map ((frobenius B' p).comp (algebraMap B B'))) B' := by
    refine isAdicComplete_of_cofinal ?_ ?_ hc
    · rw [← Ideal.map_map]; exact map_frobenius_le _
    · intro n
      obtain ⟨N, -, hN⟩ := exists_pow_le_map_frobenius (p := p) J n
      refine ⟨N, ?_⟩
      rw [← Ideal.map_pow, ← Ideal.map_pow, ← algebraMap_comp_frobenius, ← Ideal.map_map]
      exact Ideal.map_mono hN
  have hc2' : IsAdicComplete (J.map (algebraMap B (FrobeniusTwist p B'))) (FrobeniusTwist p B') := hc2
  have hcT : IsAdicComplete J (FrobeniusTwist p B') :=
    { toIsHausdorff := (IsHausdorff.map_algebraMap_iff (I := J) (S := FrobeniusTwist p B')).mp hc2'.toIsHausdorff,
      toIsPrecomplete := (IsPrecomplete.map_algebraMap_iff (I := J) (S := FrobeniusTwist p B')).mp hc2'.toIsPrecomplete }
  let fL : B →ₗ[B] B' := Algebra.linearMap B B'
  let fM : FrobeniusTwist p B →ₗ[B] FrobeniusTwist p B' := (algebraMapFrobeniusTwist (p := p) B B').toLinearMap
  have hβ : Function.Bijective (AdicCompletion.map J fL) := by
    refine ⟨adicCompletion_map_injective J fL fun n b hb => ?_, adicCompletion_map_surjective J fL fun y => ?_⟩
    · rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem, Ideal.map_pow] at hb
      rw [mem_smul_top_self]
      exact hinj n b hb
    · obtain ⟨b, hb⟩ := hsurj 1 y
      refine ⟨b, ?_⟩
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
      rw [pow_one] at hb
      exact hb
  have hδ : Function.Bijective (AdicCompletion.map J fM) := by
    refine ⟨adicCompletion_map_injective J fM fun n a ha => ?_, adicCompletion_map_surjective J fM fun y => ?_⟩
    · rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem] at ha ⊢
      obtain ⟨N, -, hN⟩ := exists_pow_le_map_frobenius (p := p) J n
      have ha' : algebraMap B B' a ∈ ((J ^ n).map (frobenius B p)).map (algebraMap B B') := by
        rw [Ideal.map_map, algebraMap_comp_frobenius]
        exact ha
      exact mem_of_map_mem_of_pow_le (algebraMap B B') J hsurj hinj hN ha'
    · obtain ⟨N, -, hN⟩ := exists_pow_le_map_frobenius (p := p) J 1
      rw [pow_one] at hN
      obtain ⟨b, hb⟩ := hsurj N y
      refine ⟨b, ?_⟩
      rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
      have hle : J.map (algebraMap B B') ^ N ≤ J.map ((frobenius B' p).comp (algebraMap B B')) := by
        rw [← Ideal.map_pow, ← algebraMap_comp_frobenius, ← Ideal.map_map]
        exact Ideal.map_mono hN
      exact hle hb
  have hα : Function.Bijective (AdicCompletion.of J B') := AdicCompletion.of_bijective (I := J) (M := B')
  have hε : Function.Bijective (AdicCompletion.of J (FrobeniusTwist p B')) :=
    AdicCompletion.of_bijective (I := J) (M := FrobeniusTwist p B')
  have hγ := AdicCompletion.ofTensorProduct_bijective_of_finite_of_isNoetherian J (FrobeniusTwist p B)
  let eα : B' ≃ₗ[B] AdicCompletion J B' := LinearEquiv.ofBijective (AdicCompletion.of J B') hα
  let eβ : AdicCompletion J B ≃ₗ[B] AdicCompletion J B' :=
    LinearEquiv.ofBijective ((AdicCompletion.map J fL).restrictScalars B) hβ
  let e : B' ≃ₗ[B] AdicCompletion J B := eα.trans eβ.symm
  have he : ∀ b', AdicCompletion.of J B' b' = AdicCompletion.map J fL (e b') := fun b' =>
    (eβ.apply_symm_apply (eα b')).symm
  let τ := TensorProduct.congr e (LinearEquiv.refl B (FrobeniusTwist p B))
  have hsq : ∀ t, AdicCompletion.of J (FrobeniusTwist p B') (relativeFrobenius (p := p) B B' t) =
      AdicCompletion.map J fM (AdicCompletion.ofTensorProduct J (FrobeniusTwist p B) (τ t)) := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul b' a =>
      rw [TensorProduct.congr_tmul, AdicCompletion.ofTensorProduct_tmul]
      exact adicCompletion_of_relativeFrobenius_tmul J b' (e b') (he b') a
    | add x y hx hy => rw [map_add, map_add, map_add, map_add, map_add, hx, hy]
  refine ⟨(relativeFrobenius (p := p) B B').toRingHom, fun b a => relativeFrobenius_tmul B B' b a, ?_⟩
  have hcomp : Function.Bijective (⇑(AdicCompletion.of J (FrobeniusTwist p B')) ∘ ⇑(relativeFrobenius (p := p) B B')) := by
    have h : (⇑(AdicCompletion.of J (FrobeniusTwist p B')) ∘ ⇑(relativeFrobenius (p := p) B B')) =
        ⇑(AdicCompletion.map J fM) ∘ ⇑(AdicCompletion.ofTensorProduct J (FrobeniusTwist p B)) ∘ ⇑τ := funext hsq
    rw [h]
    exact hδ.comp (hγ.comp τ.bijective)
  exact (Function.Bijective.of_comp_iff' hε _).1 hcomp

theorem adicCompletionIsRelPerf (p : ℕ) [Fact p.Prime] : AdicCompletionIsRelativelyPerfect.{u} p :=
  fun _ _ _ _ _ _ _ _ J hF hc hsurj hinj => isRelativelyPerfect_of_isAdicComplete J hF hc hsurj hinj

end CompletionRelativelyPerfect
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.LogRegularToricCharts
