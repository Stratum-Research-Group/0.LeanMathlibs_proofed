import Mathlib

namespace Foliation.Curves.Local.ThickTowers

open Polynomial

section Core

variable {R : Type*} {E : Type*} {A : Type*} {M : Type*}
  [CommRing R] [Field E] [Field A] [Algebra E A] [Algebra R A]
  [AddCommGroup M] [Module A M] [Module R M]

theorem derivation_aeval_eq_derivative_smul_of_kills_field (D : Derivation R A M) (h : ∀ c : E, D (algebraMap E A c) = 0)
    (a : A) (p : E[X]) :
    D (aeval a p) = aeval a (derivative p) • D a := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_smul]
  | monomial n c =>
    rw [aeval_monomial, derivative_monomial, aeval_monomial, D.leibniz, h, smul_zero, add_zero,
      D.leibniz_pow, _root_.map_mul, _root_.map_natCast]
    rw [← Nat.cast_smul_eq_nsmul A, mul_smul, mul_smul]

theorem derivation_eq_zero_of_isAlgebraic_of_kills_field [CharZero E] (D : Derivation R A M)
    (h : ∀ c : E, D (algebraMap E A c) = 0) {a : A} (ha : IsAlgebraic E a) : D a = 0 := by
  have h0 := derivation_aeval_eq_derivative_smul_of_kills_field D h a (minpoly E a)
  rw [minpoly.aeval, _root_.map_zero] at h0
  have hsep : (minpoly E a).Separable :=
    PerfectField.separable_of_irreducible (minpoly.irreducible ha.isIntegral)
  exact (smul_eq_zero.mp h0.symm).resolve_left (hsep.aeval_derivative_ne_zero (minpoly.aeval E a))

theorem derivation_eq_zero_on_adjoin_of_kills_field (D : Derivation R A M) (h : ∀ c : E, D (algebraMap E A c) = 0)
    (S : Set A) (hS : ∀ s ∈ S, D s = 0) : ∀ z ∈ IntermediateField.adjoin E S, D z = 0 := by
  let K : IntermediateField E A :=
    { carrier := {z | D z = 0}
      mul_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        show D (a * b) = 0
        rw [D.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
      one_mem' := D.map_one_eq_zero
      add_mem' := fun {a b} (ha : D a = 0) (hb : D b = 0) => by
        show D (a + b) = 0
        rw [_root_.map_add, ha, hb, add_zero]
      zero_mem' := _root_.map_zero D
      algebraMap_mem' := h
      inv_mem' := fun a (ha : D a = 0) => by
        show D a⁻¹ = 0
        rw [D.leibniz_inv, ha, smul_zero] }
  exact fun z hz => (IntermediateField.adjoin_le_iff.mpr hS : IntermediateField.adjoin E S ≤ K) hz

end Core

section Ambient

variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω]

def fieldOfConstants (θ : Derivation k Ω Ω) : IntermediateField k Ω where
  carrier := {z | θ z = 0}
  mul_mem' := fun {a b} (ha : θ a = 0) (hb : θ b = 0) => by
    show θ (a * b) = 0
    rw [θ.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := θ.map_one_eq_zero
  add_mem' := fun {a b} (ha : θ a = 0) (hb : θ b = 0) => by
    show θ (a + b) = 0
    rw [_root_.map_add, ha, hb, add_zero]
  zero_mem' := _root_.map_zero θ
  algebraMap_mem' := fun c => θ.map_algebraMap c
  inv_mem' := fun a (ha : θ a = 0) => by
    show θ a⁻¹ = 0
    rw [θ.leibniz_inv, ha, smul_zero]

theorem mem_fieldOfConstants {θ : Derivation k Ω Ω} {z : Ω} : z ∈ fieldOfConstants θ ↔ θ z = 0 := Iff.rfl

variable [CharZero Ω]

theorem derivation_eq_zero_of_isAlgebraic_over_killed_subfield (θ : Derivation k Ω Ω) (F : IntermediateField k Ω)
    (hF : ∀ a ∈ F, θ a = 0) {z : Ω} (hz : IsAlgebraic F z) : θ z = 0 := by
  have : CharZero F := (algebraMap F Ω).charZero
  exact derivation_eq_zero_of_isAlgebraic_of_kills_field (E := F) θ (fun c => hF c c.2) hz

theorem derivation_eq_zero_on_algebraicClosure_of_killed_subfield (θ : Derivation k Ω Ω) (F : IntermediateField k Ω)
    (hF : ∀ a ∈ F, θ a = 0) : ∀ z ∈ algebraicClosure F Ω, θ z = 0 := fun _ hz =>
  derivation_eq_zero_of_isAlgebraic_over_killed_subfield θ F hF (mem_algebraicClosure_iff.mp hz)

theorem mem_fieldOfConstants_of_isAlgebraic (θ : Derivation k Ω Ω) {z : Ω}
    (hz : IsAlgebraic (fieldOfConstants θ) z) : z ∈ fieldOfConstants θ :=
  derivation_eq_zero_of_isAlgebraic_over_killed_subfield θ (fieldOfConstants θ) (fun _ h => h) hz

theorem derivation_eq_zero_of_isAlgebraic_over_adjoin (θ : Derivation k Ω Ω) (F : IntermediateField k Ω)
    (hF : ∀ a ∈ F, θ a = 0) (S : Set Ω) (hS : ∀ s ∈ S, θ s = 0) {z : Ω}
    (hz : IsAlgebraic (IntermediateField.adjoin F S) z) : θ z = 0 := by
  have : CharZero (IntermediateField.adjoin F S) := (algebraMap _ Ω).charZero
  exact derivation_eq_zero_of_isAlgebraic_of_kills_field (E := IntermediateField.adjoin F S) θ
    (fun c => derivation_eq_zero_on_adjoin_of_kills_field (E := F) θ (fun c => hF c c.2) S hS c c.2) hz

theorem derivation_eq_zero_of_isAlgebraic_over_sup_adjoin_range {m : ℕ} (θ : Derivation k Ω Ω) (F : IntermediateField k Ω)
    (hF : ∀ a ∈ F, θ a = 0) (y : Fin m → Ω) (hy : ∀ i, θ (y i) = 0) {z : Ω}
    (hz : IsAlgebraic (F ⊔ IntermediateField.adjoin k (Set.range y) : IntermediateField k Ω) z) :
    θ z = 0 := by
  have hle : F ⊔ IntermediateField.adjoin k (Set.range y) ≤ fieldOfConstants θ :=
    sup_le (fun a ha => hF a ha)
      (IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact hy i))
  exact derivation_eq_zero_of_isAlgebraic_over_killed_subfield θ _ (fun a ha => hle ha) hz

theorem derivation_eq_of_isAlgebraic_over_adjoin (θ₁ θ₂ : Derivation k Ω Ω) (F : IntermediateField k Ω)
    (hF : ∀ a ∈ F, θ₁ a = θ₂ a) (S : Set Ω) (hS : ∀ s ∈ S, θ₁ s = θ₂ s) {z : Ω}
    (hz : IsAlgebraic (IntermediateField.adjoin F S) z) : θ₁ z = θ₂ z := by
  have := derivation_eq_zero_of_isAlgebraic_over_adjoin (θ₁ - θ₂) F (fun a ha => by simp [hF a ha]) S
    (fun s hs => by simp [hS s hs]) hz
  simpa [sub_eq_zero] using this

theorem derivation_eq_of_isAlgebraic_over_sup_adjoin_range {m : ℕ} (θ₁ θ₂ : Derivation k Ω Ω) (F : IntermediateField k Ω)
    (hF : ∀ a ∈ F, θ₁ a = θ₂ a) (y : Fin m → Ω) (hy : ∀ i, θ₁ (y i) = θ₂ (y i)) {z : Ω}
    (hz : IsAlgebraic (F ⊔ IntermediateField.adjoin k (Set.range y) : IntermediateField k Ω) z) :
    θ₁ z = θ₂ z := by
  have := derivation_eq_zero_of_isAlgebraic_over_sup_adjoin_range (θ₁ - θ₂) F (fun a ha => by simp [hF a ha]) y
    (fun i => by simp [hy i]) hz
  simpa [sub_eq_zero] using this

end Ambient

open IntermediateField

theorem isScalarTower_left_of_module_tower (R S T M : Type*) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [AddCommGroup M] [Module T M] [Module S M] [IsScalarTower S T M]
    [Module R M] [IsScalarTower R T M] : IsScalarTower R S M := by
  refine ⟨fun r f m => ?_⟩
  calc (r • f) • m = (algebraMap S T (r • f)) • m := (algebraMap_smul T _ m).symm
    _ = (r • algebraMap S T f) • m := by
        rw [Algebra.smul_def, _root_.map_mul, ← IsScalarTower.algebraMap_apply R S T, Algebra.smul_def]
    _ = r • (algebraMap S T f • m) := smul_assoc _ _ _
    _ = r • f • m := by rw [algebraMap_smul]

theorem exists_derivation_extend_of_formallyEtale {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T] [Algebra.FormallyEtale S T]
    [AddCommGroup M] [Module T M] [Module S M] [IsScalarTower S T M]
    [Module R M] [IsScalarTower R T M] (D : Derivation R S M) :
    ∃ D' : Derivation R T M, D'.compAlgebraMap S = D := by
  have := isScalarTower_left_of_module_tower R S T M
  let e := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale R S T
  let l : Ω[T⁄R] →ₗ[T] M :=
    (LinearMap.liftBaseChange T D.liftKaehlerDifferential) ∘ₗ e.symm.toLinearMap
  refine ⟨l.compDer (KaehlerDifferential.D R T), ?_⟩
  ext c
  simp [l, e, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

theorem exists_derivation_ratFunc_X_eq_one (F : Type*) [Field F] :
    ∃ D : Derivation F (RatFunc F) (RatFunc F), D RatFunc.X = 1 := by
  have : Algebra.FormallyEtale F[X] (RatFunc F) :=
    Algebra.FormallyEtale.of_isLocalization (nonZeroDivisors F[X])
  let D0 : Derivation F F[X] (RatFunc F) :=
    (Algebra.linearMap F[X] (RatFunc F)).compDer (Polynomial.derivative' (R := F))
  obtain ⟨D, hD⟩ := exists_derivation_extend_of_formallyEtale (R := F) (S := F[X]) (T := RatFunc F) (M := RatFunc F) D0
  refine ⟨D, ?_⟩
  have := congrArg (fun d : Derivation F F[X] (RatFunc F) => d X) hD
  simp only [Derivation.compAlgebraMap_apply] at this
  rw [← RatFunc.algebraMap_X, this]
  simp [D0]

section Ambient
variable {k Ω : Type*} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω]

theorem existsUnique_derivation_extend_to_algebraicClosure (F : IntermediateField k Ω) (D : Derivation k F Ω) :
    ∃! D' : Derivation k (algebraicClosure F Ω) Ω, D'.compAlgebraMap F = D := by
  have : CharZero F := (algebraMap F Ω).charZero
  have : Algebra.FormallyEtale F (algebraicClosure F Ω) := Algebra.FormallyEtale.of_isSeparable _ _
  have : IsScalarTower k (algebraicClosure F Ω) Ω := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  obtain ⟨D', hD'⟩ := exists_derivation_extend_of_formallyEtale (R := k) (S := F) (T := algebraicClosure F Ω) (M := Ω) D
  refine ⟨D', hD', fun D'' hD'' => ?_⟩
  have hk : ∀ c : F, (D'' - D') (algebraMap F (algebraicClosure F Ω) c) = 0 := fun c => by
    have := congrArg (fun d : Derivation k F Ω => d c) (hD''.trans hD'.symm)
    simpa [sub_eq_zero] using this
  rw [← sub_eq_zero]
  ext a
  simpa using derivation_eq_zero_of_isAlgebraic_of_kills_field (D'' - D') hk (Algebra.IsAlgebraic.isAlgebraic a)

theorem exists_derivation_transport_algEquiv {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] (e : A ≃ₐ[R] B) (D : Derivation R A A) :
    ∃ D' : Derivation R B B, ∀ a, D' (e a) = e (D a) := by
  let D' : Derivation R B B :=
    { toLinearMap := e.toLinearMap ∘ₗ D.toLinearMap ∘ₗ e.symm.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by simp [Derivation.leibniz, smul_eq_mul] }
  exact ⟨D', fun a => by
    change e (D (e.symm (e a))) = _
    rw [e.symm_apply_apply]⟩

theorem mem_adjoin_adjoinSimple_gen (F : Type*) [Field F] [Algebra F Ω] (w : Ω) (c : F⟮w⟯) :
    c ∈ IntermediateField.adjoin F {IntermediateField.AdjoinSimple.gen F w} := by
  have h1 : (c : Ω) ∈ (IntermediateField.adjoin F
      {IntermediateField.AdjoinSimple.gen F w}).map (F⟮w⟯).val := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    simp
  obtain ⟨y, hy, hyc⟩ := h1
  have : y = c := Subtype.ext hyc
  exact this ▸ hy

theorem existsUnique_derivation_gen_eq_one_of_transcendental (F : Type*) [Field F] [CharZero F] [Algebra F Ω] (w : Ω)
    (hw : Transcendental F w) :
    ∃! δ : Derivation F (algebraicClosure F⟮w⟯ Ω) (algebraicClosure F⟮w⟯ Ω),
      δ (algebraMap F⟮w⟯ _ (AdjoinSimple.gen F w)) = 1 := by
  have : CharZero F⟮w⟯ := (algebraMap F⟮w⟯ Ω).charZero
  have : Algebra.IsAlgebraic F⟮w⟯ (algebraicClosure F⟮w⟯ Ω) := inferInstance
  have : Algebra.IsSeparable F⟮w⟯ (algebraicClosure F⟮w⟯ Ω) :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale F⟮w⟯ (algebraicClosure F⟮w⟯ Ω) :=
    Algebra.FormallyEtale.of_isSeparable _ _
  have : IsScalarTower F (algebraicClosure F⟮w⟯ Ω) Ω := IsScalarTower.of_algebraMap_eq (fun x => rfl)
  obtain ⟨D0, hD0⟩ := exists_derivation_ratFunc_X_eq_one F
  have heX : RatFunc.algEquivOfTranscendental w hw RatFunc.X = AdjoinSimple.gen F w := by
    apply Subtype.ext; simp
  obtain ⟨δK, hδK⟩ := exists_derivation_transport_algEquiv (RatFunc.algEquivOfTranscendental w hw) D0
  have hδKw : δK (AdjoinSimple.gen F w) = 1 := by
    rw [← heX, hδK, hD0, _root_.map_one]
  let δKL : Derivation F F⟮w⟯ (algebraicClosure F⟮w⟯ Ω) :=
    (Algebra.linearMap F⟮w⟯ (algebraicClosure F⟮w⟯ Ω)).compDer δK
  obtain ⟨δ, hδ⟩ := exists_derivation_extend_of_formallyEtale (R := F) (S := F⟮w⟯) (T := algebraicClosure F⟮w⟯ Ω)
    (M := algebraicClosure F⟮w⟯ Ω) δKL
  have hw1 : δ (algebraMap F⟮w⟯ (algebraicClosure F⟮w⟯ Ω) (AdjoinSimple.gen F w)) = 1 := by
    have := congrArg (fun d : Derivation F F⟮w⟯ (algebraicClosure F⟮w⟯ Ω) =>
      d (AdjoinSimple.gen F w)) hδ
    simp only [Derivation.compAlgebraMap_apply] at this
    rw [this]
    show (Algebra.linearMap F⟮w⟯ (algebraicClosure F⟮w⟯ Ω)) (δK (AdjoinSimple.gen F w)) = 1
    rw [hδKw, Algebra.linearMap_apply, _root_.map_one]
  refine ⟨δ, hw1, fun δ' hδ' => ?_⟩
  have hK : ∀ c : F⟮w⟯, (δ' - δ) (algebraMap F⟮w⟯ (algebraicClosure F⟮w⟯ Ω) c) = 0 := by
    intro c
    let Dc : Derivation F F⟮w⟯ (algebraicClosure F⟮w⟯ Ω) := (δ' - δ).compAlgebraMap F⟮w⟯
    have hg : Dc (AdjoinSimple.gen F w) = 0 := by
      rw [Derivation.compAlgebraMap_apply, Derivation.coe_sub, Pi.sub_apply, hδ', hw1, sub_self]
    have := derivation_eq_zero_on_adjoin_of_kills_field (E := F) Dc (fun a => Dc.map_algebraMap a) {AdjoinSimple.gen F w}
      (fun s hs => by rw [Set.mem_singleton_iff.mp hs]; exact hg) c (mem_adjoin_adjoinSimple_gen F w c)
    rwa [Derivation.compAlgebraMap_apply] at this
  rw [← sub_eq_zero]
  refine Derivation.ext fun a => ?_
  rw [Derivation.zero_apply]
  exact derivation_eq_zero_of_isAlgebraic_of_kills_field (δ' - δ) hK (Algebra.IsAlgebraic.isAlgebraic a)

theorem existsUnique_derivation_gen_eq_one_of_transcendental_intermediateField (F : IntermediateField k Ω) (w : Ω) (hw : Transcendental F w) :
    ∃! δ : Derivation F (algebraicClosure F⟮w⟯ Ω) (algebraicClosure F⟮w⟯ Ω),
      δ (algebraMap F⟮w⟯ _ (AdjoinSimple.gen F w)) = 1 := by
  have : CharZero F := (algebraMap F Ω).charZero
  exact existsUnique_derivation_gen_eq_one_of_transcendental F w hw

end Ambient

section TrBasis

theorem derivation_eq_of_eqOn_transcendenceBasis {R F F' M ι : Type*} [CommRing R] [Field F] [Field F'] [CharZero F]
    [Algebra F F'] [Algebra R F'] [AddCommGroup M] [Module F' M] [Module R M]
    (b : ι → F') (hb : IsTranscendenceBasis F b) (D₁ D₂ : Derivation R F' M)
    (hF : ∀ c : F, D₁ (algebraMap F F' c) = D₂ (algebraMap F F' c))
    (hbD : ∀ i, D₁ (b i) = D₂ (b i)) : D₁ = D₂ := by
  have : Algebra.IsAlgebraic (IntermediateField.adjoin F (Set.range b)) F' := hb.isAlgebraic_field
  have : CharZero (IntermediateField.adjoin F (Set.range b)) :=
    charZero_of_injective_algebraMap (algebraMap F _).injective
  have hE : ∀ c : IntermediateField.adjoin F (Set.range b),
      (D₁ - D₂) (algebraMap (IntermediateField.adjoin F (Set.range b)) F' c) = 0 := fun c =>
    derivation_eq_zero_on_adjoin_of_kills_field (E := F) (D₁ - D₂) (fun c => by simp [hF c]) (Set.range b)
      (by rintro _ ⟨i, rfl⟩; simp [hbD i]) _ c.2
  rw [← sub_eq_zero]
  refine Derivation.ext fun a => ?_
  rw [Derivation.zero_apply]
  exact derivation_eq_zero_of_isAlgebraic_of_kills_field (D₁ - D₂) hE (Algebra.IsAlgebraic.isAlgebraic a)

theorem derivation_eq_of_eqOn_transcendenceBasis_intermediateField {k Ω ι : Type*} [Field k] [Field Ω] [Algebra k Ω] [CharZero Ω]
    (L : IntermediateField k Ω) (b : ι → L) (hb : IsTranscendenceBasis k b)
    (D₁ D₂ : Derivation k L Ω) (hbD : ∀ i, D₁ (b i) = D₂ (b i)) : D₁ = D₂ := by
  have : CharZero k := (algebraMap k Ω).charZero
  exact derivation_eq_of_eqOn_transcendenceBasis b hb D₁ D₂ (fun c => by simp) hbD

end TrBasis

end Foliation.Curves.Local.ThickTowers
