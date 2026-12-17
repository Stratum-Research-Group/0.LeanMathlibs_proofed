import Foliation.Curves.GlobalStep.JoinInequalityHypotheses
import Foliation.Curves.GlobalStep.PhiNonnegOnNormalisation
import Foliation.Algebra.DerivationAlgebraicExtension

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Foliation.Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Foliation.Compat.Algebra Foliation.Compat.Patching Foliation.Statement.CompleteModels Foliation.Curves.GlobalStep

universe u

section Aux

theorem isIntegral_map_of_algebraMap_comp_eq {R S T T' : Type*} [CommRing R] [CommRing S] [CommRing T] [CommRing T'] [Algebra R T]
    [Algebra S T'] (f : R →+* S) (φ : T →+* T') (hf : ∀ r, algebraMap S T' (f r) = φ (algebraMap R T r)) {x : T}
    (h : IsIntegral R x) : IsIntegral S (φ x) := by
  obtain ⟨p, hp, hev⟩ := h
  refine ⟨p.map f, hp.map f, ?_⟩
  rw [Polynomial.eval₂_map]
  have e : (algebraMap S T').comp f = φ.comp (algebraMap R T) := RingHom.ext hf
  rw [e, ← Polynomial.hom_eval₂, hev, map_zero]

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

theorem mem_normalization_iff_isIntegral {S : Subalgebra k K} {x : K} : x ∈ normalization S ↔ IsIntegral S x := by
  constructor
  · intro hx
    have hle : normalization S ≤ (integralClosure S K).restrictScalars k := by
      unfold normalization
      rw [Algebra.adjoin_le_iff]
      intro y hy; exact hy
    exact hle hx
  · intro hx; exact Algebra.subset_adjoin hx

def subfieldOfFractions {L : Type*} [Field L] [Algebra k L] (B : Subalgebra k L) : Subfield L where
  carrier := {x | ∃ a ∈ B, ∃ b ∈ B, b ≠ 0 ∧ x = a / b}
  mul_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨a * c, B.mul_mem ha hc, b * d, B.mul_mem hb hd, mul_ne_zero hb0 hd0, by rw [div_mul_div_comm]⟩
  one_mem' := ⟨1, B.one_mem, 1, B.one_mem, one_ne_zero, by rw [div_one]⟩
  add_mem' := by
    rintro _ _ ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    refine ⟨a * d + b * c, B.add_mem (B.mul_mem ha hd) (B.mul_mem hb hc), b * d, B.mul_mem hb hd,
      mul_ne_zero hb0 hd0, ?_⟩
    field_simp
  zero_mem' := ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by rw [zero_div]⟩
  neg_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    exact ⟨-a, B.neg_mem ha, b, hb, hb0, by rw [neg_div]⟩
  inv_mem' := by
    rintro _ ⟨a, ha, b, hb, hb0, rfl⟩
    by_cases ha0 : a = 0
    · exact ⟨0, B.zero_mem, 1, B.one_mem, one_ne_zero, by rw [ha0, zero_div, inv_zero, zero_div]⟩
    · exact ⟨b, hb, a, ha, ha0, by rw [inv_div]⟩

theorem integralClosure_restrictScalars_fg_of_isAffineChart [Desingularization.PerfectBaseField k] {L : Type u} [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    [FiniteDimensional K L] [CharZero K] {A : Subalgebra k K} (hA : IsAffineChart A) :
    ((integralClosure A L).restrictScalars k).FG := by
  obtain ⟨hnoe, hfr, hic, hft⟩ := (ChartProperties.subalgebraSpectrumProperties k).chart hA
  let C := integralClosure A L
  letI : CommRing A := A.toCommRing
  letI : CommRing C := C.toCommRing
  letI aAC : Algebra A C := C.algebra
  letI aCL : Algebra C L := C.toAlgebra
  let aAL : Algebra A L := inferInstance
  letI : @IsScalarTower A C L aAC.toSMul aCL.toSMul aAL.toSMul :=
    @IsScalarTower.of_algebraMap_eq A C L A.toCommSemiring C.toCommSemiring inferInstance
      aAC aCL aAL (fun _ => rfl)
  letI : IsIntegralClosure C A L := integralClosure.isIntegralClosure A L
  have : Module.Finite A C := IsIntegralClosure.finite A K L C
  have h2 : Algebra.FiniteType k (integralClosure A L) := Algebra.FiniteType.trans hft inferInstance
  let eq : (integralClosure A L) ≃ₐ[k] ((integralClosure A L).restrictScalars k) :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩, left_inv := fun _ => rfl,
      right_inv := fun _ => rfl, map_mul' := fun _ _ => rfl, map_add' := fun _ _ => rfl,
      commutes' := fun _ => rfl }
  exact (Subalgebra.fg_iff_finiteType _).2 (Algebra.FiniteType.equiv h2 eq)

theorem isIntegral_mul_algebraMap_of_pow_eq_div {L : Type u} [Field L] [Algebra K L] {A : Subalgebra k K} {m : ℕ} (hm : 0 < m) {y : L} {a b : K}
    (ha : a ∈ A) (hb : b ∈ A) (hb0 : b ≠ 0) (hy : y ^ m = algebraMap K L (a / b)) :
    IsIntegral A (y * algebraMap K L b) := by
  apply IsIntegral.of_pow hm
  have hab : a * b ^ (m - 1) ∈ A := A.mul_mem ha (A.pow_mem hb _)
  have e : (y * algebraMap K L b) ^ m = algebraMap A L ⟨a * b ^ (m - 1), hab⟩ := by
    rw [mul_pow, hy, ← map_pow, ← map_mul]
    show _ = algebraMap K L (a * b ^ (m - 1))
    congr 1
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [Nat.succ_sub_one, pow_succ]; field_simp
  rw [e]; exact isIntegral_algebraMap

theorem derivation_div_eq_sq_mul_sub_mul {F : Type*} [Field F] [Algebra k F] (δ : Derivation k F F) {a b u v : F} (ha : a ≠ 0)
    (hda : δ a = a * u) (hdb : δ b = b / a * (b * v)) : δ (b / a) = (b / a) ^ 2 * v - b / a * u := by
  rw [Derivation.leibniz_div, hda, hdb]; simp only [smul_eq_mul]; field_simp

theorem mem_subfieldOfFractions_of_mul_mem {L : Type*} [Field L] [Algebra K L] [Algebra k L] {Bq : Subalgebra k L} {y : L} {b : K}
    (hb0 : b ≠ 0) (hy : y * algebraMap K L b ∈ Bq) (hb : algebraMap K L b ∈ Bq) : y ∈ Foliation.Curves.GlobalStep.subfieldOfFractions Bq := by
  have hbs : algebraMap K L b ≠ 0 := (map_ne_zero _).2 hb0
  exact ⟨_, hy, _, hb, hbs, by rw [mul_div_cancel_right₀ _ hbs]⟩

theorem forall_eq_div_of_adjoin_eq_top {L : Type*} [Field L] [Algebra K L] [Algebra k L] (Bq : Subalgebra k L) {A : Subalgebra k K}
    (hA : ∀ x : K, ∃ a ∈ A, ∃ b ∈ A, b ≠ 0 ∧ x = a / b) (hABq : ∀ a ∈ A, algebraMap K L a ∈ Bq) {S : Set L}
    (hS : ∀ s ∈ S, s ∈ Foliation.Curves.GlobalStep.subfieldOfFractions Bq) (hadj : IntermediateField.adjoin K S = ⊤) :
    ∀ x : L, ∃ a ∈ Bq, ∃ b ∈ Bq, b ≠ 0 ∧ x = a / b := by
  have hK : ∀ c : K, algebraMap K L c ∈ Foliation.Curves.GlobalStep.subfieldOfFractions Bq := by
    intro c
    obtain ⟨a, ha, b, hb', hb0, rfl⟩ := hA c
    exact ⟨_, hABq a ha, _, hABq b hb', (map_ne_zero _).2 hb0, by rw [map_div₀]⟩
  have hle : (IntermediateField.adjoin K S).toSubfield ≤ Foliation.Curves.GlobalStep.subfieldOfFractions Bq := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro x (⟨c, rfl⟩ | hx)
    · exact hK c
    · exact hS x hx
  intro x
  have hx : x ∈ (IntermediateField.adjoin K S).toSubfield := by
    show x ∈ IntermediateField.adjoin K S
    rw [hadj]; exact IntermediateField.mem_top
  exact hle hx

theorem mul_div_cancel_self_left {F : Type*} [Field F] {x : F} (y : F) (hx : x ≠ 0) : x * (y / x) = y := by
  field_simp

end Aux

set_option maxHeartbeats 4000000 in

theorem nsmul_val_add_val_le_nsmul_val_mul_derivation (hDvr : DvrExtendsToIntegralClosure.{u}) {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]
    (D : Derivation k K K) (lc : K) {A₀ A₁ : Subalgebra k K} (hA₀ : IsAffineChart A₀) (hA₁ : IsAffineChart A₁) {m : ℕ}
    (hm : 0 < m) {G₀ G₁ fπ : K} (hG₀ : G₀ ≠ 0) (hG₁ : G₁ ≠ 0) (hfπ : fπ ∈ A₀) (hfπ0 : fπ ≠ 0)
    (H₀ : RootCoverDerivationStable k K (fun a => lc * D a) A₀ m G₀ {fπ}) (H₁ : RootCoverDerivationStable k K (fun a => lc * D a) A₁ m G₁ ∅)
    {E : Subalgebra k K}
    (hE : E ∈ spec (normalization (Algebra.adjoin k ((A₀ : Set K) ∪ (A₁ : Set K) ∪ {G₁ / G₀}))))
    (hE1 : ringKrullDim E = 1) {ν : AddValuation K (WithTop ℤ)} (hν : IsNormalizedValuationOf ν (E : Set K))
    (hνπ : 0 < ν fπ) :
    ∀ f : K, f ≠ 0 → m • ν f + ν G₀ ≤ m • ν (lc * D f) := by
  classical
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  have hb := ChartProperties.subalgebraSpectrumProperties k

  obtain ⟨g₀, hg₀⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) G₀) hm
  obtain ⟨g₁, hg₁⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K (AlgebraicClosure K) G₁) hm
  set Ks : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K {g₀, g₁} with hKs
  have : FiniteDimensional K Ks :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)
  set γ₀ : Ks := ⟨g₀, IntermediateField.subset_adjoin K _ (by simp)⟩ with hγ₀def
  set γ₁ : Ks := ⟨g₁, IntermediateField.subset_adjoin K _ (by simp)⟩ with hγ₁def
  have hγ₀ : γ₀ ^ m = algebraMap K Ks G₀ := Subtype.ext (by simp [γ₀, hg₀])
  have hγ₁ : γ₁ ^ m = algebraMap K Ks G₁ := Subtype.ext (by simp [γ₁, hg₁])
  have hG₀s : algebraMap K Ks G₀ ≠ 0 := (map_ne_zero _).2 hG₀
  have hγ₀0 : γ₀ ≠ 0 := by intro h; rw [h, zero_pow hm.ne'] at hγ₀; exact hG₀s hγ₀.symm
  have hγ₁0 : γ₁ ≠ 0 := by
    intro h; rw [h, zero_pow hm.ne'] at hγ₁; exact ((map_ne_zero _).2 hG₁) hγ₁.symm
  set L₀ : IntermediateField K Ks := IntermediateField.adjoin K {γ₀} with hL₀
  set L₁ : IntermediateField K Ks := IntermediateField.adjoin K {γ₁} with hL₁
  have : IsScalarTower k L₀ Ks := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower k L₁ Ks := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  set e₀ : L₀ := ⟨γ₀, IntermediateField.mem_adjoin_simple_self K γ₀⟩ with he₀def
  set e₁ : L₁ := ⟨γ₁, IntermediateField.mem_adjoin_simple_self K γ₁⟩ with he₁def
  have he₀ : e₀ ^ m = algebraMap K L₀ G₀ := Subtype.ext (by simp [e₀, hγ₀])
  have he₁ : e₁ ^ m = algebraMap K L₁ G₁ := Subtype.ext (by simp [e₁, hγ₁])
  have hadj₀ : IntermediateField.adjoin K {e₀} = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]
  have hadj₁ : IntermediateField.adjoin K {e₁} = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]
  have hadjs : IntermediateField.adjoin K {γ₀, γ₁} = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, Set.image_pair]
  have hιe₀' : algebraMap L₀ Ks e₀ = γ₀ := rfl
  have hιe₁' : algebraMap L₁ Ks e₁ = γ₁ := rfl
  clear hγ₀def hγ₁def he₀def he₁def hL₀ hL₁ hKs
  clear_value e₀ e₁ L₀ L₁ γ₀ γ₁ Ks

  let θ : Derivation k K K := lc • D
  have hθ : ∀ a, θ a = lc * D a := fun a => rfl
  obtain ⟨δ₀, hδ₀⟩ := Foliation.Algebra.exists_derivation_extend_algebraic (R := k) (F := K) (F' := L₀) (M := L₀)
    (((LinearMap.mulLeft K e₀⁻¹).comp (Algebra.linearMap K L₀)).compDer θ)
  obtain ⟨δ₁, hδ₁⟩ := Foliation.Algebra.exists_derivation_extend_algebraic (R := k) (F := K) (F' := L₁) (M := L₁)
    (((LinearMap.mulLeft K e₁⁻¹).comp (Algebra.linearMap K L₁)).compDer θ)
  obtain ⟨δs, hδs⟩ := Foliation.Algebra.exists_derivation_extend_algebraic (R := k) (F := K) (F' := Ks) (M := Ks)
    (((LinearMap.mulLeft K γ₀⁻¹).comp (Algebra.linearMap K Ks)).compDer θ)
  have hδ₀a : ∀ a : K, δ₀ (algebraMap K L₀ a) = e₀⁻¹ * algebraMap K L₀ (lc * D a) := by
    intro a; have := congrArg (fun D' => D' a) hδ₀
    simp only [Derivation.compAlgebraMap_apply] at this; rw [this]; rfl
  have hδ₁a : ∀ a : K, δ₁ (algebraMap K L₁ a) = e₁⁻¹ * algebraMap K L₁ (lc * D a) := by
    intro a; have := congrArg (fun D' => D' a) hδ₁
    simp only [Derivation.compAlgebraMap_apply] at this; rw [this]; rfl
  have hδsa : ∀ a : K, δs (algebraMap K Ks a) = γ₀⁻¹ * algebraMap K Ks (lc * D a) := by
    intro a; have := congrArg (fun D' => D' a) hδs
    simp only [Derivation.compAlgebraMap_apply] at this; rw [this]; rfl

  have c₀ : ∀ x : L₀, δs (algebraMap L₀ Ks x) = algebraMap L₀ Ks (δ₀ x) := by
    have h := Foliation.Algebra.derivation_eq_of_compAlgebraMap_eq (R := k) (F := K) (F' := L₀) (M := Ks) (δs.compAlgebraMap L₀)
      ((Algebra.linearMap L₀ Ks).compDer δ₀) (by
        refine Derivation.ext (fun a => ?_)
        simp only [Derivation.compAlgebraMap_apply]
        rw [← IsScalarTower.algebraMap_apply, hδsa]
        show _ = algebraMap L₀ Ks (δ₀ (algebraMap K L₀ a))
        have e : algebraMap L₀ Ks e₀ = γ₀ := hιe₀'
        rw [hδ₀a, RingHom.map_mul (algebraMap L₀ Ks), map_inv₀ (algebraMap L₀ Ks),
          ← IsScalarTower.algebraMap_apply K L₀ Ks, e])
    intro x; exact congrArg (fun D' => D' x) h
  have c₁ : ∀ y : L₁, δs (algebraMap L₁ Ks y) = γ₁ / γ₀ * algebraMap L₁ Ks (δ₁ y) := by
    have h := Foliation.Algebra.derivation_eq_of_compAlgebraMap_eq (R := k) (F := K) (F' := L₁) (M := Ks) (δs.compAlgebraMap L₁)
      (((LinearMap.mulLeft L₁ (γ₁ / γ₀)).comp (Algebra.linearMap L₁ Ks)).compDer δ₁) (by
        refine Derivation.ext (fun a => ?_)
        simp only [Derivation.compAlgebraMap_apply]
        rw [← IsScalarTower.algebraMap_apply, hδsa]
        show _ = γ₁ / γ₀ * algebraMap L₁ Ks (δ₁ (algebraMap K L₁ a))
        have e : algebraMap L₁ Ks e₁ = γ₁ := hιe₁'
        rw [hδ₁a, RingHom.map_mul (algebraMap L₁ Ks), map_inv₀ (algebraMap L₁ Ks),
          ← IsScalarTower.algebraMap_apply K L₁ Ks, e]
        field_simp)
    intro y; exact congrArg (fun D' => D' y) h

  set A₀' : Subalgebra k L₀ := (integralClosure A₀ L₀).restrictScalars k with hA₀'def
  set A₁' : Subalgebra k L₁ := (integralClosure A₁ L₁).restrictScalars k with hA₁'def
  obtain ⟨hA₀i, hg₀d, hfπd⟩ := H₀ L₀ e₀ he₀ hadj₀ δ₀ hδ₀a A₀' rfl
  obtain ⟨hA₁i, hg₁d, -⟩ := H₁ L₁ e₁ he₁ hadj₁ δ₁ hδ₁a A₁' rfl

  have hfg₀ : A₀'.FG := Foliation.Curves.GlobalStep.integralClosure_restrictScalars_fg_of_isAffineChart hA₀
  have hfg₁ : A₁'.FG := Foliation.Curves.GlobalStep.integralClosure_restrictScalars_fg_of_isAffineChart hA₁
  have hintK₀ : ∀ a ∈ A₀, algebraMap K L₀ a ∈ A₀' := fun a ha =>
    (isIntegral_algebraMap : IsIntegral A₀ (algebraMap A₀ L₀ ⟨a, ha⟩))
  have hintK₁ : ∀ a ∈ A₁, algebraMap K L₁ a ∈ A₁' := fun a ha =>
    (isIntegral_algebraMap : IsIntegral A₁ (algebraMap A₁ L₁ ⟨a, ha⟩))
  have hA₀'int : ∀ x ∈ A₀', IsIntegral A₀ x := fun x hx => hx
  have hA₁'int : ∀ x ∈ A₁', IsIntegral A₁ x := fun x hx => hx
  have hA₀'mem : ∀ x : L₀, IsIntegral A₀ x → x ∈ A₀' := fun x hx => hx
  have hA₁'mem : ∀ x : L₁, IsIntegral A₁ x → x ∈ A₁' := fun x hx => hx
  clear hA₀'def hA₁'def
  clear_value A₀' A₁'

  obtain ⟨t₀, ht₀⟩ := hfg₀
  obtain ⟨t₁, ht₁⟩ := hfg₁
  let ι₀ : L₀ →ₐ[k] Ks := IsScalarTower.toAlgHom k L₀ Ks
  let ι₁ : L₁ →ₐ[k] Ks := IsScalarTower.toAlgHom k L₁ Ks
  have hι₀ : ∀ x, ι₀ x = algebraMap L₀ Ks x := fun _ => rfl
  have hι₁ : ∀ x, ι₁ x = algebraMap L₁ Ks x := fun _ => rfl
  clear_value ι₀ ι₁
  set Bq : Subalgebra k Ks := Algebra.adjoin k ((ι₀ '' (t₀ : Set L₀)) ∪ (ι₁ '' (t₁ : Set L₁)) ∪ {γ₁ / γ₀})
    with hBqdef
  have hFG : Bq.FG := ⟨t₀.image ι₀ ∪ t₁.image ι₁ ∪ {γ₁ / γ₀}, by simp [Bq]⟩
  have hA₀Bq : ∀ x ∈ A₀', ι₀ x ∈ Bq := by
    intro x hx
    rw [← ht₀] at hx
    have h : ι₀ x ∈ (Algebra.adjoin k (t₀ : Set L₀)).map ι₀ := Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
    rw [AlgHom.map_adjoin] at h
    exact Algebra.adjoin_mono (fun y hy => Or.inl (Or.inl hy)) h
  have hA₁Bq : ∀ x ∈ A₁', ι₁ x ∈ Bq := by
    intro x hx
    rw [← ht₁] at hx
    have h : ι₁ x ∈ (Algebra.adjoin k (t₁ : Set L₁)).map ι₁ := Subalgebra.mem_map.2 ⟨x, hx, rfl⟩
    rw [AlgHom.map_adjoin] at h
    exact Algebra.adjoin_mono (fun y hy => Or.inl (Or.inr hy)) h
  have hγBq : γ₁ / γ₀ ∈ Bq := Algebra.subset_adjoin (Or.inr rfl)
  have ht₀A : ∀ s ∈ (t₀ : Set L₀), s ∈ A₀' := fun s hs => ht₀ ▸ Algebra.subset_adjoin hs
  have ht₁A : ∀ s ∈ (t₁ : Set L₁), s ∈ A₁' := fun s hs => ht₁ ▸ Algebra.subset_adjoin hs
  have hKBq : ∀ a ∈ A₀, algebraMap K Ks a ∈ Bq := fun a ha => by
    rw [IsScalarTower.algebraMap_apply K L₀ Ks, ← hι₀]; exact hA₀Bq _ (hintK₀ a ha)
  have hKBq₁ : ∀ a ∈ A₁, algebraMap K Ks a ∈ Bq := fun a ha => by
    rw [IsScalarTower.algebraMap_apply K L₁ Ks, ← hι₁]; exact hA₁Bq _ (hintK₁ a ha)

  have he₀0 : e₀ ≠ 0 := fun h => hγ₀0 (by rw [← hιe₀', h, map_zero])
  have he₁0 : e₁ ≠ 0 := fun h => hγ₁0 (by rw [← hιe₁', h, map_zero])
  have hιe₀ : ι₀ e₀ = γ₀ := by rw [hι₀]; exact hιe₀'
  have hιe₁ : ι₁ e₁ = γ₁ := by rw [hι₁]; exact hιe₁'
  have hδγ₀ : δs γ₀ = γ₀ * ι₀ (δ₀ e₀ / e₀) := by
    have h1 : δ₀ e₀ = e₀ * (δ₀ e₀ / e₀) := by field_simp
    calc δs γ₀ = ι₀ (δ₀ e₀) := by have h := c₀ e₀; rw [hιe₀'] at h; rw [hι₀]; exact h
      _ = ι₀ (e₀ * (δ₀ e₀ / e₀)) := congrArg ι₀ h1
      _ = γ₀ * ι₀ (δ₀ e₀ / e₀) := by rw [map_mul, hιe₀]
  have hδγ₁ : δs γ₁ = γ₁ / γ₀ * (γ₁ * ι₁ (δ₁ e₁ / e₁)) := by
    have h1 : δ₁ e₁ = e₁ * (δ₁ e₁ / e₁) := by field_simp
    calc δs γ₁ = γ₁ / γ₀ * ι₁ (δ₁ e₁) := by have h := c₁ e₁; rw [hιe₁'] at h; rw [hι₁]; exact h
      _ = γ₁ / γ₀ * ι₁ (e₁ * (δ₁ e₁ / e₁)) := by rw [← h1]
      _ = γ₁ / γ₀ * (γ₁ * ι₁ (δ₁ e₁ / e₁)) := by rw [map_mul, hιe₁]
  have hδq : δs (γ₁ / γ₀) = (γ₁ / γ₀) ^ 2 * ι₁ (δ₁ e₁ / e₁) - γ₁ / γ₀ * ι₀ (δ₀ e₀ / e₀) :=
    Foliation.Curves.GlobalStep.derivation_div_eq_sq_mul_sub_mul δs hγ₀0 hδγ₀ hδγ₁
  have hδBq : ∀ a ∈ Bq, δs a ∈ Bq := by
    intro b hb'
    induction hb' using Algebra.adjoin_induction with
    | mem x hx =>
      rcases hx with (⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | hx
      · rw [hι₀, c₀, ← hι₀]; exact hA₀Bq _ (hA₀i _ (ht₀A s hs))
      · rw [hι₁, c₁, ← hι₁]; exact Bq.mul_mem hγBq (hA₁Bq _ (hA₁i _ (ht₁A s hs)))
      · rw [Set.mem_singleton_iff.1 hx, hδq]
        exact Bq.sub_mem (Bq.mul_mem (Bq.pow_mem hγBq 2) (hA₁Bq _ hg₁d)) (Bq.mul_mem hγBq (hA₀Bq _ hg₀d))
    | algebraMap r => rw [Derivation.map_algebraMap]; exact Bq.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact Bq.add_mem hx hy
    | mul x y hx' hy' hx hy =>
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      exact Bq.add_mem (Bq.mul_mem hx' hy) (Bq.mul_mem hy' hx)

  have hz : algebraMap K L₀ fπ ∈ A₀' := hintK₀ fπ hfπ
  have hne : algebraMap K L₀ fπ ≠ 0 := (map_ne_zero _).2 hfπ0
  have hfπ'Bq : ι₀ (algebraMap K L₀ fπ) ∈ Bq := hA₀Bq _ hz
  have hfπ'0 : ι₀ (algebraMap K L₀ fπ) ≠ 0 := (map_ne_zero ι₀).2 hne
  have hδfπ : ∃ c ∈ Bq, δs (ι₀ (algebraMap K L₀ fπ)) = ι₀ (algebraMap K L₀ fπ) * c := by
    refine ⟨ι₀ (δ₀ (algebraMap K L₀ fπ) / algebraMap K L₀ fπ), hA₀Bq _ (hfπd fπ rfl), ?_⟩
    have hL : algebraMap K L₀ fπ * (δ₀ (algebraMap K L₀ fπ) / algebraMap K L₀ fπ) = δ₀ (algebraMap K L₀ fπ) :=
      Foliation.Curves.GlobalStep.mul_div_cancel_self_left _ hne
    calc δs (ι₀ (algebraMap K L₀ fπ)) = ι₀ (δ₀ (algebraMap K L₀ fπ)) := by rw [hι₀, hι₀, c₀]
      _ = ι₀ (algebraMap K L₀ fπ * (δ₀ (algebraMap K L₀ fπ) / algebraMap K L₀ fπ)) := by rw [hL]
      _ = ι₀ (algebraMap K L₀ fπ) * ι₀ (δ₀ (algebraMap K L₀ fπ) / algebraMap K L₀ fπ) := map_mul ι₀ _ _

  have hγ₀F : γ₀ ∈ Foliation.Curves.GlobalStep.subfieldOfFractions Bq := by
    obtain ⟨a, ha, b, hb', hb0, hab⟩ := hA₀.2.1 G₀
    have hyA : e₀ * algebraMap K L₀ b ∈ A₀' := hA₀'mem _ (Foliation.Curves.GlobalStep.isIntegral_mul_algebraMap_of_pow_eq_div hm ha hb' hb0 (y := e₀) (by rw [he₀, hab]))
    have e1 : ι₀ (e₀ * algebraMap K L₀ b) = γ₀ * algebraMap K Ks b := by
      rw [map_mul, hιe₀, hι₀, ← IsScalarTower.algebraMap_apply K L₀ Ks b]
    have h2 : γ₀ * algebraMap K Ks b ∈ Bq := by rw [← e1]; exact hA₀Bq _ hyA
    exact Foliation.Curves.GlobalStep.mem_subfieldOfFractions_of_mul_mem hb0 h2 (hKBq b hb')
  have hγ₁F : γ₁ ∈ Foliation.Curves.GlobalStep.subfieldOfFractions Bq := by
    obtain ⟨a, ha, b, hb', hb0, hab⟩ := hA₁.2.1 G₁
    have hyA : e₁ * algebraMap K L₁ b ∈ A₁' := hA₁'mem _ (Foliation.Curves.GlobalStep.isIntegral_mul_algebraMap_of_pow_eq_div hm ha hb' hb0 (y := e₁) (by rw [he₁, hab]))
    have e1 : ι₁ (e₁ * algebraMap K L₁ b) = γ₁ * algebraMap K Ks b := by
      rw [map_mul, hιe₁, hι₁, ← IsScalarTower.algebraMap_apply K L₁ Ks b]
    have h2 : γ₁ * algebraMap K Ks b ∈ Bq := by rw [← e1]; exact hA₁Bq _ hyA
    exact Foliation.Curves.GlobalStep.mem_subfieldOfFractions_of_mul_mem hb0 h2 (hKBq₁ b hb')
  have hfrac : ∀ x : Ks, ∃ a ∈ Bq, ∃ b ∈ Bq, b ≠ 0 ∧ x = a / b :=
    Foliation.Curves.GlobalStep.forall_eq_div_of_adjoin_eq_top Bq hA₀.2.1 hKBq (S := {γ₀, γ₁}) (by
      rintro s (hs | hs)
      · rw [hs]; exact hγ₀F
      · rw [Set.mem_singleton_iff.1 hs]; exact hγ₁F) hadjs
  clear_value Bq

  set S₀ : Subalgebra k K := Algebra.adjoin k ((A₀ : Set K) ∪ (A₁ : Set K) ∪ {G₁ / G₀}) with hS₀def
  have hA₀S : ∀ a ∈ A₀, a ∈ S₀ := fun a ha => Algebra.subset_adjoin (Or.inl (Or.inl ha))
  have hA₁S : ∀ a ∈ A₁, a ∈ S₀ := fun a ha => Algebra.subset_adjoin (Or.inl (Or.inr ha))
  have hqS : G₁ / G₀ ∈ S₀ := Algebra.subset_adjoin (Or.inr rfl)
  have hS₀FG : S₀.FG := by
    obtain ⟨u₀, hu₀⟩ := hA₀.1
    obtain ⟨u₁, hu₁⟩ := hA₁.1
    refine ⟨u₀ ∪ u₁ ∪ {G₁ / G₀}, le_antisymm ?_ ?_⟩
    · rw [Algebra.adjoin_le_iff]
      intro y hy
      simp only [Finset.coe_union, Finset.coe_singleton, Set.mem_union, Set.mem_singleton_iff] at hy
      rcases hy with (hy | hy) | hy
      · exact hA₀S y (hu₀ ▸ Algebra.subset_adjoin hy)
      · exact hA₁S y (hu₁ ▸ Algebra.subset_adjoin hy)
      · rw [hy]; exact hqS
    · rw [Algebra.adjoin_le_iff]
      rintro y ((hy | hy) | hy)
      · rw [← hu₀] at hy
        exact (Algebra.adjoin_mono (by intro z hz; simp [hz]) : Algebra.adjoin k (u₀ : Set K) ≤ _) hy
      · rw [← hu₁] at hy
        exact (Algebra.adjoin_mono (by intro z hz; simp [hz]) : Algebra.adjoin k (u₁ : Set K) ≤ _) hy
      · exact Algebra.subset_adjoin (by simp [Set.mem_singleton_iff.1 hy])
  have hS₀frac : SpansFractionField S₀ := fun x => by
    obtain ⟨a, ha, b, hb', hb0, rfl⟩ := hA₀.2.1 x
    exact ⟨a, hA₀S a ha, b, hA₀S b hb', hb0, rfl⟩
  have hBc : IsAffineChart (normalization S₀) := ((ChartProperties.normalizationFinite k) hS₀FG hS₀frac).1
  have hBint : ∀ b ∈ normalization S₀, IsIntegral S₀ b := fun b hb => Foliation.Curves.GlobalStep.mem_normalization_iff_isIntegral.1 hb
  have hSB : ∀ a ∈ S₀, a ∈ normalization S₀ := fun a ha =>
    Foliation.Curves.GlobalStep.mem_normalization_iff_isIntegral.2 (isIntegral_algebraMap (x := (⟨a, ha⟩ : S₀)))
  let φ : K →ₐ[k] Ks := IsScalarTower.toAlgHom k K Ks
  have hφ : ∀ a, φ a = algebraMap K Ks a := fun _ => rfl
  have hφinj : Function.Injective φ := (algebraMap K Ks).injective
  have hq : (γ₁ / γ₀) ^ m = φ (G₁ / G₀) := by rw [div_pow, hγ₀, hγ₁, hφ, map_div₀]
  have hqBq : φ (G₁ / G₀) ∈ Bq := by rw [← hq]; exact Bq.pow_mem hγBq m

  set B := normalization S₀ with hBdef
  let Bs : Subalgebra k Ks := B.map φ
  let eB : B ≃ₐ[k] Bs := Subalgebra.equivMapOfInjective B φ hφinj
  have hBBs : ∀ x : Ks, IsIntegral B x ↔ IsIntegral Bs x := by
    intro x
    constructor
    · intro h
      exact Foliation.Curves.GlobalStep.isIntegral_map_of_algebraMap_comp_eq (T := Ks) eB.toAlgHom.toRingHom (RingHom.id Ks) (fun r => rfl) h
    · intro h
      refine Foliation.Curves.GlobalStep.isIntegral_map_of_algebraMap_comp_eq (T := Ks) eB.symm.toAlgHom.toRingHom (RingHom.id Ks) (fun s => ?_) h
      have h1 := congrArg Subtype.val (eB.apply_symm_apply s)
      exact h1
  have hval : ∀ O : Subalgebra k Ks, IsValuationSubalgebra O → (Bs ≤ O ↔ Bq ≤ O) := by
    intro O hO
    constructor
    · intro hBO
      have hint : ∀ y : Ks, IsIntegral Bs y → y ∈ O := fun y hy => hb.normal_val.1 hy O hO hBO
      have hA₀Bs : ∀ a ∈ A₀, φ a ∈ Bs := fun a ha => ⟨a, hSB a (hA₀S a ha), rfl⟩
      have hA₁Bs : ∀ a ∈ A₁, φ a ∈ Bs := fun a ha => ⟨a, hSB a (hA₁S a ha), rfl⟩
      rw [hBqdef, Algebra.adjoin_le_iff]
      rintro y ((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | hy)
      · apply hint
        exact Foliation.Curves.GlobalStep.isIntegral_map_of_algebraMap_comp_eq ((φ.comp A₀.val).codRestrict Bs (fun a => hA₀Bs a a.2)).toRingHom ι₀.toRingHom
          (fun a => by
            show φ a = ι₀ (algebraMap K L₀ a)
            rw [hι₀, hφ, ← IsScalarTower.algebraMap_apply])
          (hA₀'int s (ht₀A s hs))
      · apply hint
        exact Foliation.Curves.GlobalStep.isIntegral_map_of_algebraMap_comp_eq ((φ.comp A₁.val).codRestrict Bs (fun a => hA₁Bs a a.2)).toRingHom ι₁.toRingHom
          (fun a => by
            show φ a = ι₁ (algebraMap K L₁ a)
            rw [hι₁, hφ, ← IsScalarTower.algebraMap_apply])
          (hA₁'int s (ht₁A s hs))
      · rw [Set.mem_singleton_iff.1 hy]
        apply hint
        apply IsIntegral.of_pow hm
        rw [hq]
        exact isIntegral_algebraMap (x := (⟨φ (G₁ / G₀), ⟨G₁ / G₀, hSB _ hqS, rfl⟩⟩ : Bs))
    · intro hBqO
      rintro y ⟨b, hbB, rfl⟩
      have hS₀O : S₀.map φ ≤ O := by
        rw [hS₀def, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
        rintro z ⟨a, (ha | ha) | ha, rfl⟩
        · exact hBqO (hKBq a ha)
        · exact hBqO (hKBq₁ a ha)
        · rw [Set.mem_singleton_iff.1 ha]; exact hBqO hqBq
      have hi : IsIntegral (S₀.map φ) (φ b) :=
        Foliation.Curves.GlobalStep.isIntegral_map_of_algebraMap_comp_eq (Subalgebra.equivMapOfInjective S₀ φ hφinj).toAlgHom.toRingHom φ.toRingHom
          (fun r => rfl) (hBint b hbB)
      exact hb.normal_val.1 hi O hO hS₀O
  have hiff : ∀ x : Ks, IsIntegral Bq x ↔ IsIntegral B x := by
    intro x
    rw [hBBs, hb.normal_val, hb.normal_val]
    exact forall_congr' (fun O => imp_congr_right (fun hO => by rw [hval O hO]))

  obtain ⟨μ, n, hn, hμν, hP⟩ := hDvr k K Ks B hBc E hE hE1 ν hν
  set A' : Subalgebra k Ks := (integralClosure Bq Ks).restrictScalars k with hA'def
  have hA'c : (A' : Set Ks) = {x | IsIntegral Bq x} := rfl
  have hA'B : (A' : Set Ks) = {x | IsIntegral B x} := by rw [hA'c]; ext x; exact hiff x
  obtain ⟨P, hPp, hPh, hPiff, hnorm⟩ := hP A' hA'B
  have hμπ : 0 < μ (ι₀ (algebraMap K L₀ fπ)) := by
    rw [hι₀, ← IsScalarTower.algebraMap_apply, hμν]
    obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hfπ0
    rw [ha] at hνπ ⊢
    rw [nsmul_intCast_eq_mul]
    have : (0 : ℤ) < a := by exact_mod_cast hνπ
    exact_mod_cast (show (0 : ℤ) < n * a by positivity)
  have hL3 := derivationOrderNonnegAtHeightOnePrimes k Ks Bq hFG hfrac _ hfπ'Bq hfπ'0 δs hδBq hδfπ A' hA'c P hPp hPh
    (fun a ha => (hPiff a).2 (by rw [ha]; exact hμπ)) μ
    (by unfold Foliation.Statement.ProjectiveCoordinates.IsNormalizedValuationOf Foliation.Statement.ProjectiveCoordinates.localizationSet
        unfold IsNormalizedValuationOf localizationSet at hnorm
        exact hnorm)

  intro f hf0
  by_cases hD : lc * D f = 0
  · rw [hD, AddValuation.map_zero, nsmul_top_of_pos hm]; exact le_top
  obtain ⟨a, ha⟩ := exists_int_val_eq_of_ne_zero ν hf0
  obtain ⟨b, hbv⟩ := exists_int_val_eq_of_ne_zero ν hD
  obtain ⟨d, hd⟩ := exists_int_val_eq_of_ne_zero ν hG₀
  obtain ⟨γ, hγ⟩ := exists_int_val_eq_of_ne_zero μ hγ₀0
  have hmain := hL3 (algebraMap K Ks f) ((map_ne_zero _).2 hf0)
  rw [hδsa f, AddValuation.map_mul, val_inv_eq_neg_intCast μ hγ, hμν, hμν, ha, hbv, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul,
    ← WithTop.coe_add, WithTop.coe_le_coe] at hmain
  have hgm : m • μ γ₀ = n • ν G₀ := by rw [← AddValuation.map_pow, hγ₀, hμν]
  rw [hγ, hd, nsmul_intCast_eq_mul, nsmul_intCast_eq_mul, WithTop.coe_inj] at hgm
  rw [ha, hd, hbv, nsmul_intCast_add_intCast, nsmul_intCast_eq_mul, WithTop.coe_le_coe]
  have hn' : (0 : ℤ) < n := by exact_mod_cast hn
  have hm' : (0 : ℤ) ≤ m := by positivity
  have h3 : (n : ℤ) * (m * a + d) ≤ n * (m * b) := by nlinarith
  exact le_of_mul_le_mul_left h3 hn'

end Foliation.Curves.GlobalStep
