import Mathlib
import Foliation.AllRanks.Global.Stages.TensorMultiplicationEtale

noncomputable section

namespace Foliation.AllRanks.Global.Stages.EtaleBaseChange

open TensorProduct

variable {k E : Type*} [Field k] [Field E] [Algebra k E]

def IsEtaleInclusion {U V : Subalgebra k E} (h : U ≤ V) : Prop :=
  @Algebra.Etale U V _ _ (Subalgebra.inclusion h).toRingHom.toAlgebra

def subalgebraAway (C : Subalgebra k E) (f : E) : Subalgebra k E := Algebra.adjoin k ((C : Set E) ∪ {f⁻¹})

theorem le_subalgebraAway (A : Subalgebra k E) (f : E) : A ≤ subalgebraAway A f :=
  fun _ hx => Algebra.subset_adjoin (Or.inl hx)

theorem inv_mem_subalgebraAway (A : Subalgebra k E) (f : E) : f⁻¹ ∈ subalgebraAway A f :=
  Algebra.subset_adjoin (Or.inr rfl)

theorem subalgebraAway_mono {A B : Subalgebra k E} (h : A ≤ B) (f : E) : subalgebraAway A f ≤ subalgebraAway B f :=
  Algebra.adjoin_mono (Set.union_subset_union_left _ h)

theorem exists_eq_div_pow_of_mem_subalgebraAway (A : Subalgebra k E) (f : E) (hfA : f ∈ A) (hf0 : f ≠ 0) {z : E}
    (hz : z ∈ subalgebraAway A f) : ∃ a ∈ A, ∃ n : ℕ, z = a / f ^ n := by
  let T : Subalgebra k E :=
    { carrier := {z | ∃ a ∈ A, ∃ n : ℕ, z = a / f ^ n}
      mul_mem' := by
        rintro _ _ ⟨a, ha, n, rfl⟩ ⟨b, hb, l, rfl⟩
        exact ⟨a * b, mul_mem ha hb, n + l, by rw [pow_add, div_mul_div_comm]⟩
      add_mem' := by
        rintro _ _ ⟨a, ha, n, rfl⟩ ⟨b, hb, l, rfl⟩
        refine ⟨a * f ^ l + b * f ^ n, add_mem (mul_mem ha (pow_mem hfA l)) (mul_mem hb (pow_mem hfA n)),
          n + l, ?_⟩
        rw [pow_add]; field_simp
      algebraMap_mem' := fun c => ⟨algebraMap k E c, A.algebraMap_mem c, 0, by simp⟩ }
  have hle : subalgebraAway A f ≤ T := by
    unfold subalgebraAway
    rw [Algebra.adjoin_le_iff]
    rintro y (hy | hy)
    · exact ⟨y, hy, 0, by simp⟩
    · rw [Set.mem_singleton_iff] at hy
      exact ⟨1, A.one_mem, 1, by rw [hy, pow_one, one_div]⟩
  exact hle hz

theorem subalgebraAway_isLocalization (A : Subalgebra k E) (f : E) (hfA : f ∈ A) (hf0 : f ≠ 0) :
    letI := (Subalgebra.inclusion (le_subalgebraAway A f)).toRingHom.toAlgebra
    IsLocalization.Away (⟨f, hfA⟩ : A) (subalgebraAway A f) := by
  letI := (Subalgebra.inclusion (le_subalgebraAway A f)).toRingHom.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, n, rfl⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨(f⁻¹) ^ n, pow_mem (inv_mem_subalgebraAway A f) n⟩, Subtype.ext ?_⟩
    show (f ^ n) * (f⁻¹) ^ n = 1
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero _ hf0)]
  · rintro ⟨z, hz⟩
    obtain ⟨a, ha, n, rfl⟩ := exists_eq_div_pow_of_mem_subalgebraAway A f hfA hf0 hz
    refine ⟨(⟨a, ha⟩, ⟨⟨f, hfA⟩ ^ n, n, rfl⟩), Subtype.ext ?_⟩
    show a / f ^ n * f ^ n = a
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hf0)]
  · intro x y hxy
    exact ⟨1, by rw [Subalgebra.inclusion_injective _ hxy]⟩

theorem isEtaleInclusion_trans {U V W : Subalgebra k E} (hUV : U ≤ V) (hVW : V ≤ W) (h1 : IsEtaleInclusion hUV) (h2 : IsEtaleInclusion hVW) :
    IsEtaleInclusion (hUV.trans hVW) := by
  unfold IsEtaleInclusion at *
  letI := (Subalgebra.inclusion hUV).toRingHom.toAlgebra
  letI := (Subalgebra.inclusion hVW).toRingHom.toAlgebra
  letI := (Subalgebra.inclusion (hUV.trans hVW)).toRingHom.toAlgebra
  haveI : IsScalarTower U V W := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.Etale.comp (R := U) (A := V) (B := W)

theorem isEtaleInclusion_cancel {U V W : Subalgebra k E} (hUV : U ≤ V) (hVW : V ≤ W) (h1 : IsEtaleInclusion hUV)
    (h2 : IsEtaleInclusion (hUV.trans hVW)) : IsEtaleInclusion hVW := by
  unfold IsEtaleInclusion at *
  letI := (Subalgebra.inclusion hUV).toRingHom.toAlgebra
  letI := (Subalgebra.inclusion hVW).toRingHom.toAlgebra
  letI := (Subalgebra.inclusion (hUV.trans hVW)).toRingHom.toAlgebra
  haveI : IsScalarTower U V W := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.Etale.of_restrictScalars (R := U) (A := V) (B := W)

theorem isEtaleInclusion_le_subalgebraAway (U : Subalgebra k E) (f : E) (hf : f ∈ U) (hf0 : f ≠ 0) : IsEtaleInclusion (le_subalgebraAway U f) := by
  unfold IsEtaleInclusion
  letI := (Subalgebra.inclusion (le_subalgebraAway U f)).toRingHom.toAlgebra
  haveI := subalgebraAway_isLocalization U f hf hf0
  exact Algebra.Etale.of_isLocalizationAway (⟨f, hf⟩ : U)

theorem isEtaleInclusion_subalgebraAway_mono {U V : Subalgebra k E} (hUV : U ≤ V) (f : E) (hf : f ∈ U) (hf0 : f ≠ 0)
    (h : IsEtaleInclusion hUV) : IsEtaleInclusion (subalgebraAway_mono hUV f) := by
  have h1 : IsEtaleInclusion (hUV.trans (le_subalgebraAway V f)) := isEtaleInclusion_trans hUV (le_subalgebraAway V f) h (isEtaleInclusion_le_subalgebraAway V f (hUV hf) hf0)
  exact isEtaleInclusion_cancel (le_subalgebraAway U f) (subalgebraAway_mono hUV f) (isEtaleInclusion_le_subalgebraAway U f hf hf0) h1

theorem isIntegral_trans_of_subalgebra {R : Type*} [CommRing R] [Algebra R E] (T : Subalgebra k E)
    (hT : ∀ t ∈ T, IsIntegral R t) {x : E} (hx : IsIntegral T x) : IsIntegral R x := by
  let φ : T →+* integralClosure R E :=
    { toFun := fun c => ⟨c.1, hT c.1 c.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl,
      map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra T (integralClosure R E) := φ.toAlgebra
  haveI : IsScalarTower T (integralClosure R E) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h1 : IsIntegral (integralClosure R E) x := hx.tower_top
  exact isIntegral_trans x h1

theorem mem_subring_of_mem_adjoin_of_inv_mem (M : Subring E) (hk : ∀ c : k, algebraMap k E c ∈ M)
    (hinv : ∀ y ∈ M, y⁻¹ ∈ M) (X : Set E) (hX : X ⊆ M) :
    ∀ y ∈ IntermediateField.adjoin k X, y ∈ M := by
  let K' : IntermediateField k E :=
    { toSubalgebra :=
        { carrier := M, mul_mem' := M.mul_mem, one_mem' := M.one_mem, add_mem' := M.add_mem,
          zero_mem' := M.zero_mem, algebraMap_mem' := hk }
      inv_mem' := hinv }
  have : IntermediateField.adjoin k X ≤ K' := IntermediateField.adjoin_le_iff.2 hX
  exact fun y hy => this hy

theorem isEtaleInclusion_of_surjective_idempotent {R D : Subalgebra k E} (hRD : R ≤ D) (T : Type*) [CommRing T] [Algebra R T]
    [Algebra.Etale R T] (φ : T →+* E) (hR : ∀ r : R, φ (algebraMap R T r) = r)
    (hD : ∀ x, x ∈ D ↔ ∃ t, φ t = x) (f : T) (hf : IsIdempotentElem f) (hf0 : φ f = 0)
    (hk : ∀ t, φ t = 0 → t = t * f) : IsEtaleInclusion hRD := by
  unfold IsEtaleInclusion
  letI := (Subalgebra.inclusion hRD).toRingHom.toAlgebra
  let φD : T →+* D :=
    { toFun := fun t => ⟨φ t, (hD _).2 ⟨t, rfl⟩⟩
      map_one' := Subtype.ext φ.map_one
      map_mul' := fun a b => Subtype.ext (φ.map_mul a b)
      map_zero' := Subtype.ext φ.map_zero
      map_add' := fun a b => Subtype.ext (φ.map_add a b) }
  letI : Algebra T D := φD.toAlgebra
  haveI : IsScalarTower R T D := IsScalarTower.of_algebraMap_eq fun r => Subtype.ext (hR r).symm
  have hs : Function.Surjective (algebraMap T D) := by
    rintro ⟨x, hx⟩
    obtain ⟨t, rfl⟩ := (hD x).1 hx
    exact ⟨t, rfl⟩
  have hker : RingHom.ker (algebraMap T D) = Ideal.span {f} := by
    ext t
    rw [RingHom.mem_ker, Ideal.mem_span_singleton']
    constructor
    · intro ht
      have : φ t = 0 := congrArg Subtype.val ht
      exact ⟨t, (hk t this).symm⟩
    · rintro ⟨a, rfl⟩
      apply Subtype.ext
      show φ (a * f) = 0
      rw [φ.map_mul, hf0, mul_zero]
  exact etale_of_surjective_of_ker_span_idempotent hs f hf hker

end Foliation.AllRanks.Global.Stages.EtaleBaseChange
