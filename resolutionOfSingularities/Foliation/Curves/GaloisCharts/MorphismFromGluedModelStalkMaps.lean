import Mathlib
import Foliation.Curves.GaloisCharts.GluingMapPropernessIsoLocus

open AlgebraicGeometry CategoryTheory

universe u

namespace Foliation.Curves.GaloisCharts

open Statement CompleteModels GaloisCharts

section locSub

variable (k : Type u) {K : Type u} [Field k] [Field K] [Algebra k K]

theorem subalgebra_coe_ne_zero_of_not_mem_ideal {A : Subalgebra k K} {P : Ideal A} {b : A} (hb : b ∉ P) : (b : K) ≠ 0 := by
  intro h
  apply hb
  rw [show b = 0 from Subtype.ext h]
  exact P.zero_mem

def localizationAtPrimeSubalgebra (A : Subalgebra k K) (P : Ideal A) [hP : P.IsPrime] : Subalgebra k K where
  carrier := localizationSet k A P
  mul_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    refine ⟨a * a', b * b', fun h => ?_, ?_⟩
    · rcases hP.mem_or_mem h with h | h <;> contradiction
    · push_cast
      rw [div_mul_div_comm]
  add_mem' := by
    rintro _ _ ⟨a, b, hb, rfl⟩ ⟨a', b', hb', rfl⟩
    refine ⟨a * b' + b * a', b * b', fun h => ?_, ?_⟩
    · rcases hP.mem_or_mem h with h | h <;> contradiction
    · push_cast
      rw [div_add_div _ _ (subalgebra_coe_ne_zero_of_not_mem_ideal k hb) (subalgebra_coe_ne_zero_of_not_mem_ideal k hb')]
  algebraMap_mem' c := ⟨algebraMap k A c, 1, fun h => hP.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩

theorem coe_localizationAtPrimeSubalgebra_eq_localizationSet (A : Subalgebra k K) (P : Ideal A) [P.IsPrime] :
    ((localizationAtPrimeSubalgebra k A P : Subalgebra k K) : Set K) = localizationSet k A P := rfl

end locSub

section psi

variable {X W : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [AlgebraicGeometry.IsIntegral W]

theorem eq_of_functionFieldHom_stalk_algebraMap_eq (φ : W.functionField →+* X.functionField) (w : W) {a b : W.presheaf.stalk w}
    (h : φ (algebraMap (W.presheaf.stalk w) W.functionField a) =
      φ (algebraMap (W.presheaf.stalk w) W.functionField b)) : a = b :=
  IsFractionRing.injective (W.presheaf.stalk w) W.functionField (φ.injective h)

variable {φ : W.functionField →+* X.functionField} {x : X} {w : W}

noncomputable def dominatedStalkHomFun (hd : RingDominates (stalkImage x) (stalkImageVia φ w)) (a : X.presheaf.stalk x) :
    W.presheaf.stalk w :=
  (hd.1 ⟨a, rfl⟩).choose

theorem dominatedStalkHomFun_spec (hd : RingDominates (stalkImage x) (stalkImageVia φ w)) (a : X.presheaf.stalk x) :
    φ (algebraMap (W.presheaf.stalk w) W.functionField (dominatedStalkHomFun hd a)) =
      algebraMap (X.presheaf.stalk x) X.functionField a :=
  (hd.1 ⟨a, rfl⟩).choose_spec

noncomputable def dominatedStalkHom (hd : RingDominates (stalkImage x) (stalkImageVia φ w)) :
    X.presheaf.stalk x →+* W.presheaf.stalk w where
  toFun := dominatedStalkHomFun hd
  map_one' := eq_of_functionFieldHom_stalk_algebraMap_eq φ w (by rw [dominatedStalkHomFun_spec, map_one, map_one, map_one])
  map_mul' a b := eq_of_functionFieldHom_stalk_algebraMap_eq φ w (by rw [dominatedStalkHomFun_spec, map_mul, map_mul, map_mul, dominatedStalkHomFun_spec, dominatedStalkHomFun_spec])
  map_zero' := eq_of_functionFieldHom_stalk_algebraMap_eq φ w (by rw [dominatedStalkHomFun_spec, map_zero, map_zero, map_zero])
  map_add' a b := eq_of_functionFieldHom_stalk_algebraMap_eq φ w (by rw [dominatedStalkHomFun_spec, map_add, map_add, map_add, dominatedStalkHomFun_spec, dominatedStalkHomFun_spec])

theorem dominatedStalkHom_spec (hd : RingDominates (stalkImage x) (stalkImageVia φ w)) (a : X.presheaf.stalk x) :
    φ (algebraMap (W.presheaf.stalk w) W.functionField (dominatedStalkHom hd a)) =
      algebraMap (X.presheaf.stalk x) X.functionField a :=
  dominatedStalkHomFun_spec hd a

theorem dominatedStalkHom_isLocalHom (hd : RingDominates (stalkImage x) (stalkImageVia φ w)) : IsLocalHom (dominatedStalkHom hd) := by
  constructor
  intro a ha
  obtain ⟨v, hv⟩ := ha.exists_right_inv
  have hz : algebraMap (X.presheaf.stalk x) X.functionField a ∈ stalkImage x := ⟨a, rfl⟩
  have h1 : algebraMap (X.presheaf.stalk x) X.functionField a *
      φ (algebraMap (W.presheaf.stalk w) W.functionField v) = 1 := by
    rw [← dominatedStalkHom_spec hd a, ← map_mul, ← map_mul, hv, map_one, map_one]
  have hz0 : algebraMap (X.presheaf.stalk x) X.functionField a ≠ 0 := left_ne_zero_of_mul_eq_one h1
  have hnot : ¬ IsNonunitIn (stalkImageVia φ w) (algebraMap (X.presheaf.stalk x) X.functionField a) := by
    rintro (h | h)
    · exact hz0 h
    · exact h ⟨v, eq_inv_of_mul_eq_one_right h1⟩
  have h2 : ¬ IsNonunitIn (stalkImage x) (algebraMap (X.presheaf.stalk x) X.functionField a) :=
    fun h => hnot ((hd.2 _ hz).1 h)
  simp only [IsNonunitIn, not_or, not_not] at h2
  obtain ⟨-, b, hb⟩ := h2
  have hab : a * b = 1 := IsFractionRing.injective (X.presheaf.stalk x) X.functionField
    (by rw [map_mul, hb, map_one, mul_inv_cancel₀ hz0])
  exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, rfl⟩

noncomputable def dominatedStalkMorphism (hd : RingDominates (stalkImage x) (stalkImageVia φ w)) :
    X.presheaf.stalk x ⟶ W.presheaf.stalk w :=
  CommRingCat.ofHom (dominatedStalkHom hd)

@[simp] theorem dominatedStalkMorphism_hom (hd : RingDominates (stalkImage x) (stalkImageVia φ w)) : (dominatedStalkMorphism hd).hom = dominatedStalkHom hd := rfl

instance instIsLocalHomDominatedStalkMorphism (hd : RingDominates (stalkImage x) (stalkImageVia φ w)) : IsLocalHom (dominatedStalkMorphism hd).hom :=
  dominatedStalkHom_isLocalHom hd

end psi

section phi

theorem functionFieldHom_germ_structureMorphism_eq_algebraMap {k : Type u} [Field k] {X : Scheme.{u}} [AlgebraicGeometry.IsIntegral X] [Algebra k X.functionField]
    {s : ℕ} (hs : 0 < s) {A : Fin s → Subalgebra k X.functionField} {W : Scheme.{u}} [AlgebraicGeometry.IsIntegral W]
    {ι : ∀ j, Spec (.of (A j)) ⟶ W} {pW : W ⟶ Spec (.of k)} {φ : W.functionField →+* X.functionField}
    (hgl : IsGluedSchemeOfModel k A W ι pW φ) [Nonempty (⊤ : W.Opens)] (c : k) :
    φ (W.germToFunctionField ⊤ (pW.appTop ((Scheme.ΓSpecIso (.of k)).inv c))) = algebraMap k X.functionField c := by
  obtain ⟨-, -, -, hk, -, -, -, -, hε⟩ := hgl
  let j : Fin s := ⟨0, hs⟩
  letI := specFunctionFieldAlgebra (A j)
  obtain ⟨ε, hε1, hε2⟩ := hε j
  haveI : Nonempty (ι j ⁻¹ᵁ ⊤) := ⟨⟨genericPoint _, trivial⟩⟩
  apply ε.injective
  rw [hε2 ⊤ (pW.appTop ((Scheme.ΓSpecIso (.of k)).inv c)),
    show algebraMap k X.functionField c = ((algebraMap k (A j) c : A j) : X.functionField) from rfl, hε1]
  have e1 : (ι j).app ⊤ (pW.appTop ((Scheme.ΓSpecIso (.of k)).inv c)) =
      (Scheme.ΓSpecIso (.of (A j))).inv (algebraMap k (A j) c) := by
    have := congrArg (fun g => g.hom c) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k (A j))))
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom] at this
    rw [this, ← hk j]
    rfl
  rw [e1]
  rfl

end phi

end Foliation.Curves.GaloisCharts
