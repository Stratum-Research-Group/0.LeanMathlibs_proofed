import Foliation.Algebra.EssentiallyEtaleDefs

universe u v

namespace Foliation.Curves.Local.Uniformization

open IsLocalRing Algebra

section General

lemma mem_of_isIntegral_of_mul_eq {A L : Type*} [CommRing A] [Field L] [Algebra A L]
    (T : Subalgebra A L) [IsIntegrallyClosed T] {x a b : L} (ha : a ∈ T) (hb : b ∈ T)
    (hb0 : b ≠ 0) (hx : x * b = a) (hint : IsIntegral T x) : x ∈ T := by
  let F := FractionRing T
  have hinj : Function.Injective (Algebra.ofId T L) := Subtype.val_injective
  let f : F →ₐ[T] L := IsFractionRing.liftAlgHom (R := T) hinj
  have hbT : (⟨b, hb⟩ : T) ∈ nonZeroDivisors T :=
    mem_nonZeroDivisors_of_ne_zero (fun h => hb0 (congrArg Subtype.val h))
  let y : F := IsLocalization.mk' F (⟨a, ha⟩ : T) ⟨⟨b, hb⟩, hbT⟩
  have hfy : f y = x := by
    have h1 : f y * b = a := by
      have := IsLocalization.mk'_spec F (⟨a, ha⟩ : T) ⟨⟨b, hb⟩, hbT⟩
      have h2 := congrArg f this
      rw [map_mul, AlgHom.commutes, AlgHom.commutes] at h2
      exact h2
    have : f y * b = x * b := h1.trans hx.symm
    exact mul_right_cancel₀ hb0 this
  have hy : IsIntegral T y := by
    rw [← isIntegral_algHom_iff f f.toRingHom.injective, hfy]; exact hint
  obtain ⟨t, ht⟩ := (IsIntegrallyClosed.isIntegral_iff (K := F)).1 hy
  have : x = (t : L) := by
    rw [← hfy, ← ht, AlgHom.commutes]; rfl
  rw [this]; exact t.2

lemma coe_inv_mem_of_isUnit {A L : Type*} [CommRing A] [Field L] [Algebra A L] {T : Subalgebra A L}
    {x : T} (hx : IsUnit x) : (x : L)⁻¹ ∈ T := by
  obtain ⟨y, hy⟩ := hx.exists_right_inv
  have h : (x : L) * (y : L) = 1 := by simpa using congrArg Subtype.val hy
  rw [inv_eq_of_mul_eq_one_right h]; exact y.2

lemma isLocalRing_of_essentiallyEtale {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (h : EssentiallyEtale A B) : IsLocalRing B := by
  obtain ⟨E, _, _, _, q, _, ⟨e⟩⟩ := h
  exact e.toRingEquiv.isLocalRing

lemma formallyEtale_of_essentiallyEtale {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (h : EssentiallyEtale A B) : Algebra.FormallyEtale A B := by
  obtain ⟨E, _, _, _, q, _, ⟨e⟩⟩ := h
  have : Algebra.FormallyEtale E (Localization.AtPrime q) :=
    Algebra.FormallyEtale.of_isLocalization q.primeCompl
  have : Algebra.FormallyEtale A (Localization.AtPrime q) :=
    Algebra.FormallyEtale.comp A E _
  exact Algebra.FormallyEtale.of_equiv e

lemma essFiniteType_of_essentiallyEtale {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (h : EssentiallyEtale A B) : Algebra.EssFiniteType A B := by
  obtain ⟨E, _, _, _, q, _, ⟨e⟩⟩ := h
  have : Algebra.EssFiniteType E (Localization.AtPrime q) :=
    Algebra.EssFiniteType.of_isLocalization _ q.primeCompl
  have : Algebra.EssFiniteType A (Localization.AtPrime q) :=
    Algebra.EssFiniteType.comp A E _
  exact (Algebra.EssFiniteType.iff_of_algEquiv e).1 this

lemma essentiallyEtale_of_algEquiv {A : Type*} {B C : Type v} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra A C] (h : EssentiallyEtale A B) (e : B ≃ₐ[A] C) : EssentiallyEtale A C := by
  obtain ⟨E, _, _, hE, q, hq, ⟨e'⟩⟩ := h
  exact ⟨E, _, _, hE, q, hq, ⟨e'.trans e⟩⟩

end General

section Chart

variable {P K L : Type u} [CommRing P] [Field K] [Field L] [Algebra P K] [Algebra P L]
  [Algebra K L] [IsScalarTower P K L]

def subalgebraInterField (R : Subalgebra P L) (Kt : IntermediateField K L) : Subalgebra P L :=
  R ⊓ Kt.toSubalgebra.restrictScalars P

def integralClosureInterMaximalIdeal (R : Subalgebra P L) [IsLocalRing R] (Kt : IntermediateField K L) : Set L :=
  {x | x ∈ integralClosureIn P Kt ∧ ∃ h : x ∈ R, (⟨x, h⟩ : R) ∈ maximalIdeal R}

instance instAlgebraSubalgebraInterFieldSubalgebra (R : Subalgebra P L) (Kt : IntermediateField K L) : Algebra (subalgebraInterField R Kt) R :=
  (Subalgebra.inclusion (inf_le_left : subalgebraInterField R Kt ≤ R)).toAlgebra

instance instIsScalarTowerSubalgebraInterField (R : Subalgebra P L) (Kt : IntermediateField K L) : IsScalarTower P (subalgebraInterField R Kt) R :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

lemma mem_subalgebraInterField {R : Subalgebra P L} {Kt : IntermediateField K L} {x : L} :
    x ∈ subalgebraInterField R Kt ↔ x ∈ R ∧ x ∈ Kt := Iff.rfl

instance instIsLocalRingSubalgebraInterField (R : Subalgebra P L) [IsLocalRing R] (Kt : IntermediateField K L) :
    IsLocalRing (subalgebraInterField R Kt) := by
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  have key : ∀ c : subalgebraInterField R Kt, IsUnit (⟨c, (mem_subalgebraInterField.1 c.2).1⟩ : R) → IsUnit c := by
    intro c hc
    have hinv := coe_inv_mem_of_isUnit hc
    have hc0 : (c : L) ≠ 0 := by
      intro h0
      have h1 : (⟨c, (mem_subalgebraInterField.1 c.2).1⟩ : R) = 0 := Subtype.ext h0
      rw [h1] at hc; exact not_isUnit_zero hc
    have hmem : (c : L)⁻¹ ∈ subalgebraInterField R Kt := mem_subalgebraInterField.2 ⟨hinv, Kt.inv_mem (mem_subalgebraInterField.1 c.2).2⟩
    refine isUnit_iff_exists_inv.2 ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
    simp [mul_inv_cancel₀ hc0]
  have hab' : (⟨a, (mem_subalgebraInterField.1 a.2).1⟩ : R) + ⟨((1 - a : subalgebraInterField R Kt) : L),
      (mem_subalgebraInterField.1 (1 - a).2).1⟩ = 1 := Subtype.ext (by simp)
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one hab' with h | h
  · exact Or.inl (key a h)
  · exact Or.inr (key (1 - a) h)

lemma integralClosureIn_le_of_isIntegrallyClosed (R : Subalgebra P L) [IsIntegrallyClosed R] (Kt : IntermediateField K L)
    (hKR : ∀ x ∈ Kt, ∃ a ∈ R, ∃ b ∈ R, b ≠ 0 ∧ x * b = a) : integralClosureIn P Kt ≤ R := by
  intro x hx
  obtain ⟨hint, hxK⟩ := mem_integralClosureIn.1 hx
  obtain ⟨a, ha, b, hb, hb0, hxb⟩ := hKR x hxK
  exact mem_of_isIntegral_of_mul_eq R ha hb hb0 hxb (hint.tower_top)

def fracFieldOfSubalgebra [IsDomain P] [IsFractionRing P K] (T : Subalgebra P L) : IntermediateField K L where
  carrier := {x | ∃ a ∈ T, ∃ b ∈ T, b ≠ 0 ∧ x * b = a}
  mul_mem' := by
    rintro x y ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨x * b * (y * d), T.mul_mem ha hc, b * d, T.mul_mem hb hd, mul_ne_zero hb0 hd0, by ring⟩
  add_mem' := by
    rintro x y ⟨a, ha, b, hb, hb0, rfl⟩ ⟨c, hc, d, hd, hd0, rfl⟩
    exact ⟨x * b * d + y * d * b, T.add_mem (T.mul_mem ha hd) (T.mul_mem hc hb), b * d,
      T.mul_mem hb hd, mul_ne_zero hb0 hd0, by ring⟩
  algebraMap_mem' := by
    intro k
    obtain ⟨p, q, hq, rfl⟩ := IsFractionRing.div_surjective (A := P) k
    have hq0 : algebraMap P L q ≠ 0 := by
      rw [IsScalarTower.algebraMap_apply P K L]
      exact (map_ne_zero _).2 (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq)
    refine ⟨algebraMap P L p, T.algebraMap_mem p, algebraMap P L q, T.algebraMap_mem q, hq0, ?_⟩
    have hq0' : algebraMap P K q ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hq
    rw [map_div₀, IsScalarTower.algebraMap_apply P K L p, IsScalarTower.algebraMap_apply P K L q,
      div_mul_cancel₀ _ ((map_ne_zero _).2 hq0')]
  inv_mem' := by
    rintro x ⟨a, ha, b, hb, hb0, hxb⟩
    by_cases hx : x = 0
    · refine ⟨0, T.zero_mem, 1, T.one_mem, one_ne_zero, by simp [hx]⟩
    · refine ⟨b, hb, a, ha, ?_, ?_⟩
      · rw [← hxb]; exact mul_ne_zero hx hb0
      · rw [← hxb]; field_simp

lemma mem_fracFieldOfSubalgebra [IsDomain P] [IsFractionRing P K] {T : Subalgebra P L} {x : L} :
    x ∈ fracFieldOfSubalgebra (K := K) T ↔ ∃ a ∈ T, ∃ b ∈ T, b ≠ 0 ∧ x * b = a := Iff.rfl

lemma mem_fracFieldOfSubalgebra_of_mem [IsDomain P] [IsFractionRing P K] (T : Subalgebra P L) (x : L) (hx : x ∈ T) :
    x ∈ fracFieldOfSubalgebra (K := K) T := ⟨x, hx, 1, T.one_mem, one_ne_zero, mul_one x⟩

lemma charZero_fractionField_of_algebraRat [IsDomain P] [Algebra ℚ P] [IsFractionRing P K] : CharZero K := by
  have : CharZero P := charZero_of_injective_algebraMap (algebraMap ℚ P).injective
  exact charZero_of_injective_algebraMap (IsFractionRing.injective P K)

end Chart

section IndEtale

variable {P R : Type u} [CommRing P] [CommRing R] [Algebra P R]

lemma exists_forall_mem_of_directed {ι : Type u} (Rα : ι → Subalgebra P R)
    (hdir : Directed (· ≤ ·) Rα) (hcov : ∀ r : R, ∃ i, r ∈ Rα i) (s : Finset R) :
    ∃ i, ∀ r ∈ s, r ∈ Rα i := by
  classical
  induction s using Finset.induction_on with
  | empty => obtain ⟨i, -⟩ := hcov 0; exact ⟨i, by simp⟩
  | insert a s _ ih =>
    obtain ⟨i, hi⟩ := ih
    obtain ⟨j, hj⟩ := hcov a
    obtain ⟨k, hik, hjk⟩ := hdir i j
    refine ⟨k, fun r hr => ?_⟩
    rcases Finset.mem_insert.1 hr with rfl | hr
    · exact hjk hj
    · exact hik (hi r hr)

lemma map_maximalIdeal_of_localIndEtale [IsLocalRing P] [IsLocalRing R] (hR : LocalIndEtale P R) :
    (maximalIdeal P).map (algebraMap P R) = maximalIdeal R := by
  obtain ⟨hPR, ι, Rα, hdir, hcov, hα⟩ := hR
  refine le_antisymm ((Ideal.map_le_iff_le_comap).2 ?_) ?_
  · intro x hx
    exact (IsLocalRing.mem_maximalIdeal _).2 fun hu => (IsLocalRing.mem_maximalIdeal _).1 hx
      (isUnit_of_map_unit (algebraMap P R) x hu)
  · intro r hr
    obtain ⟨i, hi⟩ := hcov r
    obtain ⟨hloc, hess⟩ := hα i
    have := isLocalRing_of_essentiallyEtale hess
    have := formallyEtale_of_essentiallyEtale hess
    have := essFiniteType_of_essentiallyEtale hess
    have : IsLocalHom (algebraMap P (Rα i)) := ⟨fun x hx => by
      have : IsUnit ((Rα i).val (algebraMap P (Rα i) x)) := hx.map _
      exact isUnit_of_map_unit (algebraMap P R) x (by simpa using this)⟩
    have hm := Algebra.FormallyUnramified.map_maximalIdeal (R := P) (S := Rα i)
    have hr' : (⟨r, hi⟩ : Rα i) ∈ maximalIdeal (Rα i) :=
      (IsLocalRing.mem_maximalIdeal _).2 fun hu =>
        (IsLocalRing.mem_maximalIdeal _).1 hr (by simpa using hu.map (Rα i).val)
    rw [← hm] at hr'
    have h2 : Ideal.map (algebraMap P R) (maximalIdeal P) = Ideal.map ((Rα i).val : Rα i →+* R)
        (Ideal.map (algebraMap P (Rα i)) (maximalIdeal P)) := by
      rw [Ideal.map_map]; congr 1
    rw [h2]
    exact Ideal.mem_map_of_mem _ hr'

end IndEtale

end Foliation.Curves.Local.Uniformization
