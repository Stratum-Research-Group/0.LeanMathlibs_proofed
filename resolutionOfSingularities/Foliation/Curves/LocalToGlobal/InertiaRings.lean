import Foliation.Curves.LocalToGlobal.KummerDivisorialIdeals
import Foliation.Algebra.FaithfullyFlatDescent
import Foliation.Curves.LocalToGlobal.InertiaInvariantsEtale

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal Algebra

universe u

variable {L : Type u} [Field L] (K : Subfield L) (O : Subring L)

def normalizationSubring : Subring L := (integralClosure O L).toSubring

def normalizationSubringToIntegralClosure : normalizationSubring O →+* integralClosure O L where
  toFun x := ⟨x.1, x.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable {K O}

theorem isIntegral_galois_apply (hOK : ∀ x ∈ O, x ∈ K) (σ : L ≃ₐ[K] L) {x : L} (hx : IsIntegral O x) :
    IsIntegral O (σ x) := by
  obtain ⟨p, hp, hpx⟩ := hx
  refine ⟨p, hp, ?_⟩
  have hc : (σ : L →+* L).comp (algebraMap O L) = algebraMap O L := by
    ext c
    show σ (c : L) = (c : L)
    exact σ.commutes ⟨c, hOK c c.2⟩
  have := Polynomial.hom_eval₂ p (algebraMap O L) (σ : L →+* L) x
  rw [hpx, map_zero, hc] at this
  exact this.symm

variable (K O)

def galInertiaSubgroup (hOK : ∀ x ∈ O, x ∈ K) (mt : Ideal (integralClosure O L)) : Subgroup (L ≃ₐ[K] L) where
  carrier := {σ | ∀ x y : integralClosure O L, (y : L) = σ (x : L) → y - x ∈ mt}
  mul_mem' := by
    intro σ τ hσ hτ x y hxy
    let z : integralClosure O L := ⟨τ x, isIntegral_galois_apply hOK τ x.2⟩
    have h1 := hσ z y hxy
    have h2 := hτ x z rfl
    have : y - x = (y - z) + (z - x) := by ring
    rw [this]; exact mt.add_mem h1 h2
  one_mem' := by
    intro x y hxy
    have : y = x := Subtype.ext hxy
    rw [this, sub_self]; exact mt.zero_mem
  inv_mem' := by
    intro σ hσ x y hxy
    have h1 := hσ y x (by rw [hxy]; simp)
    have : y - x = -(x - y) := by ring
    rw [this]; exact mt.neg_mem h1

def normalizationSubringIdeal (mt : Ideal (integralClosure O L)) : Ideal (normalizationSubring O) := mt.comap (normalizationSubringToIntegralClosure O)

instance instIsPrimeNormalizationSubringIdeal (mt : Ideal (integralClosure O L)) [mt.IsPrime] : (normalizationSubringIdeal O mt).IsPrime :=
  Ideal.comap_isPrime _ _

def localizedNormalization (mt : Ideal (integralClosure O L)) [mt.IsPrime] : Subring L := localizationSubring (normalizationSubring O) (normalizationSubringIdeal O mt)

def inertiaFixedField (hOK : ∀ x ∈ O, x ∈ K) (mt : Ideal (integralClosure O L)) : Subfield L :=
  (IntermediateField.fixedField (galInertiaSubgroup K O hOK mt)).toSubfield

def normalizationInertiaInvariants (hOK : ∀ x ∈ O, x ∈ K) (mt : Ideal (integralClosure O L)) : Subring L :=
  normalizationSubring O ⊓ (inertiaFixedField K O hOK mt).toSubring

theorem normalizationInertiaInvariants_le (hOK : ∀ x ∈ O, x ∈ K) (mt : Ideal (integralClosure O L)) :
    normalizationInertiaInvariants K O hOK mt ≤ normalizationSubring O := inf_le_left

def inertiaInvariantsIdeal (hOK : ∀ x ∈ O, x ∈ K) (mt : Ideal (integralClosure O L)) : Ideal (normalizationInertiaInvariants K O hOK mt) :=
  (normalizationSubringIdeal O mt).comap (Subring.inclusion (normalizationInertiaInvariants_le K O hOK mt))

instance instIsPrimeContractionToNormalizationInBase (hOK : ∀ x ∈ O, x ∈ K) (mt : Ideal (integralClosure O L)) [mt.IsPrime] :
    (inertiaInvariantsIdeal K O hOK mt).IsPrime :=
  Ideal.comap_isPrime _ _

def localizedInertiaInvariants (hOK : ∀ x ∈ O, x ∈ K) (mt : Ideal (integralClosure O L)) [mt.IsPrime] : Subring L :=
  localizationSubring (normalizationInertiaInvariants K O hOK mt) (inertiaInvariantsIdeal K O hOK mt)

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal Algebra

universe u

variable {L : Type u} [Field L] {K : Subfield L} {O : Subring L}

section norm

variable [FiniteDimensional K L] (hOK : ∀ x ∈ O, x ∈ K) (mt : Ideal (integralClosure O L))

noncomputable instance instFintypeGalInertiaSubgroup : Fintype (galInertiaSubgroup K O hOK mt) := Fintype.ofFinite _

noncomputable instance instDecidableEqGalInertiaSubgroup : DecidableEq (galInertiaSubgroup K O hOK mt) := Classical.decEq _

noncomputable def inertiaNorm (s : L) : L := ∏ σ : galInertiaSubgroup K O hOK mt, (σ : L ≃ₐ[K] L) s

theorem inertiaNorm_fixed {τ : L ≃ₐ[K] L} (hτ : τ ∈ galInertiaSubgroup K O hOK mt) (s : L) :
    τ (inertiaNorm hOK mt s) = inertiaNorm hOK mt s := by
  unfold inertiaNorm
  rw [map_prod]
  exact Fintype.prod_equiv (Equiv.mulLeft ⟨τ, hτ⟩) _ _ (fun σ => rfl)

theorem inertiaNorm_mem_inertiaFixedField (s : L) : inertiaNorm hOK mt s ∈ inertiaFixedField K O hOK mt := by
  show inertiaNorm hOK mt s ∈ IntermediateField.fixedField (galInertiaSubgroup K O hOK mt)
  rw [IntermediateField.mem_fixedField_iff]
  intro τ hτ; exact inertiaNorm_fixed hOK mt hτ s

theorem isIntegral_inertiaNorm {s : L} (hs : IsIntegral O s) : IsIntegral O (inertiaNorm hOK mt s) :=
  Subalgebra.prod_mem (integralClosure O L) fun σ _ => isIntegral_galois_apply hOK σ hs

theorem inertiaNorm_eq_mul_prod_erase_one (s : L) :
    inertiaNorm hOK mt s = s * ∏ σ ∈ Finset.univ.erase (1 : galInertiaSubgroup K O hOK mt), (σ : L ≃ₐ[K] L) s := by
  unfold inertiaNorm
  rw [← Finset.mul_prod_erase Finset.univ (fun σ : galInertiaSubgroup K O hOK mt => (σ : L ≃ₐ[K] L) s)
    (Finset.mem_univ 1)]
  rfl

theorem isIntegral_prod_erase_one_galInertiaSubgroup {s : L} (hs : IsIntegral O s) :
    IsIntegral O (∏ σ ∈ Finset.univ.erase (1 : galInertiaSubgroup K O hOK mt), (σ : L ≃ₐ[K] L) s) :=
  Subalgebra.prod_mem (integralClosure O L) fun σ _ => isIntegral_galois_apply hOK σ hs

theorem inertiaNorm_not_mem_of_forall (A : Subring L) (Q : Ideal A) [Q.IsPrime] {s : L}
    (hA : ∀ σ : galInertiaSubgroup K O hOK mt, (σ : L ≃ₐ[K] L) s ∈ A)
    (hQ : ∀ σ : galInertiaSubgroup K O hOK mt, (⟨_, hA σ⟩ : A) ∉ Q) (hN : inertiaNorm hOK mt s ∈ A) :
    (⟨inertiaNorm hOK mt s, hN⟩ : A) ∉ Q := by
  classical
  have e : (⟨inertiaNorm hOK mt s, hN⟩ : A) = ∏ σ : galInertiaSubgroup K O hOK mt, (⟨_, hA σ⟩ : A) := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_finsetProd]; rfl
  rw [e]
  intro hmem
  obtain ⟨σ, -, hσ⟩ := Ideal.IsPrime.prod_mem_iff.1 hmem
  exact hQ σ hσ

end norm

section core

variable (hOK : ∀ x ∈ O, x ∈ K) (mt : Ideal (integralClosure O L)) [mt.IsPrime]

theorem mem_normalizationSubringIdeal {x : normalizationSubring O} : x ∈ normalizationSubringIdeal O mt ↔ (⟨x.1, x.2⟩ : integralClosure O L) ∈ mt := Iff.rfl

theorem galInertiaSubgroup_apply_not_mem_of_not_mem {σ : L ≃ₐ[K] L} (hσ : σ ∈ galInertiaSubgroup K O hOK mt) {s : L} (hs : IsIntegral O s)
    (hsm : (⟨s, hs⟩ : integralClosure O L) ∉ mt) :
    (⟨σ s, isIntegral_galois_apply hOK σ hs⟩ : integralClosure O L) ∉ mt := by
  intro h
  apply hsm
  have h1 := hσ ⟨s, hs⟩ ⟨σ s, isIntegral_galois_apply hOK σ hs⟩ rfl
  have : (⟨s, hs⟩ : integralClosure O L) =
      (⟨σ s, isIntegral_galois_apply hOK σ hs⟩ : integralClosure O L) -
        ((⟨σ s, isIntegral_galois_apply hOK σ hs⟩ : integralClosure O L) - ⟨s, hs⟩) := by ring
  rw [this]; exact mt.sub_mem h h1

theorem mem_localizedNormalization_of_isIntegral {x : L} (hx : IsIntegral O x) : x ∈ localizedNormalization O mt :=
  mem_localizationSubring_of_mem (normalizationSubring O) (normalizationSubringIdeal O mt) (x := x) hx

theorem galInertiaSubgroup_apply_mem_localizedNormalization {σ : L ≃ₐ[K] L} (hσ : σ ∈ galInertiaSubgroup K O hOK mt) {x : L} (hx : x ∈ localizedNormalization O mt) :
    σ x ∈ localizedNormalization O mt := by
  obtain ⟨a, s, hs, hxs⟩ := hx
  have hs' : (⟨s.1, s.2⟩ : integralClosure O L) ∉ mt := hs
  refine ⟨⟨σ a, isIntegral_galois_apply hOK σ a.2⟩, ⟨σ s, isIntegral_galois_apply hOK σ s.2⟩,
    galInertiaSubgroup_apply_not_mem_of_not_mem hOK mt hσ s.2 hs', ?_⟩
  show σ x * σ s = σ a
  rw [← map_mul, hxs]

theorem le_normalizationInertiaInvariants : O ≤ normalizationInertiaInvariants K O hOK mt := by
  intro x hx
  refine ⟨isIntegral_algebraMap (R := O) (x := (⟨x, hx⟩ : O)), ?_⟩
  show x ∈ IntermediateField.fixedField (galInertiaSubgroup K O hOK mt)
  rw [IntermediateField.mem_fixedField_iff]
  intro σ _
  exact σ.commutes ⟨x, hOK x hx⟩

theorem le_localizedInertiaInvariants : O ≤ localizedInertiaInvariants K O hOK mt := fun _ hx =>
  mem_localizationSubring_of_mem (normalizationInertiaInvariants K O hOK mt) (inertiaInvariantsIdeal K O hOK mt) (le_normalizationInertiaInvariants hOK mt hx)

theorem localizedInertiaInvariants_le_localizedNormalization : localizedInertiaInvariants K O hOK mt ≤ localizedNormalization O mt := by
  rintro x ⟨a, s, hs, hxs⟩
  exact ⟨Subring.inclusion (normalizationInertiaInvariants_le K O hOK mt) a, Subring.inclusion (normalizationInertiaInvariants_le K O hOK mt) s, hs, hxs⟩

def algebraLocalizedInertiaInvariants : Algebra O (localizedInertiaInvariants K O hOK mt) := (Subring.inclusion (le_localizedInertiaInvariants hOK mt)).toAlgebra

variable [FiniteDimensional K L]

theorem mem_localizedInertiaInvariants_iff (x : L) : x ∈ localizedInertiaInvariants K O hOK mt ↔ x ∈ localizedNormalization O mt ∧ x ∈ inertiaFixedField K O hOK mt := by
  constructor
  · intro hx
    refine ⟨localizedInertiaInvariants_le_localizedNormalization hOK mt hx, ?_⟩
    obtain ⟨a, s, hs, hxs⟩ := hx
    have hs0 : (s : L) ≠ 0 := coe_ne_zero_of_not_mem_prime _ _ hs
    have : x = a / s := by rw [← hxs]; field_simp
    rw [this]; exact (inertiaFixedField K O hOK mt).div_mem a.2.2 s.2.2
  · rintro ⟨⟨a, t, ht, hxt⟩, hxLI⟩
    have ht' : (⟨t.1, t.2⟩ : integralClosure O L) ∉ mt := ht
    set N := inertiaNorm hOK mt (t : L)
    have hNint : IsIntegral O N := isIntegral_inertiaNorm hOK mt t.2
    have hNI : N ∈ normalizationInertiaInvariants K O hOK mt := ⟨hNint, inertiaNorm_mem_inertiaFixedField hOK mt _⟩
    have hNq : (⟨N, hNI⟩ : normalizationInertiaInvariants K O hOK mt) ∉ inertiaInvariantsIdeal K O hOK mt := by
      have := inertiaNorm_not_mem_of_forall hOK mt (normalizationSubring O) (normalizationSubringIdeal O mt) (s := (t : L))
        (fun σ => isIntegral_galois_apply hOK σ t.2) (fun σ => galInertiaSubgroup_apply_not_mem_of_not_mem hOK mt σ.2 t.2 ht') hNint
      exact this
    have hxN : x * N ∈ normalizationInertiaInvariants K O hOK mt := by
      refine ⟨?_, (inertiaFixedField K O hOK mt).mul_mem hxLI (inertiaNorm_mem_inertiaFixedField hOK mt _)⟩
      have e : x * N = a * ∏ σ ∈ Finset.univ.erase (1 : galInertiaSubgroup K O hOK mt), (σ : L ≃ₐ[K] L) t := by
        rw [show N = _ from inertiaNorm_eq_mul_prod_erase_one hOK mt (t : L), ← mul_assoc, hxt]
      rw [e]
      exact (integralClosure O L).mul_mem a.2 (isIntegral_prod_erase_one_galInertiaSubgroup hOK mt t.2)
    exact ⟨⟨x * N, hxN⟩, ⟨N, hNI⟩, hNq, rfl⟩

end core

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal Algebra IsLocalRing

universe u

variable {L : Type u} [Field L] {K : Subfield L} {O : Subring L}
  (hOK : ∀ x ∈ O, x ∈ K) (mt : Ideal (integralClosure O L)) [mt.IsPrime]

theorem mem_inertiaFixedField_of_mem {x : L} (hx : x ∈ K) : x ∈ inertiaFixedField K O hOK mt := by
  show x ∈ IntermediateField.fixedField (galInertiaSubgroup K O hOK mt)
  rw [IntermediateField.mem_fixedField_iff]
  intro σ _
  exact σ.commutes ⟨x, hx⟩

include hOK in

theorem galois_apply_eq_mul_of_pow_mem {m : ℕ} (hm : 0 < m) {ν : L} (hν : ν ≠ 0) (hG : ν ^ m ∈ O) (σ : L ≃ₐ[K] L) :
    ∃ ζ ∈ localizedNormalization O mt, σ ν = ζ * ν := by
  refine ⟨σ ν / ν, mem_localizedNormalization_of_isIntegral mt ?_, by rw [div_mul_cancel₀ _ hν]⟩
  have hζ : (σ ν / ν) ^ m = 1 := by
    rw [div_pow, ← map_pow]
    rw [show σ (ν ^ m) = ν ^ m from σ.commutes ⟨ν ^ m, hOK _ hG⟩]
    exact div_self (pow_ne_zero _ hν)
  exact ⟨Polynomial.X ^ m - 1, Polynomial.monic_X_pow_sub_C 1 (by omega), by simp [hζ]⟩

theorem galInertiaSubgroup_apply_not_mem_span_of_not_mem {m : ℕ} (hm : 0 < m) {ν : localizedNormalization O mt} (hν : ν ≠ 0) (hG : (ν : L) ^ m ∈ O)
    {σ : L ≃ₐ[K] L} (hσ : σ ∈ galInertiaSubgroup K O hOK mt) {s : L} (hs : s ∈ localizedNormalization O mt)
    (hsn : (⟨s, hs⟩ : localizedNormalization O mt) ∉ Ideal.span {ν}) (hσs : σ s ∈ localizedNormalization O mt) :
    (⟨σ s, hσs⟩ : localizedNormalization O mt) ∉ Ideal.span {ν} := by
  intro h
  apply hsn
  rw [Ideal.mem_span_singleton'] at h ⊢
  obtain ⟨z, hz⟩ := h
  have hz' : (z : L) * ν = σ s := congrArg Subtype.val hz
  have hν' : (ν : L) ≠ 0 := fun h0 => hν (Subtype.ext h0)
  have hinv : σ⁻¹ ∈ galInertiaSubgroup K O hOK mt := (galInertiaSubgroup K O hOK mt).inv_mem hσ
  obtain ⟨ζ, hζ, hζν⟩ := galois_apply_eq_mul_of_pow_mem hOK mt hm hν' hG σ⁻¹
  have hz2 : σ⁻¹ (z : L) ∈ localizedNormalization O mt := galInertiaSubgroup_apply_mem_localizedNormalization hOK mt hinv z.2
  refine ⟨⟨σ⁻¹ (z : L), hz2⟩ * ⟨ζ, hζ⟩, Subtype.ext ?_⟩
  show σ⁻¹ (z : L) * ζ * ν = s
  have : s = σ⁻¹ (σ s) := by simp
  rw [this, ← hz', map_mul, hζν]; ring

variable [FiniteDimensional K L]

theorem mem_localizationSet_localizedInertiaInvariants_of_mem_localizationSet {r m : ℕ} (hm : 0 < m) (n : Fin r → localizedNormalization O mt) (hn0 : ∀ i, n i ≠ 0)
    (hprime : ∀ i, (Ideal.span {n i}).IsPrime)
    (hG : ∀ i, (n i : L) ^ m ∈ O) (i : Fin r) (x : L) (hxLI : x ∈ inertiaFixedField K O hOK mt)
    (hx : x ∈ localizationSet (localizedNormalization O mt) (Ideal.span {n i})) :
    x ∈ localizationSet (localizedInertiaInvariants K O hOK mt) (contractedGeneratorIdeal (localizedNormalization O mt) n (localizedInertiaInvariants_le_localizedNormalization hOK mt) i) := by
  have := hprime i
  obtain ⟨y, s, hs, hxs⟩ := hx
  obtain ⟨s1, t, ht, hst⟩ : ∃ a b : normalizationSubring O, b ∉ normalizationSubringIdeal O mt ∧ (s : L) * b = a := s.2
  have ht' : (⟨t.1, t.2⟩ : integralClosure O L) ∉ mt := ht
  have ht0 : (t : L) ≠ 0 := coe_ne_zero_of_not_mem_prime _ _ ht
  have htinv : (t : L)⁻¹ ∈ localizedNormalization O mt := inv_mem_localizationSubring (normalizationSubring O) (normalizationSubringIdeal O mt) ht
  have htOt : (t : L) ∈ localizedNormalization O mt := mem_localizedNormalization_of_isIntegral mt t.2
  have hs1Ot : (s1 : L) ∈ localizedNormalization O mt := mem_localizedNormalization_of_isIntegral mt s1.2
  have hs1 : (⟨s1, hs1Ot⟩ : localizedNormalization O mt) ∉ Ideal.span {n i} := by
    intro h; apply hs
    rw [Ideal.mem_span_singleton'] at h ⊢
    obtain ⟨c, hc⟩ := h
    have hc' : (c : L) * n i = s1 := congrArg Subtype.val hc
    refine ⟨c * ⟨(t : L)⁻¹, htinv⟩, Subtype.ext ?_⟩
    show (c : L) * (t : L)⁻¹ * n i = s
    rw [mul_right_comm, hc', ← hst]; field_simp
  have hA : ∀ σ : galInertiaSubgroup K O hOK mt, (σ : L ≃ₐ[K] L) (s1 : L) ∈ localizedNormalization O mt :=
    fun σ => mem_localizedNormalization_of_isIntegral mt (isIntegral_galois_apply hOK σ s1.2)
  have hQ : ∀ σ : galInertiaSubgroup K O hOK mt, (⟨_, hA σ⟩ : localizedNormalization O mt) ∉ Ideal.span {n i} :=
    fun σ => galInertiaSubgroup_apply_not_mem_span_of_not_mem hOK mt hm (hn0 i) (hG i) σ.2 hs1Ot hs1 (hA σ)
  set N := inertiaNorm hOK mt (s1 : L)
  have hNint : IsIntegral O N := isIntegral_inertiaNorm hOK mt s1.2
  have hNOt : N ∈ localizedNormalization O mt := mem_localizedNormalization_of_isIntegral mt hNint
  have hNspan := inertiaNorm_not_mem_of_forall hOK mt (localizedNormalization O mt) (Ideal.span {n i}) hA hQ hNOt
  have hNI : N ∈ normalizationInertiaInvariants K O hOK mt := ⟨hNint, inertiaNorm_mem_inertiaFixedField hOK mt _⟩
  have hNOI : N ∈ localizedInertiaInvariants K O hOK mt := mem_localizationSubring_of_mem _ _ hNI
  have hNP : (⟨N, hNOI⟩ : localizedInertiaInvariants K O hOK mt) ∉ contractedGeneratorIdeal (localizedNormalization O mt) n (localizedInertiaInvariants_le_localizedNormalization hOK mt) i := by
    rw [mem_contractedGeneratorIdeal]
    rintro ⟨z, hz, hNz⟩
    apply hNspan
    rw [Ideal.mem_span_singleton']
    refine ⟨⟨z, hz⟩, Subtype.ext ?_⟩
    show z * (n i : L) = N
    rw [mul_comm]; exact hNz.symm
  have hxN : x * N ∈ localizedInertiaInvariants K O hOK mt := by
    rw [mem_localizedInertiaInvariants_iff]
    refine ⟨?_, (inertiaFixedField K O hOK mt).mul_mem hxLI (inertiaNorm_mem_inertiaFixedField hOK mt _)⟩
    have e : x * N = (y : L) * t *
        ∏ σ ∈ Finset.univ.erase (1 : galInertiaSubgroup K O hOK mt), (σ : L ≃ₐ[K] L) (s1 : L) := by
      rw [show N = _ from inertiaNorm_eq_mul_prod_erase_one hOK mt (s1 : L), ← hst, ← hxs]; ring
    rw [e]
    exact (localizedNormalization O mt).mul_mem ((localizedNormalization O mt).mul_mem y.2 htOt)
      (mem_localizedNormalization_of_isIntegral mt (isIntegral_prod_erase_one_galInertiaSubgroup hOK mt s1.2))
  exact ⟨⟨x * N, hxN⟩, ⟨N, hNOI⟩, hNP, rfl⟩

theorem localizedNormalization_inter_field_subset [IsLocalRing O] [mt.IsMaximal] (hfrac : ∀ x ∈ K, x ∈ fractionSet O)
    (hEt : @EssentiallyEtale O (localizedInertiaInvariants K O hOK mt) _ _ (algebraLocalizedInertiaInvariants hOK mt)) (x : L) (hxOt : x ∈ localizedNormalization O mt)
    (hxK : x ∈ K) : x ∈ O := by
  letI := algebraLocalizedInertiaInvariants hOK mt
  have : Module.Flat O (localizedInertiaInvariants K O hOK mt) := flat_of_essentiallyEtale hEt
  have : IsLocalRing (localizedInertiaInvariants K O hOK mt) := Local.Uniformization.isLocalRing_of_essentiallyEtale hEt
  have hmax : mt.comap (algebraMap O (integralClosure O L)) = maximalIdeal O :=
    IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_under_of_isIntegral_of_isMaximal mt)
  have hloc : IsLocalHom (algebraMap O (localizedInertiaInvariants K O hOK mt)) := by
    refine ⟨fun p hp => ?_⟩
    by_contra hnu
    have hpm : p ∈ maximalIdeal O := hnu
    rw [← hmax, Ideal.mem_comap] at hpm
    obtain ⟨v, hv⟩ := hp
    have hinvL : (((v⁻¹ : (localizedInertiaInvariants K O hOK mt)ˣ) : localizedInertiaInvariants K O hOK mt) : L) * (p : L) = 1 := by
      have h1 : ((v⁻¹ : (localizedInertiaInvariants K O hOK mt)ˣ) : localizedInertiaInvariants K O hOK mt) * algebraMap O _ p = 1 := by
        rw [← hv]; exact Units.inv_mul v
      exact congrArg Subtype.val h1
    obtain ⟨a, s, hs, has⟩ : ∃ a s : normalizationInertiaInvariants K O hOK mt, s ∉ inertiaInvariantsIdeal K O hOK mt ∧
        (((v⁻¹ : (localizedInertiaInvariants K O hOK mt)ˣ) : localizedInertiaInvariants K O hOK mt) : L) * s = a :=
      ((v⁻¹ : (localizedInertiaInvariants K O hOK mt)ˣ) : localizedInertiaInvariants K O hOK mt).2
    apply hs
    have hsap : (s : L) = a * p := by
      calc (s : L) = s * ((((v⁻¹ : (localizedInertiaInvariants K O hOK mt)ˣ) : localizedInertiaInvariants K O hOK mt) : L) * p) := by
            rw [hinvL, mul_one]
        _ = ((((v⁻¹ : (localizedInertiaInvariants K O hOK mt)ˣ) : localizedInertiaInvariants K O hOK mt) : L) * s) * p := by ring
        _ = a * p := by rw [has]
    have : (⟨(s : L), (normalizationInertiaInvariants_le K O hOK mt s.2)⟩ : integralClosure O L) =
        ⟨(a : L), (normalizationInertiaInvariants_le K O hOK mt a.2)⟩ * algebraMap O (integralClosure O L) p :=
      Subtype.ext hsap
    show (⟨(s : L), (normalizationInertiaInvariants_le K O hOK mt s.2)⟩ : integralClosure O L) ∈ mt
    rw [this]; exact mt.mul_mem_left _ hpm
  have : Module.FaithfullyFlat O (localizedInertiaInvariants K O hOK mt) := Module.FaithfullyFlat.of_flat_of_isLocalHom
  obtain ⟨a, b, hb, hab⟩ := hfrac x hxK
  have hxOI : x ∈ localizedInertiaInvariants K O hOK mt := (mem_localizedInertiaInvariants_iff hOK mt x).2 ⟨hxOt, mem_inertiaFixedField_of_mem hOK mt hxK⟩
  have hdvd : algebraMap O (localizedInertiaInvariants K O hOK mt) b ∣ algebraMap O (localizedInertiaInvariants K O hOK mt) a :=
    ⟨⟨x, hxOI⟩, Subtype.ext (by show (a : L) = b * x; rw [← hab, mul_comm])⟩
  obtain ⟨c, hc⟩ := (faithfullyFlatDescentDivisibilityIdeals O (localizedInertiaInvariants K O hOK mt)).1 a b hdvd
  have hb0 : (b : L) ≠ 0 := fun h => hb (Subtype.ext h)
  have hxc : x = c := by
    have h1 : (a : L) = b * c := congrArg Subtype.val hc
    apply mul_left_cancel₀ hb0
    rw [← h1, ← hab, mul_comm]
  rw [hxc]; exact c.2

theorem isKummerInertiaTower_of_essentiallyEtale [IsLocalRing O] [mt.IsMaximal] (hfrac : ∀ x, x ∈ K ↔ x ∈ fractionSet O)
    (hEt : @EssentiallyEtale O (localizedInertiaInvariants K O hOK mt) _ _ (algebraLocalizedInertiaInvariants hOK mt)) {r : ℕ} (n : Fin r → localizedNormalization O mt) (m : ℕ)
    (hm : 0 < m) (hprime : ∀ i, (Ideal.span {n i}).IsPrime) (hne : ∀ i, n i ≠ 0)
    (hindep : ∀ i j, i ≠ j → n j ∉ Ideal.span {n i}) (hG : ∀ i, (n i : L) ^ m ∈ O) :
    @IsKummerInertiaTower L _ K (inertiaFixedField K O hOK mt) O (localizedInertiaInvariants K O hOK mt) (localizedNormalization O mt) (algebraLocalizedInertiaInvariants hOK mt) r n m :=
  @IsKummerInertiaTower.mk L _ K (inertiaFixedField K O hOK mt) O (localizedInertiaInvariants K O hOK mt) (localizedNormalization O mt) (algebraLocalizedInertiaInvariants hOK mt) r n m hm
    (le_localizedInertiaInvariants hOK mt) (localizedInertiaInvariants_le_localizedNormalization hOK mt) (fun _ => rfl) hOK (fun _ hx => mem_inertiaFixedField_of_mem hOK mt hx)
    (fun x hx => (hfrac x).1 hx) (mem_localizedInertiaInvariants_iff hOK mt) (fun x hx hxK => localizedNormalization_inter_field_subset hOK mt
      (fun y hy => (hfrac y).1 hy) hEt x hx hxK) hprime hne hindep hG
    (fun i x hx hxV => mem_localizationSet_localizedInertiaInvariants_of_mem_localizationSet hOK mt hm n hne hprime hG i x hx hxV)

end Foliation.Curves.LocalToGlobal

namespace Foliation.Curves.LocalToGlobal

open LocalToGlobal Algebra IsLocalRing

universe u

variable {L : Type u} [Field L] {K : Subfield L} {O : Subring L}
  (hOK : ∀ x ∈ O, x ∈ K) (mt : Ideal (integralClosure O L))

def algebraBaseField : Algebra O K := (Subring.inclusion (show O ≤ K.toSubring from hOK)).toAlgebra

theorem isScalarTower_base_field : letI := algebraBaseField hOK; IsScalarTower O K L := by
  letI := algebraBaseField hOK
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

theorem isFractionRing_base_field (hfrac : ∀ x, x ∈ K ↔ x ∈ fractionSet O) :
    letI := algebraBaseField hOK; IsFractionRing O K := by
  letI := algebraBaseField hOK
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    refine isUnit_iff_ne_zero.2 fun h => ?_
    have hy0 : y ≠ 0 := nonZeroDivisors.ne_zero hy
    apply hy0
    have h' : ((algebraMap O K y : K) : L) = 0 := congrArg Subtype.val h
    exact Subtype.ext h'
  · intro z
    obtain ⟨a, b, hb, hab⟩ := (hfrac z).1 z.2
    refine ⟨⟨a, ⟨b, mem_nonZeroDivisors_of_ne_zero hb⟩⟩, Subtype.ext ?_⟩
    exact hab
  · intro x y hxy
    refine ⟨1, ?_⟩
    have h' : ((algebraMap O K x : K) : L) = ((algebraMap O K y : K) : L) := congrArg Subtype.val hxy
    have : x = y := Subtype.ext h'
    rw [this]

theorem essentiallyEtale_localizedInertiaInvariants [FiniteDimensional K L] [IsGalois K L] [IsNoetherianRing O] [IsIntegrallyClosed O]
    [IsLocalRing O] [mt.IsMaximal] (hfrac : ∀ x, x ∈ K ↔ x ∈ fractionSet O)
    [Module.Finite O (integralClosure O L)]
    (hE29 : UnramifiedOverNormalIsEssentiallyEtale.{u}) (hE30 : UnramifiedIffLeInertiaField.{u}) :
    @EssentiallyEtale O (localizedInertiaInvariants K O hOK mt) _ _ (algebraLocalizedInertiaInvariants hOK mt) := by
  letI := algebraBaseField hOK
  haveI : IsScalarTower O K L := isScalarTower_base_field hOK
  haveI : IsFractionRing O K := isFractionRing_base_field hOK hfrac
  have hEB := inertiaInvariants_localization_essentiallyEtale hE29 hE30 O K L mt (galInertiaSubgroup K O hOK mt) (fun σ => Iff.rfl)
  set F' := IntermediateField.fixedField (galInertiaSubgroup K O hOK mt)
  set q := primeBelowIntermediate F' mt
  let B' := integralClosureIn O F'
  have hBI : ∀ x : B', (x : L) ∈ normalizationInertiaInvariants K O hOK mt := fun x =>
    ⟨(mem_integralClosureIn.1 x.2).1, (mem_integralClosureIn.1 x.2).2⟩
  let f : B' →+* localizedInertiaInvariants K O hOK mt :=
    { toFun := fun x => ⟨x, mem_localizationSubring_of_mem _ _ (hBI x)⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  letI : Algebra B' (localizedInertiaInvariants K O hOK mt) := f.toAlgebra
  letI := algebraLocalizedInertiaInvariants hOK mt
  have hq : ∀ x : B', x ∈ q ↔ (⟨x, hBI x⟩ : normalizationInertiaInvariants K O hOK mt) ∈ inertiaInvariantsIdeal K O hOK mt := fun x => Iff.rfl
  have : IsScalarTower O B' (localizedInertiaInvariants K O hOK mt) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hloc : IsLocalization q.primeCompl (localizedInertiaInvariants K O hOK mt) := by
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨y, hy⟩
      have hy' : (⟨y, hBI y⟩ : normalizationInertiaInvariants K O hOK mt) ∉ inertiaInvariantsIdeal K O hOK mt := fun h => hy ((hq y).2 h)
      have h1 : algebraMap B' (localizedInertiaInvariants K O hOK mt) y * ⟨(y : L)⁻¹, inv_mem_localizationSubring _ _ hy'⟩ = 1 := by
        apply Subtype.ext
        show (y : L) * (y : L)⁻¹ = 1
        exact mul_inv_cancel₀ (coe_ne_zero_of_not_mem_prime _ _ hy')
      exact ⟨⟨_, _, h1, (mul_comm _ _).trans h1⟩, rfl⟩
    · intro z
      obtain ⟨a, s, hs, hzs⟩ : ∃ a s : normalizationInertiaInvariants K O hOK mt, s ∉ inertiaInvariantsIdeal K O hOK mt ∧ (z : L) * s = a := z.2
      have ha : (a : L) ∈ B' := mem_integralClosureIn.2 ⟨a.2.1, a.2.2⟩
      have hsB : (s : L) ∈ B' := mem_integralClosureIn.2 ⟨s.2.1, s.2.2⟩
      refine ⟨⟨⟨a, ha⟩, ⟨⟨s, hsB⟩, fun h => hs ((hq _).1 h)⟩⟩, Subtype.ext ?_⟩
      exact hzs
    · intro x y hxy
      refine ⟨1, ?_⟩
      have h' : ((algebraMap B' (localizedInertiaInvariants K O hOK mt) x : localizedInertiaInvariants K O hOK mt) : L) =
          ((algebraMap B' (localizedInertiaInvariants K O hOK mt) y : localizedInertiaInvariants K O hOK mt) : L) := congrArg Subtype.val hxy
      have : x = y := Subtype.ext h'
      rw [this]
  let e : Localization.AtPrime q ≃ₐ[B'] localizedInertiaInvariants K O hOK mt :=
    IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (localizedInertiaInvariants K O hOK mt)
  exact Local.Uniformization.essentiallyEtale_of_algEquiv hEB (e.restrictScalars O)

end Foliation.Curves.LocalToGlobal
