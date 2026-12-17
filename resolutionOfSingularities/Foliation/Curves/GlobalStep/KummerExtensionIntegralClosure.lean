import Foliation.Curves.GlobalStep.RootChartExistence
import Foliation.Curves.GlobalStep.PowersOfIteratesInBaseField

namespace Foliation.Curves.GlobalStep
open Desingularization.LogRegularModels Compat.Torification Desingularization.SemistableReduction.BirationalAlgebra Compat.Algebra

universe u

section alg
variable {k L : Type u} [Field k] [Field L] [Algebra k L]

theorem exists_pow_mul_iterate_derivation_eq_mul (δ : Derivation k L L) (B : Subalgebra k L) {ε t φ : L} (hε : ε ≠ 0) (ht0 : t ≠ 0) (hφ : φ ≠ 0)
    (hB : ∀ x ∈ B, ε * δ x ∈ B) (htε : t / ε ∈ B) (hdt : ε * δ t / t ∈ B) (hdφ : ε * δ φ / φ ∈ B)
    {f : L} (hf : ∃ b ∈ B, f = φ * b) : ∀ j : ℕ, ∃ b ∈ B, t ^ j * (⇑δ)^[j] f = φ * b := by
  intro j
  induction j with
  | zero => simpa using hf
  | succ j ih =>
    obtain ⟨b, hb, hx⟩ := ih
    have key : t ^ (j + 1) * (⇑δ)^[j + 1] f =
        t * δ (t ^ j * (⇑δ)^[j] f) - (j : L) * δ t * (t ^ j * (⇑δ)^[j] f) := by
      rw [Function.iterate_succ_apply', Derivation.leibniz, Derivation.leibniz_pow]
      simp only [smul_eq_mul, nsmul_eq_mul]
      rcases j with _ | j
      · simp
      · simp only [Nat.add_sub_cancel]
        push_cast
        ring
    have hj : ((j : ℕ) : L) ∈ B := by
      have := B.algebraMap_mem (j : k)
      simpa using this
    refine ⟨(t / ε) * (ε * δ φ / φ * b + ε * δ b) - (j : L) * (t / ε) * (ε * δ t / t) * b, ?_, ?_⟩
    · refine B.sub_mem (B.mul_mem htε (B.add_mem (B.mul_mem hdφ hb) (hB b hb))) ?_
      exact B.mul_mem (B.mul_mem (B.mul_mem hj htε) hdt) hb
    · rw [key, hx, Derivation.leibniz]
      simp only [smul_eq_mul]
      field_simp
      ring

end alg

section loc
variable {k K L : Type u} [Field k] [Field K] [Algebra k K] [Field L] [Algebra K L] [Algebra k L]
  [IsScalarTower k K L]

def localizedIntegralClosure (A R : Subalgebra k K) (L : Type u) [Field L] [Algebra K L] [Algebra k L] [IsScalarTower k K L] :
    Subalgebra k L where
  carrier := {z | ∃ s ∈ A, IsUnitIn R s ∧ IsIntegral A (algebraMap K L s * z)}
  mul_mem' := by
    rintro z₁ z₂ ⟨s₁, hs₁, hu₁, hi₁⟩ ⟨s₂, hs₂, hu₂, hi₂⟩
    refine ⟨s₁ * s₂, A.mul_mem hs₁ hs₂, ?_, ?_⟩
    · exact ⟨R.mul_mem hu₁.1 hu₂.1, mul_ne_zero hu₁.2.1 hu₂.2.1, by
        rw [mul_inv]; exact R.mul_mem hu₁.2.2 hu₂.2.2⟩
    · have : algebraMap K L (s₁ * s₂) * (z₁ * z₂) = (algebraMap K L s₁ * z₁) * (algebraMap K L s₂ * z₂) := by
        rw [map_mul]; ring
      rw [this]; exact hi₁.mul hi₂
  add_mem' := by
    rintro z₁ z₂ ⟨s₁, hs₁, hu₁, hi₁⟩ ⟨s₂, hs₂, hu₂, hi₂⟩
    refine ⟨s₁ * s₂, A.mul_mem hs₁ hs₂, ?_, ?_⟩
    · exact ⟨R.mul_mem hu₁.1 hu₂.1, mul_ne_zero hu₁.2.1 hu₂.2.1, by
        rw [mul_inv]; exact R.mul_mem hu₁.2.2 hu₂.2.2⟩
    · have e : algebraMap K L (s₁ * s₂) * (z₁ + z₂) =
          algebraMap K L s₂ * (algebraMap K L s₁ * z₁) + algebraMap K L s₁ * (algebraMap K L s₂ * z₂) := by
        rw [map_mul]; ring
      have i₁ : IsIntegral A (algebraMap K L s₁) := by
        have : algebraMap K L s₁ = algebraMap A L ⟨s₁, hs₁⟩ := rfl
        rw [this]; exact isIntegral_algebraMap
      have i₂ : IsIntegral A (algebraMap K L s₂) := by
        have : algebraMap K L s₂ = algebraMap A L ⟨s₂, hs₂⟩ := rfl
        rw [this]; exact isIntegral_algebraMap
      rw [e]; exact (i₂.mul hi₁).add (i₁.mul hi₂)
  algebraMap_mem' := fun c => by
    refine ⟨1, A.one_mem, ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩, ?_⟩
    rw [map_one, one_mul]
    have : algebraMap k L c = algebraMap A L (algebraMap k A c) := by
      rw [IsScalarTower.algebraMap_apply k K L]; rfl
    rw [this]; exact isIntegral_algebraMap

theorem mem_localizedIntegralClosure {A R : Subalgebra k K} {z : L} :
    z ∈ localizedIntegralClosure A R L ↔ ∃ s ∈ A, IsUnitIn R s ∧ IsIntegral A (algebraMap K L s * z) := Iff.rfl

theorem mem_localizedIntegralClosure_of_isIntegral {A R : Subalgebra k K} {z : L} (h : IsIntegral A z) : z ∈ localizedIntegralClosure A R L :=
  ⟨1, A.one_mem, ⟨R.one_mem, one_ne_zero, by rw [inv_one]; exact R.one_mem⟩, by rwa [map_one, one_mul]⟩

theorem isIntegral_algebraMap_of_mem {A : Subalgebra k K} {a : K} (ha : a ∈ A) : IsIntegral A (algebraMap K L a) := by
  have : algebraMap K L a = algebraMap A L ⟨a, ha⟩ := rfl
  rw [this]; exact isIntegral_algebraMap

theorem algebraMap_mem_localizedIntegralClosure_of_mem {A R : Subalgebra k K} (hAR : IsLocalizationOf A R) {x : K} (hx : x ∈ R) :
    algebraMap K L x ∈ localizedIntegralClosure A R L := by
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hAR.2 x hx
  refine ⟨b, hb, hu, ?_⟩
  have : algebraMap K L b * algebraMap K L (a / b) = algebraMap K L a := by
    rw [← map_mul, mul_div_cancel₀ _ hu.2.1]
  rw [this]; exact isIntegral_algebraMap_of_mem ha

theorem mem_of_algebraMap_mem_localizedIntegralClosure {A R : Subalgebra k K} (hA : ∀ x : K, IsIntegral A x → x ∈ A) (hAR : A ≤ R) {x : K}
    (hx : algebraMap K L x ∈ localizedIntegralClosure A R L) : x ∈ R := by
  obtain ⟨s, hs, hu, hi⟩ := hx
  rw [← map_mul] at hi
  have hi' : IsIntegral A (s * x) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom A K L) (algebraMap K L).injective).1 hi
  have hsx : s * x ∈ R := hAR (hA _ hi')
  have : x = s⁻¹ * (s * x) := by rw [← mul_assoc, inv_mul_cancel₀ hu.2.1, one_mul]
  rw [this]; exact R.mul_mem hu.2.2 hsx

theorem derivation_mem_localizedIntegralClosure {A R : Subalgebra k K} (δ : Derivation k L L) (hδ : ∀ z : L, IsIntegral A z → IsIntegral A (δ z))
    {z : L} (hz : z ∈ localizedIntegralClosure A R L) : δ z ∈ localizedIntegralClosure A R L := by
  obtain ⟨s, hs, hu, hi⟩ := hz
  refine ⟨s * s, A.mul_mem hs hs, ⟨R.mul_mem hu.1 hu.1, mul_ne_zero hu.2.1 hu.2.1, by
    rw [mul_inv]; exact R.mul_mem hu.2.2 hu.2.2⟩, ?_⟩
  have e : algebraMap K L (s * s) * δ z =
      algebraMap K L s * δ (algebraMap K L s * z) - (algebraMap K L s * z) * δ (algebraMap K L s) := by
    rw [Derivation.leibniz, map_mul]; simp only [smul_eq_mul]; ring
  rw [e]
  have i₁ := isIntegral_algebraMap_of_mem (L := L) hs
  exact (i₁.mul (hδ _ hi)).sub (hi.mul (hδ _ i₁))

theorem mem_localizedIntegralClosure_of_pow_eq {A R : Subalgebra k K} (hAR : IsLocalizationOf A R) {y : K} (hy : y ∈ R) {z : L} {n : ℕ} (hn : 0 < n)
    (hz : z ^ n = algebraMap K L y) : z ∈ localizedIntegralClosure A R L := by
  obtain ⟨a, ha, b, hb, hu, rfl⟩ := hAR.2 y hy
  refine ⟨b, hb, hu, ?_⟩
  refine IsIntegral.of_pow hn ?_
  have : (algebraMap K L b * z) ^ n = algebraMap K L (a * b ^ (n - 1)) := by
    rw [mul_pow, hz, ← map_pow, ← map_mul]
    congr 1
    have hb0 := hu.2.1
    have : b ^ n = b ^ (n - 1) * b := by rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [this]; field_simp
  rw [this]; exact isIntegral_algebraMap_of_mem (A.mul_mem ha (A.pow_mem hb _))

end loc

section field
variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K]

theorem exists_kummerExtension_derivation_extending (D : Derivation k K K) (l G T e : K) {m N : ℕ} (hm : 0 < m) (hN : 0 < N) :
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : Algebra k L) (_ : IsScalarTower k K L)
      (g t ε : L) (δ : Derivation k L L), g ^ m = algebraMap K L G ∧ t ^ m = algebraMap K L T ∧
        ε ^ N = algebraMap K L e ∧ IntermediateField.adjoin K ({g, t, ε} : Set L) = ⊤ ∧
        ∀ a : K, δ (algebraMap K L a) = g⁻¹ * algebraMap K L (l * D a) := by
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  let Ω := AlgebraicClosure K
  obtain ⟨g, hg⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω G) hm
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω T) hm
  obtain ⟨ε, hε⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω e) hN
  let S : Set Ω := {g, t, ε}
  let E : IntermediateField K Ω := IntermediateField.adjoin K S
  have hSint : ∀ x ∈ S, IsIntegral K x := by
    rintro x (rfl | rfl | rfl)
    · exact IsIntegral.of_pow hm (by rw [hg]; exact isIntegral_algebraMap)
    · exact IsIntegral.of_pow hm (by rw [ht]; exact isIntegral_algebraMap)
    · exact IsIntegral.of_pow hN (by rw [hε]; exact isIntegral_algebraMap)
  have : Finite S := (Set.toFinite S)
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin hSint
  have : Algebra.IsAlgebraic K E := Algebra.IsAlgebraic.of_finite K E
  let g' : E := ⟨g, IntermediateField.subset_adjoin K S (by simp [S])⟩
  let t' : E := ⟨t, IntermediateField.subset_adjoin K S (by simp [S])⟩
  let ε' : E := ⟨ε, IntermediateField.subset_adjoin K S (by simp [S])⟩
  have hg' : g' ^ m = algebraMap K E G := Subtype.ext (by simpa using hg)
  have ht' : t' ^ m = algebraMap K E T := Subtype.ext (by simpa using ht)
  have hε' : ε' ^ N = algebraMap K E e := Subtype.ext (by simpa using hε)
  have hgen : IntermediateField.adjoin K ({g', t', ε'} : Set E) = ⊤ := by
    have e : ({g', t', ε'} : Set E) = (Subtype.val : E → Ω) ⁻¹' S := by
      ext x; constructor
      · rintro (rfl | rfl | rfl) <;> simp [S, g', t', ε']
      · intro h
        simp only [Set.mem_preimage, S, Set.mem_insert_iff, Set.mem_singleton_iff] at h
        rcases h with h | h | h
        · left; exact Subtype.ext h
        · right; left; exact Subtype.ext h
        · right; right; exact Subtype.ext h
    rw [e]; exact adjoin_preimage_eq_top S
  let D₀ : Derivation k K E :=
    ((LinearMap.mulLeft K (g'⁻¹ * algebraMap K E l)).comp (Algebra.linearMap K E)).compDer D
  obtain ⟨δ, hδ⟩ := Algebra.exists_derivation_extend_algebraic (R := k) (F := K) (F' := E) (M := E) D₀
  have hδeq : ∀ a : K, δ (algebraMap K E a) = g'⁻¹ * algebraMap K E (l * D a) := by
    intro a
    have := congrArg (fun d : Derivation k K E => d a) hδ
    simp only [Derivation.compAlgebraMap_apply] at this
    rw [this, map_mul, ← mul_assoc]
    rfl
  exact ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, g', t', ε', δ, hg', ht', hε', hgen, hδeq⟩

end field

end Foliation.Curves.GlobalStep
