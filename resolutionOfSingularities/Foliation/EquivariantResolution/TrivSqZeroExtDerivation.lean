import Mathlib

universe u

namespace Foliation.EquivariantResolution

open TrivSqZeroExt

variable {R B : Type u} [CommRing R] [CommRing B]

def toTrivSqZeroExtOfDer (ψ : R →+* B) (δ : R → B) (hadd : ∀ a b, δ (a + b) = δ a + δ b)
    (hmul : ∀ a b, δ (a * b) = ψ a * δ b + ψ b * δ a) : R →+* TrivSqZeroExt B B where
  toFun a := inl (ψ a) + inr (δ a)
  map_one' := by
    have h := hmul 1 1
    simp only [map_one, one_mul] at h
    have h0 : δ 1 = 0 := by linear_combination -h
    ext <;> simp [h0]
  map_mul' a b := by
    ext
    · simp
    · simp [hmul a b]; ring
  map_zero' := by
    have h := hadd 0 0
    simp only [add_zero] at h
    have h0 : δ 0 = 0 := by linear_combination -h
    ext <;> simp [h0]
  map_add' a b := by
    ext <;> simp [hadd a b]

@[simp] theorem toTrivSqZeroExtOfDer_fst (ψ : R →+* B) (δ : R → B) (hadd) (hmul) (a : R) :
    (toTrivSqZeroExtOfDer ψ δ hadd hmul a).fst = ψ a := by simp [toTrivSqZeroExtOfDer]

@[simp] theorem toTrivSqZeroExtOfDer_snd (ψ : R →+* B) (δ : R → B) (hadd) (hmul) (a : R) :
    (toTrivSqZeroExtOfDer ψ δ hadd hmul a).snd = δ a := by simp [toTrivSqZeroExtOfDer]

theorem trivSqZeroExt_inl_mem_nonZeroDivisors {e : B} (he : e ∈ nonZeroDivisors B) :
    (inl e : TrivSqZeroExt B B) ∈ nonZeroDivisors (TrivSqZeroExt B B) := by
  have key : ∀ x : TrivSqZeroExt B B, x * inl e = 0 → x = 0 := by
    intro x hx
    have h1 : x.fst * e = 0 := by simpa using congrArg TrivSqZeroExt.fst hx
    have h2 : x.snd * e = 0 := by simpa [mul_comm] using congrArg TrivSqZeroExt.snd hx
    have h1' := (mem_nonZeroDivisors_iff.mp he).2 _ h1
    have h2' := (mem_nonZeroDivisors_iff.mp he).2 _ h2
    ext <;> simp [h1', h2']
  exact mem_nonZeroDivisors_iff.mpr ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩

theorem map_toTrivSqZeroExtOfDer_eq_span_inl (ψ : R →+* B) (δ : R → B) (hadd) (hmul) (J : Ideal R) (e : B)
    (hJ : J.map ψ = Ideal.span {e}) (hδ : ∀ a ∈ J, δ a ∈ Ideal.span {e}) :
    J.map (toTrivSqZeroExtOfDer ψ δ hadd hmul) = Ideal.span {(inl e : TrivSqZeroExt B B)} := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap]
    have h1 : ψ a ∈ Ideal.span {e} := hJ ▸ Ideal.mem_map_of_mem ψ ha
    obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp h1
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp (hδ a ha)
    refine Ideal.mem_span_singleton'.mpr ⟨inl u + inr v, ?_⟩
    ext
    · simp [hu]
    · simp only [snd_mul, fst_inl, snd_inl, snd_add, snd_inr, fst_add, fst_inr, smul_eq_mul,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_zero, add_zero, toTrivSqZeroExtOfDer_snd]
      rw [← hv]; ring
  · rw [Ideal.span_le, Set.singleton_subset_iff]

    have P : ∀ x ∈ J.map ψ, ∃ w ∈ Ideal.span {e},
        (inl x + inr w : TrivSqZeroExt B B) ∈ J.map (toTrivSqZeroExtOfDer ψ δ hadd hmul) := by
      intro x hx
      rw [Ideal.map] at hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨a, ha, rfl⟩ := hy
        exact ⟨δ a, hδ a ha, Ideal.mem_map_of_mem (toTrivSqZeroExtOfDer ψ δ hadd hmul) ha⟩
      | zero => exact ⟨0, Ideal.zero_mem _, by simpa using (J.map (toTrivSqZeroExtOfDer ψ δ hadd hmul)).zero_mem⟩
      | add y z _ _ hy hz =>
        obtain ⟨w1, hw1, h1⟩ := hy
        obtain ⟨w2, hw2, h2⟩ := hz
        refine ⟨w1 + w2, Ideal.add_mem _ hw1 hw2, ?_⟩
        have := Ideal.add_mem _ h1 h2
        convert this using 1
        ext <;> simp <;> ring
      | smul c y _ hy =>
        obtain ⟨w, hw, h⟩ := hy
        refine ⟨c * w, Ideal.mul_mem_left _ c hw, ?_⟩
        have := Ideal.mul_mem_left _ (inl c : TrivSqZeroExt B B) h
        convert this using 1
        ext <;> simp
    obtain ⟨w, hw, hmem⟩ := P e (hJ ▸ Ideal.mem_span_singleton_self e)
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.mp hw
    have : (inl e : TrivSqZeroExt B B) = (inl e + inr w : TrivSqZeroExt B B) * (inl 1 + inr (-v)) := by
      ext
      · simp
      · simp [← hv]; ring
    rw [SetLike.mem_coe, this]
    exact Ideal.mul_mem_right _ _ hmem

def trivSqZeroExtMap {A : Type u} [CommRing A] (ρ : A →+* B) : TrivSqZeroExt A A →+* TrivSqZeroExt B B where
  toFun x := inl (ρ x.fst) + inr (ρ x.snd)
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp <;> ring
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp <;> ring

@[simp] theorem trivSqZeroExtMap_fst {A : Type u} [CommRing A] (ρ : A →+* B) (x : TrivSqZeroExt A A) :
    (trivSqZeroExtMap ρ x).fst = ρ x.fst := by simp [trivSqZeroExtMap]

@[simp] theorem trivSqZeroExtMap_snd {A : Type u} [CommRing A] (ρ : A →+* B) (x : TrivSqZeroExt A A) :
    (trivSqZeroExtMap ρ x).snd = ρ x.snd := by simp [trivSqZeroExtMap]

theorem trivSqZeroExtMap_comp_toTrivSqZeroExtOfDer {A : Type u} [CommRing A] (ψ : R →+* A) (δ : R → A) (hadd) (hmul)
    (ρ : A →+* B) :
    (trivSqZeroExtMap ρ).comp (toTrivSqZeroExtOfDer ψ δ hadd hmul) =
      toTrivSqZeroExtOfDer (ρ.comp ψ) (fun a => ρ (δ a)) (fun a b => by simp [hadd a b])
        (fun a b => by simp [hmul a b]) := by
  ext a <;> simp

theorem isLocalization_trivSqZeroExtMap {A : Type u} [CommRing A] (s : A) [Algebra A B]
    [IsLocalization.Away s B] :
    letI := (trivSqZeroExtMap (algebraMap A B)).toAlgebra
    IsLocalization.Away (inl s : TrivSqZeroExt A A) (TrivSqZeroExt B B) := by
  letI := (trivSqZeroExtMap (algebraMap A B)).toAlgebra
  have hpow : ∀ n : ℕ, (inl (s ^ n) : TrivSqZeroExt A A) ∈ Submonoid.powers (inl s) := by
    intro n; exact ⟨n, by simp [inl_pow]⟩
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨y, n, rfl⟩
    rw [RingHom.algebraMap_toAlgebra]
    have hu : IsUnit (algebraMap A B (s ^ n)) :=
      IsLocalization.map_units B (⟨s ^ n, n, rfl⟩ : Submonoid.powers s)
    have : trivSqZeroExtMap (algebraMap A B) ((inl s) ^ n) = inl (algebraMap A B (s ^ n)) := by
      ext <;> simp [inl_pow]
    simp only
    rw [this]
    exact hu.map (inlHom B B)
  · intro z
    obtain ⟨⟨a1, t1⟩, h1⟩ := IsLocalization.surj (Submonoid.powers s) z.fst
    obtain ⟨⟨a2, t2⟩, h2⟩ := IsLocalization.surj (Submonoid.powers s) z.snd
    obtain ⟨n1, hn1⟩ := t1.2
    obtain ⟨n2, hn2⟩ := t2.2
    refine ⟨⟨(inl (a1 * t2) + inr (a2 * t1) : TrivSqZeroExt A A), ⟨inl (s ^ (n1 + n2)), hpow _⟩⟩, ?_⟩
    simp only [RingHom.algebraMap_toAlgebra]
    simp only at h1 h2
    ext
    · simp [pow_add, ← hn1, ← hn2, ← h1]; ring
    · simp [pow_add, ← hn1, ← hn2, ← h2]; ring
  · intro x y hxy
    rw [RingHom.algebraMap_toAlgebra] at hxy
    have h1 : algebraMap A B x.fst = algebraMap A B y.fst := by
      simpa using congrArg TrivSqZeroExt.fst hxy
    have h2 : algebraMap A B x.snd = algebraMap A B y.snd := by
      simpa using congrArg TrivSqZeroExt.snd hxy
    obtain ⟨⟨c1, n1, hn1⟩, hc1⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers s) h1
    obtain ⟨⟨c2, n2, hn2⟩, hc2⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers s) h2
    refine ⟨⟨inl (s ^ (n1 + n2)), hpow _⟩, ?_⟩
    simp only at hc1 hc2 ⊢
    subst hn1 hn2
    ext
    · simp only [fst_mul, fst_inl, pow_add]
      linear_combination (s ^ n2) * hc1
    · simp only [snd_mul, fst_inl, snd_inl, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, mul_zero, add_zero, pow_add]
      linear_combination (s ^ n1) * hc2

theorem algebraMap_mem_nonZeroDivisors_of_isLocalization {A : Type u} [CommRing A] (M : Submonoid A)
    [Algebra A B] [IsLocalization M B] {e : A} (he : e ∈ nonZeroDivisors A) :
    algebraMap A B e ∈ nonZeroDivisors B := by
  have key : ∀ x : B, x * algebraMap A B e = 0 → x = 0 := by
    intro x hx
    obtain ⟨⟨a, t⟩, rfl⟩ := IsLocalization.mk'_surjective M x
    rw [← IsLocalization.mk'_one (M := M) B e, ← IsLocalization.mk'_mul, mul_one,
      IsLocalization.mk'_eq_zero_iff] at hx
    obtain ⟨c, hc⟩ := hx
    have : (c : A) * a = 0 := (mem_nonZeroDivisors_iff.mp he).2 _ (by rw [← hc]; ring)
    rw [IsLocalization.mk'_eq_zero_iff]
    exact ⟨c, this⟩
  exact mem_nonZeroDivisors_iff.mpr ⟨fun x hx => key x (by rw [mul_comm]; exact hx), key⟩

end Foliation.EquivariantResolution
