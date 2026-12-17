import Mathlib
import Desingularization.FunctorialResolution.ClosedSubsetDescent.DescentOfIdeals
open TensorProduct

universe u

namespace Desingularization.FunctorialResolution.JetTubes.SaturatedDescent

section

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] [Module.Flat A B]

theorem map_comap_eq_of_tensor_eq (b : Ideal B)
    (h : b.map (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B) =
      b.map (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B)) :
    (b.comap (algebraMap A B)).map (algebraMap A B) = b := by
  refine le_antisymm Ideal.map_comap_le fun x hx => ?_
  let π : B ⊗[A] B →ₐ[A] B ⊗[A] (B ⧸ b) :=
    Algebra.TensorProduct.map (AlgHom.id A B) (Ideal.Quotient.mkₐ A b)
  have hker : b.map (Algebra.TensorProduct.includeRight : B →ₐ[A] B ⊗[A] B) ≤ RingHom.ker π := by
    rw [Ideal.map_le_iff_le_comap]
    intro y hy
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change (1 : B) ⊗ₜ[A] (Ideal.Quotient.mkₐ A b y) = 0
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem.mpr hy, TensorProduct.tmul_zero]
  have h1 : π (x ⊗ₜ[A] (1 : B)) = 0 := by
    have hx' : x ⊗ₜ[A] (1 : B) ∈ b.map (Algebra.TensorProduct.includeLeft : B →ₐ[A] B ⊗[A] B) :=
      Ideal.mem_map_of_mem _ hx
    rw [h] at hx'
    exact hker hx'
  let f : (A ⧸ b.comap (algebraMap A B)) →ₗ[A] (B ⧸ b) :=
    (Ideal.quotientMapₐ b (Algebra.ofId A B) (fun _ hr => hr)).toLinearMap
  have hf : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective u
    have hu' : Ideal.Quotient.mk b (algebraMap A B r) = 0 := hu
    rw [Ideal.Quotient.eq_zero_iff_mem] at hu' ⊢
    exact hu'
  have h2 : LinearMap.lTensor B f (x ⊗ₜ[A] (1 : A ⧸ b.comap (algebraMap A B))) = 0 := by
    rw [LinearMap.lTensor_tmul]
    have hf1 : f 1 = 1 := map_one (Ideal.quotientMapₐ b (Algebra.ofId A B) (fun _ hr => hr))
    rw [hf1]
    have hπ : π (x ⊗ₜ[A] (1 : B)) = x ⊗ₜ[A] (1 : B ⧸ b) := by
      change x ⊗ₜ[A] (Ideal.Quotient.mkₐ A b 1) = _
      rw [map_one]
    rw [← hπ, h1]
  have h3 : x ⊗ₜ[A] (1 : A ⧸ b.comap (algebraMap A B)) = 0 :=
    Module.Flat.lTensor_preserves_injective_linearMap f hf (by rw [h2, map_zero])
  have h4 := congrArg (tensorQuotEquivQuotSMul B (b.comap (algebraMap A B))) h3
  rw [← map_one (Ideal.Quotient.mk (b.comap (algebraMap A B))), tensorQuotEquivQuotSMul_tmul_mk,
    one_smul, map_zero, Submodule.Quotient.mk_eq_zero, Ideal.smul_top_eq_map] at h4
  exact h4

end

section

variable {C B : Type u} [CommRing C] [CommRing B] [Algebra C B] {ι : Type*} [Fintype ι]

def saturation (c₁ : Ideal B) (d : ι → B) : Ideal B where
  carrier := {b | ∃ N : ℕ, ∀ i, d i ^ N * b ∈ c₁}
  add_mem' := by
    rintro a b ⟨N, hN⟩ ⟨N', hN'⟩
    refine ⟨N + N', fun i => ?_⟩
    rw [mul_add, pow_add]
    refine add_mem ?_ ?_
    · rw [mul_comm (d i ^ N), mul_assoc]; exact c₁.mul_mem_left _ (hN i)
    · rw [mul_assoc]; exact c₁.mul_mem_left _ (hN' i)
  zero_mem' := ⟨0, fun i => by simp⟩
  smul_mem' := by
    rintro c b ⟨N, hN⟩
    exact ⟨N, fun i => by rw [smul_eq_mul, mul_left_comm]; exact c₁.mul_mem_left _ (hN i)⟩

def KillsAndInverts (c₁ : Ideal B) (d : ι → B) {D : Type*} [CommRing D] (η : B →+* D) : Prop :=
  c₁ ≤ RingHom.ker η ∧ ∃ i, IsUnit (η (d i))

def BaseInvariant (C : Type u) {B : Type u} [CommRing C] [CommRing B] [Algebra C B] (c₁ : Ideal B) {ι : Type*}
    (d : ι → B) : Prop :=
  ∀ (D : Type u) [CommRing D] [IsLocalRing D] (η₁ η₂ : B →+* D),
    η₁.comp (algebraMap C B) = η₂.comp (algebraMap C B) → KillsAndInverts c₁ d η₁ → KillsAndInverts c₁ d η₂

lemma le_saturation (c₁ : Ideal B) (d : ι → B) : c₁ ≤ saturation c₁ d := by
  intro x hx
  exact ⟨0, fun i => by simpa using hx⟩

lemma saturation_le_ker {c₁ : Ideal B} {d : ι → B} {D : Type*} [CommRing D] {η : B →+* D} (h : KillsAndInverts c₁ d η) :
    saturation c₁ d ≤ RingHom.ker η := by
  obtain ⟨hc, i, hi⟩ := h
  rintro x ⟨N, hN⟩
  have h0 : η (d i ^ N * x) = 0 := hc (hN i)
  rw [map_mul, map_pow] at h0
  exact (hi.pow N).mul_right_eq_zero.mp h0

lemma saturation_le_of_prime {c₁ : Ideal B} {d : ι → B} {q : Ideal B} [hq : q.IsPrime] (hc : c₁ ≤ q) {i : ι}
    (hi : d i ∉ q) : saturation c₁ d ≤ q := by
  rintro x ⟨N, hN⟩
  rcases hq.mem_or_mem (hc (hN i)) with h | h
  · exact absurd (hq.mem_of_pow_mem N h) hi
  · exact h

lemma le_and_exists_of_comap_eq {c₁ : Ideal B} {d : ι → B} (hI : BaseInvariant C c₁ d) (q q' : Ideal B) [q.IsPrime] [q'.IsPrime]
    (h : q.comap (algebraMap C B) = q'.comap (algebraMap C B)) (hq : c₁ ≤ q) {i : ι} (hi : d i ∉ q) :
    c₁ ≤ q' ∧ ∃ j, d j ∉ q' := by
  have hz : ∀ (P : Ideal B) [P.IsPrime] (x : B), x ∈ P → algebraMap B P.ResidueField x = 0 := by
    intro P _ x hx
    rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField]
    exact hx
  have hu : ∀ (P : Ideal B) [P.IsPrime] (x : B), x ∉ P → IsUnit (algebraMap B P.ResidueField x) := by
    intro P _ x hx
    rw [isUnit_iff_ne_zero]
    intro h0
    rw [← RingHom.mem_ker, Ideal.ker_algebraMap_residueField] at h0
    exact hx h0
  let φ := Ideal.ResidueField.map (q.comap (algebraMap C B)) q (algebraMap C B) rfl
  let φ' := Ideal.ResidueField.map (q.comap (algebraMap C B)) q' (algebraMap C B) h
  let _ : Algebra (q.comap (algebraMap C B)).ResidueField q.ResidueField := φ.toAlgebra
  let _ : Algebra (q.comap (algebraMap C B)).ResidueField q'.ResidueField := φ'.toAlgebra
  obtain ⟨M, hM⟩ := Ideal.exists_maximal
    (q.ResidueField ⊗[(q.comap (algebraMap C B)).ResidueField] q'.ResidueField)
  have := hM.isPrime
  let ι₁ : q.ResidueField →+* Localization.AtPrime M :=
    (algebraMap _ (Localization.AtPrime M)).comp
      (Algebra.TensorProduct.includeLeft (S := (q.comap (algebraMap C B)).ResidueField) :
        q.ResidueField →ₐ[(q.comap (algebraMap C B)).ResidueField]
          q.ResidueField ⊗[(q.comap (algebraMap C B)).ResidueField] q'.ResidueField).toRingHom
  let ι₂ : q'.ResidueField →+* Localization.AtPrime M :=
    (algebraMap _ (Localization.AtPrime M)).comp
      (Algebra.TensorProduct.includeRight :
        q'.ResidueField →ₐ[(q.comap (algebraMap C B)).ResidueField]
          q.ResidueField ⊗[(q.comap (algebraMap C B)).ResidueField] q'.ResidueField).toRingHom
  let η₁ : B →+* Localization.AtPrime M := ι₁.comp (algebraMap B q.ResidueField)
  let η₂ : B →+* Localization.AtPrime M := ι₂.comp (algebraMap B q'.ResidueField)
  have hcomm : η₁.comp (algebraMap C B) = η₂.comp (algebraMap C B) := by
    ext c
    have e1 := Ideal.ResidueField.map_algebraMap (q.comap (algebraMap C B)) q (algebraMap C B) rfl c
    have e2 := Ideal.ResidueField.map_algebraMap (q.comap (algebraMap C B)) q' (algebraMap C B) h c
    change ι₁ (algebraMap B q.ResidueField (algebraMap C B c)) =
      ι₂ (algebraMap B q'.ResidueField (algebraMap C B c))
    rw [← e1, ← e2]
    simp only [ι₁, ι₂, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
    congr 1
    exact (AlgHom.commutes _ _).trans (AlgHom.commutes _ _).symm
  have hk1 : KillsAndInverts c₁ d η₁ := by
    refine ⟨fun x hx => ?_, i, ?_⟩
    · rw [RingHom.mem_ker]
      change ι₁ (algebraMap B q.ResidueField x) = 0
      rw [hz q x (hq hx), map_zero]
    · exact (hu q (d i) hi).map ι₁
  obtain ⟨hk2, j, hj⟩ := hI (Localization.AtPrime M) η₁ η₂ hcomm hk1
  refine ⟨fun x hx => ?_, j, fun hjq => ?_⟩
  · by_contra hxq
    have hunit : IsUnit (η₂ x) := (hu q' x hxq).map ι₂
    rw [show η₂ x = 0 from hk2 hx] at hunit
    exact not_isUnit_zero hunit
  · have h0 : η₂ (d j) = 0 := by
      change ι₂ (algebraMap B q'.ResidueField (d j)) = 0
      rw [hz q' (d j) hjq, map_zero]
    rw [h0] at hj
    exact not_isUnit_zero hj

lemma exists_prime_between {c₁ : Ideal B} {d : ι → B} (q : Ideal B) [hqp : q.IsPrime] (hq : saturation c₁ d ≤ q) (g : B)
    (hg : g ∉ q) : ∃ z : Ideal B, z.IsPrime ∧ c₁ ≤ z ∧ (∃ i, d i ∉ z) ∧ g ∉ z := by
  by_contra H
  have hne : ∀ z : Ideal B, z.IsPrime → c₁ ≤ z → (∃ i, d i ∉ z) → g ∈ z := by
    intro z hz hcz hd
    by_contra hgz
    exact H ⟨z, hz, hcz, hd, hgz⟩
  have hrad : ∀ i, g * d i ∈ c₁.radical := by
    intro i
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    rintro z ⟨hcz, hz⟩
    by_cases hdz : d i ∈ z
    · exact Ideal.mul_mem_left z _ hdz
    · exact Ideal.mul_mem_right _ z (hne z hz hcz ⟨i, hdz⟩)
  choose n hn using hrad
  have hgs : g ^ (Finset.univ.sup n) ∈ saturation c₁ d := by
    refine ⟨Finset.univ.sup n, fun i => ?_⟩
    have hle : n i ≤ Finset.univ.sup n := Finset.le_sup (Finset.mem_univ i)
    have hmem : (g * d i) ^ (Finset.univ.sup n) ∈ c₁ := by
      rw [← Nat.add_sub_cancel' hle, pow_add]
      exact c₁.mul_mem_right _ (hn i)
    rwa [mul_pow, mul_comm] at hmem
  exact hg (hqp.mem_of_pow_mem _ (hq hgs))

variable [Module.Flat C B] [Algebra.FinitePresentation C B]

lemma saturation_le_of_comap_eq {c₁ : Ideal B} {d : ι → B} (hI : BaseInvariant C c₁ d) (q q' : Ideal B) [q.IsPrime] [q'.IsPrime]
    (h : q.comap (algebraMap C B) = q'.comap (algebraMap C B)) (hq : saturation c₁ d ≤ q) : saturation c₁ d ≤ q' := by
  intro x hx
  by_contra hxq'
  have : Algebra.HasGoingDown C B := Algebra.HasGoingDown.of_flat
  have hopen := PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation (R := C) (S := B)
  let O : Set (PrimeSpectrum B) := PrimeSpectrum.comap (algebraMap C B) ⁻¹'
    (PrimeSpectrum.comap (algebraMap C B) '' (PrimeSpectrum.basicOpen x : Set (PrimeSpectrum B)))
  have hO : IsOpen O :=
    (hopen _ (PrimeSpectrum.basicOpen x).isOpen).preimage (PrimeSpectrum.continuous_comap _)
  have hqO : (⟨q, inferInstance⟩ : PrimeSpectrum B) ∈ O := by
    refine ⟨⟨q', inferInstance⟩, hxq', ?_⟩
    ext1
    rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal]
    exact h.symm
  obtain ⟨_, ⟨g, rfl⟩, hqg, hgO⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hqO hO
  obtain ⟨z, hz, hcz, ⟨i, hi⟩, hgz⟩ := exists_prime_between q hq g hqg
  obtain ⟨w, hwx, hwz⟩ := hgO (show (⟨z, hz⟩ : PrimeSpectrum B) ∈ PrimeSpectrum.basicOpen g from hgz)
  have hcomp : z.comap (algebraMap C B) = w.asIdeal.comap (algebraMap C B) := by
    have := congrArg PrimeSpectrum.asIdeal hwz
    rw [PrimeSpectrum.comap_asIdeal, PrimeSpectrum.comap_asIdeal] at this
    exact this.symm
  obtain ⟨hcw, j, hj⟩ := le_and_exists_of_comap_eq hI z w.asIdeal hcomp hcz hi
  exact hwx (saturation_le_of_prime hcw hj hx)

lemma saturation_sup_le_of_comap_eq {c₁ : Ideal B} {d : ι → B} (hI : BaseInvariant C c₁ d) (q q' : Ideal B) [q.IsPrime] [q'.IsPrime]
    (h : q.comap (algebraMap C B) = q'.comap (algebraMap C B))
    (hq : saturation c₁ d ⊔ Ideal.span (Set.range d) ≤ q) : saturation c₁ d ⊔ Ideal.span (Set.range d) ≤ q' := by
  have hsat := saturation_le_of_comap_eq hI q q' h (le_sup_left.trans hq)
  refine sup_le hsat ?_
  rw [Ideal.span_le]
  rintro _ ⟨j, rfl⟩
  by_contra hj
  obtain ⟨_, k, hk⟩ := le_and_exists_of_comap_eq hI q' q h.symm ((le_saturation c₁ d).trans hsat) hj
  exact hk (hq (Ideal.mem_sup_right (Ideal.subset_span ⟨k, rfl⟩)))

lemma radical_map_tensor_eq {c₁ : Ideal B} {d : ι → B} (hI : BaseInvariant C c₁ d) :
    ((saturation c₁ d ⊔ Ideal.span (Set.range d)).map
      (Algebra.TensorProduct.includeLeft : B →ₐ[C] B ⊗[C] B)).radical =
    ((saturation c₁ d ⊔ Ideal.span (Set.range d)).map
      (Algebra.TensorProduct.includeRight : B →ₐ[C] B ⊗[C] B)).radical := by
  have hC : ∀ P : Ideal (B ⊗[C] B),
      (P.comap (Algebra.TensorProduct.includeLeft : B →ₐ[C] B ⊗[C] B)).comap (algebraMap C B) =
        (P.comap (Algebra.TensorProduct.includeRight : B →ₐ[C] B ⊗[C] B)).comap (algebraMap C B) := by
    intro P
    ext c
    simp only [Ideal.mem_comap, AlgHom.commutes]
  have key : ∀ (f g : B →ₐ[C] B ⊗[C] B),
      (∀ P : Ideal (B ⊗[C] B), P.IsPrime →
        saturation c₁ d ⊔ Ideal.span (Set.range d) ≤ P.comap f →
        saturation c₁ d ⊔ Ideal.span (Set.range d) ≤ P.comap g) →
      ((saturation c₁ d ⊔ Ideal.span (Set.range d)).map g).radical ≤
        ((saturation c₁ d ⊔ Ideal.span (Set.range d)).map f).radical := by
    intro f g hfg
    rw [Ideal.radical_le_radical_iff, Ideal.radical_eq_sInf]
    refine le_sInf ?_
    rintro P ⟨hP, hPp⟩
    rw [Ideal.map_le_iff_le_comap] at hP ⊢
    exact hfg P hPp hP
  refine le_antisymm (key _ _ fun P hP hle => ?_) (key _ _ fun P hP hle => ?_)
  · exact saturation_sup_le_of_comap_eq hI _ _ (hC P).symm hle
  · exact saturation_sup_le_of_comap_eq hI _ _ (hC P) hle

end

end Desingularization.FunctorialResolution.JetTubes.SaturatedDescent
