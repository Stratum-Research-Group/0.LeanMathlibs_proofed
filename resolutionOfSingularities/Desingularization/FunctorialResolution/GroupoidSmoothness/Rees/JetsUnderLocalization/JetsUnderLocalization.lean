import Desingularization.FunctorialResolution.ProofSteps.JetNeighborhoodsAndCharts
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.SmoothBaseChange
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusPowerLifts
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HomogeneousGenerators
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetValues
import Desingularization.StatementDefinitionsSupplement
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

section

lemma isLocalizationAway_of_surjective_up_to_powers {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (x : R) (hu : IsUnit (φ x))
    (hs : ∀ z : S, ∃ (y : R) (n : ℕ), z * φ x ^ n = φ y) (hi : Function.Injective φ) :
    @IsLocalization.Away R _ x S _ φ.toAlgebra := by
  letI := φ.toAlgebra
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, n, rfl⟩
    simpa [RingHom.algebraMap_toAlgebra] using hu.pow n
  · intro z
    obtain ⟨y, n, h⟩ := hs z
    exact ⟨(y, ⟨x ^ n, n, rfl⟩), by simpa [RingHom.algebraMap_toAlgebra] using h⟩
  · intro a b h
    exact ⟨1, by rw [hi h]⟩

lemma etale_of_away_criterion {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (x : R) (hu : IsUnit (φ x))
    (hs : ∀ z : S, ∃ (y : R) (n : ℕ), z * φ x ^ n = φ y) (hi : Function.Injective φ) : φ.Etale := by
  letI := φ.toAlgebra
  haveI := isLocalizationAway_of_surjective_up_to_powers φ x hu hs hi
  exact Algebra.Etale.of_isLocalizationAway x

lemma powerSubring_algHom_ext {k : Type u} [Field k] {A : Type u} [CommRing A] [Algebra k A] {I : Ideal A} {q : ℕ}
    {R : Type u} [CommRing R] [Algebra k R] (φ ψ : powerSubalgebra k I q →ₐ[k] R)
    (h : ∀ x : A, φ ⟨_, pow_mem_frobeniusPowerSubalgebra k I q x⟩ = ψ ⟨_, pow_mem_frobeniusPowerSubalgebra k I q x⟩) : φ = ψ := by
  have key : ∀ (z : A ⧸ I) (hz : z ∈ Algebra.adjoin k (Set.range fun y : A ⧸ I => y ^ q)),
      φ ⟨z, hz⟩ = ψ ⟨z, hz⟩ := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective w
      exact h x
    | algebraMap r => exact (φ.commutes r).trans (ψ.commutes r).symm
    | add a b ha hb iha ihb =>
      change φ (⟨a, ha⟩ + ⟨b, hb⟩) = ψ (⟨a, ha⟩ + ⟨b, hb⟩)
      rw [map_add, map_add, iha, ihb]
    | mul a b ha hb iha ihb =>
      change φ (⟨a, ha⟩ * ⟨b, hb⟩) = ψ (⟨a, ha⟩ * ⟨b, hb⟩)
      rw [map_mul, map_mul, iha, ihb]
  ext ⟨z, hz⟩
  exact key z hz

end

section

variable {k : Type u} [Field k] {B B' : Type u} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
  [Algebra B B'] [IsScalarTower k B B'] (s : B) [IsLocalization.Away s B'] (I : Ideal B) (I' : Ideal B')
  (hI' : I' = I.map (algebraMap B B'))

def quotientMap : B ⧸ I →ₐ[k] B' ⧸ I' :=
  Ideal.quotientMapₐ I' (IsScalarTower.toAlgHom k B B') (by rw [hI']; exact Ideal.le_comap_map)

lemma quotientMap_mk (x : B) : quotientMap (k := k) I I' hI' (Ideal.Quotient.mk I x) = Ideal.Quotient.mk I' (algebraMap B B' x) :=
  rfl

include hI' in
lemma quotientMap_injective [hP : I.IsPrime] (hs : s ∉ I) : Function.Injective (quotientMap (k := k) I I' hI') := by
  intro a b hab
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [quotientMap_mk, quotientMap_mk, Ideal.Quotient.eq, ← map_sub] at hab
  rw [Ideal.Quotient.eq]
  have hdisj : Disjoint (Submonoid.powers s : Set B) I := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨n, rfl⟩ hn
    exact hs (hP.mem_of_pow_mem n hn)
  have hc := IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers s) B' hP hdisj
  subst hI'
  rw [← hc]
  exact hab

lemma quotientMap_surjective_up_to_powers : ∀ z : B' ⧸ I', ∃ (y : B ⧸ I) (n : ℕ),
    z * quotientMap (k := k) I I' hI' (Ideal.Quotient.mk I s) ^ n = quotientMap (k := k) I I' hI' y := by
  intro z
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers s) b
  refine ⟨Ideal.Quotient.mk I a, n, ?_⟩
  simp only at h
  rw [quotientMap_mk, quotientMap_mk, ← map_pow, ← map_mul, ← map_pow, h]

lemma isUnit_quotientMap : IsUnit (quotientMap (k := k) I I' hI' (Ideal.Quotient.mk I s)) := by
  rw [quotientMap_mk]
  exact (IsLocalization.Away.algebraMap_isUnit s).map _

include hI' in
lemma quotientMap_etale [I.IsPrime] (hs : s ∉ I) : (quotientMap (k := k) I I' hI').toRingHom.Etale := by
  exact etale_of_away_criterion (quotientMap (k := k) I I' hI').toRingHom (Ideal.Quotient.mk I s)
    (isUnit_quotientMap (k := k) s I I' hI') (quotientMap_surjective_up_to_powers (k := k) s I I' hI')
    (quotientMap_injective (k := k) s I I' hI' hs)

variable (q : ℕ)

lemma powerSubring_map_mem (c : powerSubalgebra k I q) : quotientMap (k := k) I I' hI' c.1 ∈ powerSubalgebra k I' q := by
  have hle : Subalgebra.map (quotientMap (k := k) I I' hI') (powerSubalgebra k I q) ≤ powerSubalgebra k I' q := by
    unfold powerSubalgebra
    rw [AlgHom.map_adjoin]
    apply Algebra.adjoin_mono
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    exact ⟨quotientMap (k := k) I I' hI' x, (map_pow _ _ _).symm⟩
  exact hle ⟨c.1, c.2, rfl⟩

def powerSubringMap : powerSubalgebra k I q →ₐ[k] powerSubalgebra k I' q :=
  ((quotientMap (k := k) I I' hI').comp (powerSubalgebra k I q).val).codRestrict _ (fun c => powerSubring_map_mem I I' hI' q c)

lemma coe_powerSubringMap (c : powerSubalgebra k I q) : (powerSubringMap I I' hI' q c : B' ⧸ I') = quotientMap (k := k) I I' hI' (c : B ⧸ I) := rfl

variable (f : powerSubalgebra k I q) (hf : (f : B ⧸ I) = Ideal.Quotient.mk I s)

include hI' in
lemma powerSubringMap_injective [I.IsPrime] (hs : s ∉ I) : Function.Injective (powerSubringMap (k := k) I I' hI' q) := by
  intro a b hab
  apply Subtype.ext
  apply quotientMap_injective (k := k) s I I' hI' hs
  have h := congrArg Subtype.val hab
  simpa only [coe_powerSubringMap] using h

include hf in
lemma isUnit_powerSubringMap (hq : 1 ≤ q) : IsUnit (powerSubringMap (k := k) I I' hI' q f) := by
  have ht : ((powerSubringMap (k := k) I I' hI' q f : powerSubalgebra k I' q) : B' ⧸ I') =
      Ideal.Quotient.mk I' (algebraMap B B' s) := by
    rw [coe_powerSubringMap, hf, quotientMap_mk]
  refine IsUnit.of_mul_eq_one
    (⟨_, pow_mem_frobeniusPowerSubalgebra k I' q (IsLocalization.Away.invSelf s)⟩ *
      powerSubringMap (k := k) I I' hI' q f ^ (q - 1)) ?_
  apply Subtype.ext
  simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_one, ht]
  rw [mul_left_comm, ← pow_succ', Nat.sub_add_cancel hq, ← mul_pow, ← map_mul, mul_comm,
    IsLocalization.Away.mul_invSelf, map_one, one_pow]

include hf in
lemma powerSubringMap_surjective_up_to_powers : ∀ c' : powerSubalgebra k I' q, ∃ (d : powerSubalgebra k I q) (n : ℕ),
    c' * powerSubringMap (k := k) I I' hI' q f ^ n = powerSubringMap (k := k) I I' hI' q d := by
  have key : ∀ (z : B' ⧸ I') (hz : z ∈ Algebra.adjoin k (Set.range fun y : B' ⧸ I' => y ^ q)),
      ∃ (d : powerSubalgebra k I q) (n : ℕ),
        (⟨z, hz⟩ : powerSubalgebra k I' q) * powerSubringMap (k := k) I I' hI' q f ^ n =
          powerSubringMap (k := k) I I' hI' q d := by
    intro z hz
    induction hz using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
      obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, h⟩ := IsLocalization.surj (Submonoid.powers s) b
      simp only at h
      refine ⟨⟨_, pow_mem_frobeniusPowerSubalgebra k I q a⟩, n * q, ?_⟩
      apply Subtype.ext
      simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, coe_powerSubringMap, hf, map_pow, quotientMap_mk]
      rw [pow_mul, ← mul_pow, ← map_pow (Ideal.Quotient.mk I') (algebraMap B B' s) n, ← map_mul,
        ← map_pow (algebraMap B B') s n, h]
    | algebraMap r =>
      exact ⟨algebraMap k _ r, 0, by rw [pow_zero, mul_one, AlgHom.commutes]; rfl⟩
    | add a b ha hb iha ihb =>
      obtain ⟨d₁, n₁, h₁⟩ := iha
      obtain ⟨d₂, n₂, h₂⟩ := ihb
      refine ⟨d₁ * f ^ n₂ + d₂ * f ^ n₁, n₁ + n₂, ?_⟩
      change (⟨a, ha⟩ + ⟨b, hb⟩ : powerSubalgebra k I' q) * _ = _
      rw [map_add, map_mul, map_mul, map_pow, map_pow, ← h₁, ← h₂]
      ring
    | mul a b ha hb iha ihb =>
      obtain ⟨d₁, n₁, h₁⟩ := iha
      obtain ⟨d₂, n₂, h₂⟩ := ihb
      refine ⟨d₁ * d₂, n₁ + n₂, ?_⟩
      change (⟨a, ha⟩ * ⟨b, hb⟩ : powerSubalgebra k I' q) * _ = _
      rw [map_mul, ← h₁, ← h₂]
      ring
  intro c'
  obtain ⟨z, hz⟩ := c'
  exact key z hz

include hf in
lemma powerSubringMap_etale [I.IsPrime] (hs : s ∉ I) (hq : 1 ≤ q) : (powerSubringMap (k := k) I I' hI' q).toRingHom.Etale := by
  exact etale_of_away_criterion (powerSubringMap (k := k) I I' hI' q).toRingHom f
    (isUnit_powerSubringMap (k := k) s I I' hI' q f hf hq)
    (powerSubringMap_surjective_up_to_powers (k := k) s I I' hI' q f hf)
    (powerSubringMap_injective (k := k) s I I' hI' q hs)

end

section

variable {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B'] (s : B) [IsLocalization.Away s B']

include s in
lemma algebraMap_mem_nonZeroDivisors : ∀ y ∈ nonZeroDivisors B, algebraMap B B' y ∈ nonZeroDivisors B' := by
  exact fun y hy => IsLocalization.nonZeroDivisors_le_comap (Submonoid.powers s) B' hy

noncomputable def fractionMap : FractionRing B →+* FractionRing B' :=
  IsLocalization.lift (M := nonZeroDivisors B) (S := FractionRing B)
    (g := (algebraMap B' (FractionRing B')).comp (algebraMap B B'))
    (fun y => IsLocalization.map_units (FractionRing B') (⟨_, algebraMap_mem_nonZeroDivisors s y.1 y.2⟩ : nonZeroDivisors B'))

lemma fractionMap_comp_algebraMap : (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s).comp (algebraMap B (FractionRing B)) =
    (algebraMap B' (FractionRing B')).comp (algebraMap B B') := by
  exact IsLocalization.lift_comp _

lemma fractionMap_algebraMap (b : B) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s (algebraMap B (FractionRing B) b) =
    algebraMap B' (FractionRing B') (algebraMap B B' b) := by
  exact IsLocalization.lift_eq _ _

lemma fractionMap_smul (b : B) (x : FractionRing B) :
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s (b • x) = algebraMap B' (FractionRing B') (algebraMap B B' b) * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s x := by
  rw [Algebra.smul_def, map_mul, fractionMap_algebraMap]

lemma fractionMap_kernel_spec (x : FractionRing B) (h : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap (B' := B') s x = 0) : ∃ n : ℕ, s ^ n • x = 0 := by
  obtain ⟨⟨a, d⟩, hx⟩ := IsLocalization.surj (nonZeroDivisors B) x
  simp only at hx
  have h1 : algebraMap B' (FractionRing B') (algebraMap B B' a) = 0 := by
    rw [← fractionMap_algebraMap s, ← hx, map_mul, h, zero_mul]
  have h2 : algebraMap B B' a = 0 := by
    rw [← map_zero (algebraMap B' (FractionRing B'))] at h1
    exact IsFractionRing.injective B' (FractionRing B') h1
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers s) B' a).1 h2
  simp only at hn
  refine ⟨n, ?_⟩
  have hu : IsUnit (algebraMap B (FractionRing B) d) := IsLocalization.map_units (FractionRing B) d
  apply hu.mul_left_eq_zero.1
  rw [Algebra.smul_def, mul_assoc, hx, ← map_mul, hn, map_zero]

end

section

variable {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B'] (s : B) [IsLocalization.Away s B']
  (QB : BigradedData B (FractionRing B)) (QB' : BigradedData B' (FractionRing B'))

def gradedImagePiece (ν : ℕ × ℕ) : Submodule B' (FractionRing B') where
  carrier := {y | ∃ n : ℕ, ∃ x ∈ QB.piece ν,
    algebraMap B' (FractionRing B') (algebraMap B B' s) ^ n * y = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s x}
  zero_mem' := ⟨0, 0, Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro y1 y2 ⟨n1, x1, hx1, h1⟩ ⟨n2, x2, hx2, h2⟩
    refine ⟨n1 + n2, s ^ n2 • x1 + s ^ n1 • x2,
      Submodule.add_mem _ (Submodule.smul_mem _ _ hx1) (Submodule.smul_mem _ _ hx2), ?_⟩
    rw [map_add, fractionMap_smul, fractionMap_smul, ← h1, ← h2]
    simp only [map_pow]; ring
  smul_mem' := by
    rintro b' y ⟨n, x, hx, h⟩
    obtain ⟨⟨a, ⟨_, j, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers s) b'
    simp only at hb
    refine ⟨n + j, a • x, Submodule.smul_mem _ _ hx, ?_⟩
    rw [Algebra.smul_def, fractionMap_smul, ← h, ← hb]
    simp only [map_mul, map_pow]; ring

lemma mul_mem_gradedImagePiece {μ₁ μ₂ : ℕ × ℕ} {y₁ y₂ : FractionRing B'} (h₁ : y₁ ∈ gradedImagePiece s QB μ₁) (h₂ : y₂ ∈ gradedImagePiece s QB μ₂) :
    y₁ * y₂ ∈ gradedImagePiece s QB (μ₁ + μ₂) := by
  obtain ⟨n₁, x₁, hx₁, e₁⟩ := h₁
  obtain ⟨n₂, x₂, hx₂, e₂⟩ := h₂
  refine ⟨n₁ + n₂, x₁ * x₂, QB.mul_mem_piece _ _ _ _ hx₁ hx₂, ?_⟩
  rw [map_mul, ← e₁, ← e₂, pow_add]
  ring

lemma one_mem_gradedImagePiece : (1 : FractionRing B') ∈ gradedImagePiece s QB 0 := by
  refine ⟨0, 1, QB.one_mem_piece, ?_⟩
  rw [pow_zero, one_mul, map_one]

def gradedImageSubalgebra : Subalgebra B' (AddMonoidAlgebra (FractionRing B') (ℕ × ℕ)) where
  carrier := {F | ∀ ν, F.coeff ν ∈ gradedImagePiece s QB ν}
  mul_mem' := by
    classical
    intro F G hF hG ν
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    refine Submodule.sum_mem _ (fun a _ => Submodule.sum_mem _ (fun b _ => ?_))
    split_ifs with h
    · rw [← h]; exact mul_mem_gradedImagePiece s QB (hF a) (hG b)
    · exact Submodule.zero_mem _
  one_mem' := by
    intro ν
    show (AddMonoidAlgebra.single (0 : ℕ × ℕ) (1 : FractionRing B')).coeff ν ∈ gradedImagePiece s QB ν
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [← h]; exact one_mem_gradedImagePiece s QB
    · exact Submodule.zero_mem _
  add_mem' := by
    intro F G hF hG ν
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact Submodule.add_mem _ (hF ν) (hG ν)
  zero_mem' := fun ν => by
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact Submodule.zero_mem _
  algebraMap_mem' := by
    intro r ν
    show (AddMonoidAlgebra.single (0 : ℕ × ℕ) (algebraMap B' (FractionRing B') r)).coeff ν ∈ gradedImagePiece s QB ν
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [← h, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r (one_mem_gradedImagePiece s QB)
    · exact Submodule.zero_mem _

variable (Φ : TensorProduct B B' QB.bigradedAlgebra ≃ₐ[B'] QB'.bigradedAlgebra)
  (hΦ : ∀ (ν : ℕ × ℕ) (x : FractionRing B) (hx : x ∈ QB.piece ν) (b : B'),
    ((Φ (b ⊗ₜ QB.generator hx) : QB'.bigradedAlgebra) : AddMonoidAlgebra (FractionRing B') (ℕ × ℕ)) =
      AddMonoidAlgebra.single ν (algebraMap B' (FractionRing B') b * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s x))

private lemma b_coeff_mem_piece {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K)
    {F : AddMonoidAlgebra K (ℕ × ℕ)} (hF : F ∈ Q.bigradedAlgebra) (ν : ℕ × ℕ) : F.coeff ν ∈ Q.piece ν := by
  classical
  unfold BigradedData.bigradedAlgebra at hF
  induction hF using Algebra.adjoin_induction generalizing ν with
  | mem F hF' =>
    obtain ⟨μ, x, hx, rfl⟩ := hF'
    rw [bigradedMonomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · exact h ▸ hx
    · exact Submodule.zero_mem _
  | algebraMap r =>
    rw [AddMonoidAlgebra.coe_algebraMap, Function.comp_apply, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [← h, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r Q.one_mem_piece
    · exact Submodule.zero_mem _
  | add F G _ _ hF hG =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact Submodule.add_mem _ (hF ν) (hG ν)
  | mul F G _ _ hF hG =>
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    refine Submodule.sum_mem _ (fun a _ => Submodule.sum_mem _ (fun b _ => ?_))
    split_ifs with h
    · rw [← h]
      exact Q.mul_mem_piece _ _ _ _ (hF a) (hG b)
    · exact Submodule.zero_mem _

include hΦ in
lemma fractionMap_mem_gradedPiece (ν : ℕ × ℕ) (x : FractionRing B) (hx : x ∈ QB.piece ν) : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s x ∈ QB'.piece ν := by
  classical
  have hm := b_coeff_mem_piece QB' (Φ (1 ⊗ₜ QB.generator hx)).2 ν
  rw [hΦ ν x hx 1, AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl, map_one, one_mul] at hm
  exact hm

include hΦ in
lemma tensorMap_one_tmul_mem (z : QB.bigradedAlgebra) : (Φ (1 ⊗ₜ z) : AddMonoidAlgebra (FractionRing B') (ℕ × ℕ)) ∈ gradedImageSubalgebra s QB := by
  obtain ⟨z, hz⟩ := z
  have key : ∀ (y : AddMonoidAlgebra (FractionRing B) (ℕ × ℕ))
      (hy : y ∈ Algebra.adjoin B {f | ∃ (ν : ℕ × ℕ) (x : FractionRing B), x ∈ QB.piece ν ∧ f = bigradedMonomial ν x}),
      (Φ (1 ⊗ₜ (⟨y, hy⟩ : QB.bigradedAlgebra)) : AddMonoidAlgebra (FractionRing B') (ℕ × ℕ)) ∈
        gradedImageSubalgebra s QB := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy' =>
      obtain ⟨ν, x, hx, rfl⟩ := hy'
      have e : (⟨bigradedMonomial ν x, Algebra.subset_adjoin ⟨ν, x, hx, rfl⟩⟩ : QB.bigradedAlgebra) = QB.generator hx := rfl
      rw [e, hΦ ν x hx 1, map_one, one_mul]
      classical
      show ∀ μ, (AddMonoidAlgebra.single ν (_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s x)).coeff μ ∈ gradedImagePiece s QB μ
      intro μ
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs with h
      · subst h
        exact ⟨0, x, hx, by rw [pow_zero, one_mul]⟩
      · exact Submodule.zero_mem _
    | algebraMap r =>
      have e : (1 : B') ⊗ₜ[B] (⟨algebraMap B _ r, Subalgebra.algebraMap_mem _ r⟩ : QB.bigradedAlgebra) =
          algebraMap B' (TensorProduct B B' QB.bigradedAlgebra) (algebraMap B B' r) := by
        have e1 : (⟨algebraMap B _ r, Subalgebra.algebraMap_mem _ r⟩ : QB.bigradedAlgebra) = r • (1 : QB.bigradedAlgebra) := by
          rw [← Algebra.algebraMap_eq_smul_one]
          rfl
        rw [e1, ← TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.algebraMap_apply,
          Algebra.algebraMap_self, RingHom.id_apply]
      rw [e, AlgEquiv.commutes]
      exact Subalgebra.algebraMap_mem _ _
    | add y₁ y₂ h₁ h₂ ih₁ ih₂ =>
      have e : (⟨y₁ + y₂, Subalgebra.add_mem _ h₁ h₂⟩ : QB.bigradedAlgebra) =
          (⟨y₁, h₁⟩ : QB.bigradedAlgebra) + ⟨y₂, h₂⟩ := Subtype.ext rfl
      rw [e, TensorProduct.tmul_add, map_add, Subalgebra.coe_add]
      exact Subalgebra.add_mem _ ih₁ ih₂
    | mul y₁ y₂ h₁ h₂ ih₁ ih₂ =>
      have e : (⟨y₁ * y₂, Subalgebra.mul_mem _ h₁ h₂⟩ : QB.bigradedAlgebra) =
          (⟨y₁, h₁⟩ : QB.bigradedAlgebra) * ⟨y₂, h₂⟩ := Subtype.ext rfl
      rw [e, ← one_mul (1 : B'), ← Algebra.TensorProduct.tmul_mul_tmul, map_mul, Subalgebra.coe_mul]
      exact Subalgebra.mul_mem _ ih₁ ih₂
  exact key z hz

include hΦ in
lemma tensorMap_mem_gradedImageSubalgebra (t : TensorProduct B B' QB.bigradedAlgebra) :
    (Φ t : AddMonoidAlgebra (FractionRing B') (ℕ × ℕ)) ∈ gradedImageSubalgebra s QB := by
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [map_zero, ZeroMemClass.coe_zero]
    exact Subalgebra.zero_mem _
  | tmul b z =>
    have e : b ⊗ₜ[B] z = b • ((1 : B') ⊗ₜ[B] z) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, Subalgebra.coe_smul]
    exact Subalgebra.smul_mem _ (tensorMap_one_tmul_mem s QB QB' Φ hΦ z) b
  | add t₁ t₂ h₁ h₂ =>
    rw [map_add, Subalgebra.coe_add]
    exact Subalgebra.add_mem _ h₁ h₂

include hΦ in
lemma exists_gradedPiece_preimage_up_to_power (ν : ℕ × ℕ) (x' : FractionRing B') (hx' : x' ∈ QB'.piece ν) : ∃ n : ℕ, ∃ x ∈ QB.piece ν,
    algebraMap B' (FractionRing B') (algebraMap B B' s) ^ n * x' = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s x := by
  classical
  have hmem := tensorMap_mem_gradedImageSubalgebra s QB QB' Φ hΦ (Φ.symm (QB'.generator hx'))
  rw [AlgEquiv.apply_symm_apply] at hmem
  have h2 : (QB'.generator hx' : AddMonoidAlgebra (FractionRing B') (ℕ × ℕ)).coeff ν ∈ gradedImagePiece s QB ν := hmem ν
  rw [show (QB'.generator hx' : AddMonoidAlgebra (FractionRing B') (ℕ × ℕ)) = AddMonoidAlgebra.single ν x' from rfl,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply, if_pos rfl] at h2
  exact h2

include hΦ in
lemma exists_pow_smul_mem_of_fractionMap_mem (m : ℕ) (hI' : QB'.baseIdeal = QB.baseIdeal.map (algebraMap B B')) (ν : ℕ × ℕ) (x : FractionRing B)
    (h : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s x ∈ QB'.baseIdeal ^ m • QB'.piece ν) : ∃ n : ℕ, s ^ n • x ∈ QB.baseIdeal ^ m • QB.piece ν := by
  have hT : ∀ y ∈ QB'.baseIdeal ^ m • QB'.piece ν, ∃ n : ℕ, ∃ z ∈ QB.baseIdeal ^ m • QB.piece ν,
      algebraMap B' (FractionRing B') (algebraMap B B' s) ^ n * y = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s z := by
    intro y hy
    refine Submodule.smul_induction_on (p := fun y => ∃ n : ℕ, ∃ z ∈ QB.baseIdeal ^ m • QB.piece ν,
      algebraMap B' (FractionRing B') (algebraMap B B' s) ^ n * y = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s z) hy ?_ ?_
    · intro a ha y hy
      rw [hI', ← Ideal.map_pow] at ha
      obtain ⟨⟨⟨a₀, ha₀⟩, ⟨_, k, rfl⟩⟩, hk⟩ := (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s) B').1 ha
      simp only at hk
      obtain ⟨j, x₁, hx₁, hj⟩ := exists_gradedPiece_preimage_up_to_power s QB QB' Φ hΦ ν y hy
      refine ⟨k + j, a₀ • x₁, Submodule.smul_mem_smul ha₀ hx₁, ?_⟩
      rw [fractionMap_smul, ← hj, ← hk, Algebra.smul_def]
      simp only [map_mul, map_pow]
      ring
    · rintro y₁ y₂ ⟨n₁, z₁, hz₁, e₁⟩ ⟨n₂, z₂, hz₂, e₂⟩
      refine ⟨n₁ + n₂, s ^ n₂ • z₁ + s ^ n₁ • z₂,
        Submodule.add_mem _ (Submodule.smul_mem _ _ hz₁) (Submodule.smul_mem _ _ hz₂), ?_⟩
      rw [map_add, fractionMap_smul, fractionMap_smul, ← e₁, ← e₂]
      simp only [map_pow]
      ring
  obtain ⟨n, z, hz, e⟩ := hT _ h
  have h0 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap (B' := B') s (s ^ n • x - z) = 0 := by
    rw [map_sub, fractionMap_smul, ← e, map_pow, map_pow, sub_self]
  obtain ⟨M, hM⟩ := fractionMap_kernel_spec s _ h0
  refine ⟨M + n, ?_⟩
  rw [smul_sub, sub_eq_zero, ← mul_smul, ← pow_add] at hM
  rw [hM]
  exact Submodule.smul_mem _ _ hz

end

section

lemma quotient_mk_lift {A : Type u} [CommRing A] (I : Ideal A) (x : A ⧸ I) : Ideal.Quotient.mk I (quotientLift I x) = x := by
  unfold quotientLift
  exact Function.surjInv_eq _ x

lemma sum_smul_sub_sum_smul_mem {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] {ιx : Type*} [Fintype ιx]
    (J : Ideal R) (P : Submodule R N) (a a' : ιx → R) (v : ιx → N) (ha : ∀ i, a i - a' i ∈ J)
    (hv : ∀ i, v i ∈ P) : ∑ i, a i • v i - ∑ i, a' i • v i ∈ J • P := by
  rw [← Finset.sum_sub_distrib]
  refine Submodule.sum_mem _ (fun i _ => ?_)
  rw [← sub_smul]
  exact Submodule.smul_mem_smul (ha i) (hv i)

variable {k : Type u} [Field k] {B B' : Type u} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
  [Algebra B B'] (s : B) [IsLocalization.Away s B']
  (QB : BigradedData B (FractionRing B)) (QB' : BigradedData B' (FractionRing B')) (q m : ℕ)
  (κ : powerSubalgebra k QB.baseIdeal q →ₐ[k] B ⧸ QB.baseIdeal ^ m) (κ'' : powerSubalgebra k QB'.baseIdeal q →ₐ[k] B' ⧸ QB'.baseIdeal ^ m)
  (io : powerSubalgebra k QB.baseIdeal q →ₐ[k] powerSubalgebra k QB'.baseIdeal q)
  (hκ : ∀ c, κ'' (io c) = Ideal.Quotient.mk _ (algebraMap B B' (quotientLift _ (κ c))))
  (hIm : (QB.baseIdeal ^ m).map (algebraMap B B') ≤ QB'.baseIdeal ^ m)
  (hM : ∀ ν, ∀ x ∈ QB.piece ν, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s x ∈ QB'.piece ν)

include hIm hM in
lemma fractionMap_mem_smul_gradedPiece {ν : ℕ × ℕ} {x : FractionRing B} (hx : x ∈ QB.baseIdeal ^ m • QB.piece ν) :
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s x ∈ QB'.baseIdeal ^ m • QB'.piece ν := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro a ha y hy
    rw [fractionMap_smul, ← Algebra.smul_def]
    exact Submodule.smul_mem_smul (hIm (Ideal.mem_map_of_mem _ ha)) (hM ν y hy)
  · intro y z hy hz
    rw [map_add]
    exact Submodule.add_mem _ hy hz

lemma fractionMap_sub_sum {ιx : Type*} [Fintype ιx] (x : FractionRing B) (a : ιx → B) (v : ιx → FractionRing B) :
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap (B' := B') s (x - ∑ i, a i • v i) = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s x - ∑ i, algebraMap B B' (a i) • _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s (v i) := by
  rw [map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [fractionMap_smul, Algebra.smul_def]

include hκ in
lemma lift_residue_swap_mem (c : powerSubalgebra k QB.baseIdeal q) :
    algebraMap B B' (quotientLift _ (κ c)) - quotientLift _ (κ'' (io c)) ∈ QB'.baseIdeal ^ m := by
  rw [← Ideal.Quotient.eq, quotient_mk_lift, hκ]

include hκ hIm in
lemma jetResidue_powerSubringMap (f : powerSubalgebra k QB.baseIdeal q) (hfs : κ f = Ideal.Quotient.mk _ s) :
    κ'' (io f) = Ideal.Quotient.mk _ (algebraMap B B' s) := by
  rw [hκ, hfs, Ideal.Quotient.eq, ← map_sub]
  apply hIm
  apply Ideal.mem_map_of_mem
  rw [← Ideal.Quotient.eq, quotient_mk_lift]

include hκ hIm hM in
lemma fractionMap_expansion_sub_mem {ιx : Type*} [Fintype ιx] {ν : ℕ × ℕ} {x : FractionRing B} (c : ιx → powerSubalgebra k QB.baseIdeal q)
    (v : ιx → FractionRing B) (hv : ∀ i, v i ∈ QB.piece ν)
    (h : x - ∑ i, quotientLift _ (κ (c i)) • v i ∈ QB.baseIdeal ^ m • QB.piece ν) :
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s x - ∑ i, quotientLift _ (κ'' (io (c i))) • _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s (v i) ∈ QB'.baseIdeal ^ m • QB'.piece ν := by
  have h1 := fractionMap_mem_smul_gradedPiece s QB QB' m hIm hM h
  rw [fractionMap_sub_sum] at h1
  have h2 := sum_smul_sub_sum_smul_mem (QB'.baseIdeal ^ m) (QB'.piece ν)
    (fun i => algebraMap B B' (quotientLift _ (κ (c i)))) (fun i => quotientLift _ (κ'' (io (c i))))
    (fun i => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap (B' := B') s (v i))
    (fun i => lift_residue_swap_mem QB QB' q m κ κ'' io hκ (c i)) (fun i => hM ν (v i) (hv i))
  have h3 := Submodule.add_mem _ h1 h2
  rwa [sub_add_sub_cancel] at h3

include hκ hIm hM in
lemma exists_expansion_after_localization {ιx : Type*} [Fintype ιx] {ν : ℕ × ℕ} (f : powerSubalgebra k QB.baseIdeal q) (hfs : κ f = Ideal.Quotient.mk _ s)
    (hfu : IsUnit (io f)) {x' : FractionRing B'} {x : FractionRing B} (n : ℕ)
    (hn : algebraMap B' (FractionRing B') (algebraMap B B' s) ^ n * x' = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s x)
    (c : ιx → powerSubalgebra k QB.baseIdeal q) (v : ιx → FractionRing B) (hv : ∀ i, v i ∈ QB.piece ν)
    (h : x - ∑ i, quotientLift _ (κ (c i)) • v i ∈ QB.baseIdeal ^ m • QB.piece ν) :
    x' - ∑ i, quotientLift _ (κ'' (↑(hfu.unit⁻¹) ^ n * io (c i))) • _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s (v i) ∈ QB'.baseIdeal ^ m • QB'.piece ν := by
  set u : powerSubalgebra k QB'.baseIdeal q := ↑(hfu.unit⁻¹) with hu_def
  have hinv : u * io f = 1 := hfu.val_inv_mul
  set t : B' := IsLocalization.Away.invSelf s with ht_def
  have hst : algebraMap B B' s * t = 1 := IsLocalization.Away.mul_invSelf s
  have hκu : κ'' u = Ideal.Quotient.mk _ t := by
    have h1 : κ'' u * Ideal.Quotient.mk (QB'.baseIdeal ^ m) (algebraMap B B' s) = 1 := by
      rw [← jetResidue_powerSubringMap s QB QB' q m κ κ'' io hκ hIm f hfs, ← map_mul, hinv, map_one]
    have h2 : Ideal.Quotient.mk (QB'.baseIdeal ^ m) (algebraMap B B' s) * Ideal.Quotient.mk _ t = 1 := by
      rw [← map_mul, hst, map_one]
    calc κ'' u = κ'' u * (Ideal.Quotient.mk (QB'.baseIdeal ^ m) (algebraMap B B' s) * Ideal.Quotient.mk _ t) := by
          rw [h2, mul_one]
      _ = Ideal.Quotient.mk _ t := by rw [← mul_assoc, h1, one_mul]
  have H0 := fractionMap_expansion_sub_mem s QB QB' q m κ κ'' io hκ hIm hM c v hv h
  have Hb := Submodule.smul_mem (QB'.baseIdeal ^ m • QB'.piece ν) (t ^ n) H0
  have Hc := sum_smul_sub_sum_smul_mem (QB'.baseIdeal ^ m) (QB'.piece ν)
    (fun i => t ^ n * quotientLift _ (κ'' (io (c i)))) (fun i => quotientLift _ (κ'' (u ^ n * io (c i))))
    (fun i => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap (B' := B') s (v i))
    (fun i => by
      rw [← Ideal.Quotient.eq]
      simp only [map_mul, map_pow, quotient_mk_lift, hκu])
    (fun i => hM ν (v i) (hv i))
  have hx' : t ^ n • _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap (B' := B') s x = x' := by
    rw [← hn, Algebra.smul_def, ← mul_assoc, ← map_pow, ← map_mul, ← mul_pow, mul_comm t, hst, one_pow,
      map_one, one_mul]
  have H := Submodule.add_mem _ Hb Hc
  rw [smul_sub, hx', Finset.smul_sum] at H
  simp only [smul_smul] at H
  rwa [sub_add_sub_cancel] at H

private lemma c_sum_mem_of_sub_mem {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] {ιx : Type*} [Fintype ιx]
    (J : Ideal R) (P : Submodule R N) (a a' : ιx → R) (v : ιx → N) (ha : ∀ i, a i - a' i ∈ J)
    (hv : ∀ i, v i ∈ P) (h : ∑ i, a' i • v i ∈ J • P) : ∑ i, a i • v i ∈ J • P := by
  have h2 := Submodule.add_mem _ (sum_smul_sub_sum_smul_mem J P a a' v ha hv) h
  rwa [sub_add_cancel] at h2

include hκ hIm hM in
lemma expansion_coefficients_unique {ιx : Type*} [Fintype ιx] {ν : ℕ × ℕ} (f : powerSubalgebra k QB.baseIdeal q) (hfs : κ f = Ideal.Quotient.mk _ s)
    (hfu : IsUnit (io f)) (hsurj : ∀ c' : powerSubalgebra k QB'.baseIdeal q, ∃ (d : powerSubalgebra k QB.baseIdeal q) (n : ℕ), c' * io f ^ n = io d)
    (hinj : ∀ x ∈ QB.piece ν, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s x ∈ QB'.baseIdeal ^ m • QB'.piece ν → ∃ n : ℕ, s ^ n • x ∈ QB.baseIdeal ^ m • QB.piece ν)
    (v : ιx → FractionRing B) (hv : ∀ i, v i ∈ QB.piece ν)
    (huniq0 : ∀ c : ιx → powerSubalgebra k QB.baseIdeal q, (∑ i, quotientLift _ (κ (c i)) • v i ∈ QB.baseIdeal ^ m • QB.piece ν) → c = 0)
    {x' : FractionRing B'} (c₁ c₂ : ιx → powerSubalgebra k QB'.baseIdeal q)
    (h₁ : x' - ∑ i, quotientLift _ (κ'' (c₁ i)) • _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s (v i) ∈ QB'.baseIdeal ^ m • QB'.piece ν)
    (h₂ : x' - ∑ i, quotientLift _ (κ'' (c₂ i)) • _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s (v i) ∈ QB'.baseIdeal ^ m • QB'.piece ν) : c₁ = c₂ := by
  classical
  let y : ιx → FractionRing B' := fun i =>
    _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap (B' := B') s (v i)
  have hy : ∀ i, y i ∈ QB'.piece ν := fun i => hM ν (v i) (hv i)
  let d : ιx → powerSubalgebra k QB'.baseIdeal q := fun i => c₁ i - c₂ i
  have Hd : ∑ i, quotientLift _ (κ'' (d i)) • y i ∈ QB'.baseIdeal ^ m • QB'.piece ν := by
    have h12 := Submodule.sub_mem _ h₂ h₁
    rw [sub_sub_sub_cancel_left] at h12
    refine c_sum_mem_of_sub_mem _ _ _
      (fun i => quotientLift _ (κ'' (c₁ i)) - quotientLift _ (κ'' (c₂ i))) y (fun i => ?_) hy ?_
    · rw [← Ideal.Quotient.eq]
      simp only [map_sub, quotient_mk_lift, d]
    · simp only [sub_smul, Finset.sum_sub_distrib]
      exact h12
  choose e n he using fun i => hsurj (d i)
  have hnN : ∀ i, n i ≤ ∑ j, n j := fun i =>
    Finset.single_le_sum (fun j _ => Nat.zero_le (n j)) (Finset.mem_univ i)
  let g : ιx → powerSubalgebra k QB.baseIdeal q := fun i => e i * f ^ (∑ j, n j - n i)
  have hg : ∀ i, io (g i) = d i * io f ^ (∑ j, n j) := by
    intro i
    simp only [g, map_mul, map_pow, ← he i, mul_assoc, ← pow_add, Nat.add_sub_cancel' (hnN i)]
  have hres := jetResidue_powerSubringMap s QB QB' q m κ κ'' io hκ hIm f hfs
  have H3 : ∑ i, quotientLift _ (κ'' (io (g i))) • y i ∈ QB'.baseIdeal ^ m • QB'.piece ν := by
    refine c_sum_mem_of_sub_mem _ _ _
      (fun i => algebraMap B B' s ^ (∑ j, n j) * quotientLift _ (κ'' (d i))) y (fun i => ?_) hy ?_
    · rw [← Ideal.Quotient.eq]
      simp only [hg i, map_mul, map_pow, quotient_mk_lift, hres]
      ring
    · have := Submodule.smul_mem _ (algebraMap B B' s ^ (∑ j, n j)) Hd
      rw [Finset.smul_sum] at this
      simpa only [smul_smul] using this
  have hfX : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap (B' := B') s
      (∑ i, quotientLift _ (κ (g i)) • v i) = ∑ i, algebraMap B B' (quotientLift _ (κ (g i))) • y i := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun i _ => by rw [fractionMap_smul, Algebra.smul_def])
  have H4 : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap (B' := B') s
      (∑ i, quotientLift _ (κ (g i)) • v i) ∈ QB'.baseIdeal ^ m • QB'.piece ν := by
    rw [hfX]
    exact c_sum_mem_of_sub_mem _ _ _ (fun i => quotientLift _ (κ'' (io (g i)))) y
      (fun i => lift_residue_swap_mem QB QB' q m κ κ'' io hκ (g i)) hy H3
  have hXp : ∑ i, quotientLift _ (κ (g i)) • v i ∈ QB.piece ν :=
    Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hv i))
  obtain ⟨n', hn'⟩ := hinj _ hXp H4
  have H6 : ∑ i, quotientLift _ (κ (f ^ n' * g i)) • v i ∈ QB.baseIdeal ^ m • QB.piece ν := by
    refine c_sum_mem_of_sub_mem _ _ _ (fun i => s ^ n' * quotientLift _ (κ (g i))) v (fun i => ?_) hv ?_
    · rw [← Ideal.Quotient.eq]
      simp only [map_mul, map_pow, quotient_mk_lift, hfs]
    · rw [Finset.smul_sum] at hn'
      simpa only [smul_smul] using hn'
  have h0 := huniq0 (fun i => f ^ n' * g i) H6
  funext i
  have hi : f ^ n' * g i = 0 := congrFun h0 i
  have h7 : io f ^ n' * (d i * io f ^ (∑ j, n j)) = 0 := by
    rw [← hg i, ← map_pow, ← map_mul, hi, map_zero]
  rw [(hfu.pow n').mul_right_eq_zero, (hfu.pow _).mul_left_eq_zero] at h7
  exact sub_eq_zero.mp h7

end

section

variable {k : Type u} [Field k] {B B' : Type u} [CommRing B] [CommRing B'] [Algebra k B] [Algebra k B']
  [Algebra B B'] (s : B) [IsLocalization.Away s B']
  (QB : BigradedData B (FractionRing B)) (QB' : BigradedData B' (FractionRing B')) (q m : ℕ)
  (κ : powerSubalgebra k QB.baseIdeal q →ₐ[k] B ⧸ QB.baseIdeal ^ m) (κ'' : powerSubalgebra k QB'.baseIdeal q →ₐ[k] B' ⧸ QB'.baseIdeal ^ m)
  (io : powerSubalgebra k QB.baseIdeal q →ₐ[k] powerSubalgebra k QB'.baseIdeal q)
  (hκ : ∀ c, κ'' (io c) = Ideal.Quotient.mk _ (algebraMap B B' (quotientLift _ (κ c))))
  (hIm : (QB.baseIdeal ^ m).map (algebraMap B B') ≤ QB'.baseIdeal ^ m)
  (hM : ∀ ν, ∀ x ∈ QB.piece ν, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s x ∈ QB'.piece ν)

include hκ hIm hM in
theorem isJetOf_localization (f : powerSubalgebra k QB.baseIdeal q) (hfs : κ f = Ideal.Quotient.mk _ s)
    (hfu : IsUnit (io f)) (hsurj : ∀ c' : powerSubalgebra k QB'.baseIdeal q, ∃ (d : powerSubalgebra k QB.baseIdeal q) (n : ℕ), c' * io f ^ n = io d)
    (hspan : ∀ ν, ∀ x' ∈ QB'.piece ν, ∃ n : ℕ, ∃ x ∈ QB.piece ν,
      algebraMap B' (FractionRing B') (algebraMap B B' s) ^ n * x' = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s x)
    (hinj : ∀ ν, ∀ x ∈ QB.piece ν, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s x ∈ QB'.baseIdeal ^ m • QB'.piece ν → ∃ n : ℕ, s ^ n • x ∈ QB.baseIdeal ^ m • QB.piece ν)
    (J : JetPresentation (powerSubalgebra k QB.baseIdeal q)) (w : Fin J.rank → FractionRing B) (hJ : QB.IsJetBasis q m κ J w) :
    QB'.IsJetBasis q m κ'' (J.map io.toRingHom) (fun i => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s (w i)) := by
  classical
  have hJ0 := hJ
  unfold BigradedData.IsJetBasis at hJ0 ⊢
  simp only [JetPresentation.map.eq_1, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  obtain ⟨hw, hexp, hmul, hunit, hlev⟩ := hJ0
  have hvmem : ∀ (ν : ℕ × ℕ) (i : {i : Fin J.rank // J.degree i = ν}), w i.val ∈ QB.piece ν := by
    intro ν i
    obtain ⟨i, hi⟩ := i
    subst hi
    exact hw i
  refine ⟨fun i => hM _ _ (hw i), ?_, ?_, ?_, ?_⟩
  · intro ν hν x' hx'
    obtain ⟨n, x, hx, hn⟩ := hspan ν x' hx'
    obtain ⟨c, hc, -⟩ := hexp ν hν x hx
    have huniq0 : ∀ c₀ : {i : Fin J.rank // J.degree i = ν} → powerSubalgebra k QB.baseIdeal q,
        (∑ i, quotientLift _ (κ (c₀ i)) • w i.val ∈ QB.baseIdeal ^ m • QB.piece ν) → c₀ = 0 := by
      intro c₀ hc₀
      have hx0 : (∑ i, quotientLift _ (κ (c₀ i)) • w i.val) ∈ QB.piece ν :=
        Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hvmem ν i))
      obtain ⟨c₁, -, hc₁⟩ := hexp ν hν _ hx0
      have e1 : c₀ = c₁ := hc₁ c₀ (by beta_reduce; rw [sub_self]; exact Submodule.zero_mem _)
      have e2 : (0 : {i : Fin J.rank // J.degree i = ν} → powerSubalgebra k QB.baseIdeal q) = c₁ := by
        refine hc₁ 0 ?_
        beta_reduce
        refine Submodule.sub_mem _ hc₀ (Submodule.sum_mem _ (fun i _ => ?_))
        have hl : quotientLift (QB.baseIdeal ^ m) (κ ((0 : {i : Fin J.rank // J.degree i = ν} → powerSubalgebra k QB.baseIdeal q) i)) ∈ QB.baseIdeal ^ m := by
          rw [← Ideal.Quotient.eq_zero_iff_mem, quotient_mk_lift, Pi.zero_apply, map_zero]
        exact Submodule.smul_mem_smul hl (hvmem ν i)
      rw [e1, ← e2]
    refine ⟨fun i => ↑(hfu.unit⁻¹) ^ n * io (c i), ?_, ?_⟩
    · exact exists_expansion_after_localization s QB QB' q m κ κ'' io hκ hIm hM f hfs hfu n hn c
        (fun i => w i.val) (hvmem ν) hc
    · intro c' hc'
      beta_reduce at hc'
      have h₂ := exists_expansion_after_localization s QB QB' q m κ κ'' io hκ hIm hM f hfs hfu n hn c
          (fun i => w i.val) (hvmem ν) hc
      have h3 := expansion_coefficients_unique (ιx := {i : Fin J.rank // J.degree i = ν}) (ν := ν)
        s QB QB' q m κ κ'' io hκ hIm hM f hfs hfu hsurj
      have h4 := h3 (hinj ν)
      have h5 := h4 (fun i : {i : Fin J.rank // J.degree i = ν} => w i.val) (hvmem ν)
      refine h5 huniq0 (x' := x') c' (fun i => ↑(hfu.unit⁻¹) ^ n * io (c i)) hc' ?_
      convert h₂ using 3
  · intro i j hij
    have h := fractionMap_expansion_sub_mem s QB QB' q m κ κ'' io hκ hIm hM
      (fun l : {l : Fin J.rank // J.degree l = J.degree i + J.degree j} => J.mulCoeff i j l.val)
      (fun l => w l.val) (hvmem _) (hmul i j hij)
    rw [map_mul] at h
    exact h
  · have h := fractionMap_expansion_sub_mem s QB QB' q m κ κ'' io hκ hIm hM
      (fun l : {l : Fin J.rank // J.degree l = 0} => J.unitCoeff l.val)
      (fun l => w l.val) (hvmem _) hunit
    rw [map_one] at h
    exact h
  · intro i n n' hi
    exact fractionMap_expansion_sub_mem s QB QB' q m κ κ'' io hκ hIm hM
      (fun l : {l : Fin J.rank // J.degree l = (n + 1, n')} => J.levelMap i l.val)
      (fun l => w l.val) (hvmem _) (hlev i n n' hi)

end

section

lemma gradedHom_congr {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] {Q : BigradedData A K} {Λ : Type*} [CommRing Λ]
    (f' : ∀ ν : ℕ × ℕ, Q.piece ν →+ Λ) {μ ν : ℕ × ℕ} (h : μ = ν) {x y : K} (hxy : x = y) (hx : x ∈ Q.piece μ)
    (hy : y ∈ Q.piece ν) : f' μ ⟨x, hx⟩ = f' ν ⟨y, hy⟩ := by
  subst h
  subst hxy
  rfl

lemma ringHom_ext_of_low_degree_generators {A K : Type u} [CommRing A] [CommRing K] [Algebra A K] (Q : BigradedData A K) (n₁ : ℕ)
    (h1 : Algebra.adjoin A {f | ∃ (ν : ℕ × ℕ) (x : K), x ∈ Q.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧ f = bigradedMonomial ν x} = Q.bigradedAlgebra)
    {Λ : Type*} [CommRing Λ] (F G : Q.bigradedAlgebra →+* Λ)
    (h : ∀ (ν : ℕ × ℕ) (x : Q.piece ν), ν.1 + ν.2 ≤ n₁ → F (Q.generator x.2) = G (Q.generator x.2)) : F = G := by
  have key : ∀ w ∈ Algebra.adjoin A {f | ∃ (ν : ℕ × ℕ) (x : K), x ∈ Q.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧ f = bigradedMonomial ν x},
      ∀ hw : w ∈ Q.bigradedAlgebra, F ⟨w, hw⟩ = G ⟨w, hw⟩ := by
    intro w hw
    induction hw using Algebra.adjoin_induction with
    | mem w hw =>
      obtain ⟨ν, x, hx, hν, rfl⟩ := hw
      intro _
      exact h ν ⟨x, hx⟩ hν
    | algebraMap r =>
      intro hw
      have hr : algebraMap A K r ∈ Q.piece 0 := by
        rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r Q.one_mem_piece
      have e : (⟨algebraMap A (AddMonoidAlgebra K (ℕ × ℕ)) r, hw⟩ : Q.bigradedAlgebra) = Q.generator hr := by
        apply Subtype.ext
        show algebraMap A (AddMonoidAlgebra K (ℕ × ℕ)) r = bigradedMonomial 0 (algebraMap A K r)
        rw [bigradedMonomial, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply]
      rw [e]
      exact h 0 ⟨_, hr⟩ (by simp)
    | add x y hx hy ihx ihy =>
      intro hw
      have hx' : x ∈ Q.bigradedAlgebra := h1 ▸ hx
      have hy' : y ∈ Q.bigradedAlgebra := h1 ▸ hy
      have e : (⟨x + y, hw⟩ : Q.bigradedAlgebra) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := Subtype.ext rfl
      rw [e, map_add, map_add, ihx hx', ihy hy']
    | mul x y hx hy ihx ihy =>
      intro hw
      have hx' : x ∈ Q.bigradedAlgebra := h1 ▸ hx
      have hy' : y ∈ Q.bigradedAlgebra := h1 ▸ hy
      have e : (⟨x * y, hw⟩ : Q.bigradedAlgebra) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := Subtype.ext rfl
      rw [e, map_mul, map_mul, ihx hx', ihy hy']
  ext ⟨z, hz⟩
  exact key z (h1.symm ▸ hz) hz

variable {B B' : Type u} [CommRing B] [CommRing B'] [Algebra B B'] (s : B) [IsLocalization.Away s B']
  (QB : BigradedData B (FractionRing B)) (QB' : BigradedData B' (FractionRing B'))

lemma one_tmul_algebraMap (b : B) (hz : algebraMap B (AddMonoidAlgebra (FractionRing B) (ℕ × ℕ)) b ∈ QB.bigradedAlgebra) :
    (1 : B') ⊗ₜ[B] (⟨algebraMap B _ b, hz⟩ : QB.bigradedAlgebra) =
      algebraMap B' (TensorProduct B B' QB.bigradedAlgebra) (algebraMap B B' b) := by
  have e : (⟨algebraMap B _ b, hz⟩ : QB.bigradedAlgebra) = b • (1 : QB.bigradedAlgebra) := by
    apply Subtype.ext
    simp [Algebra.smul_def]
  rw [e, TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_self, RingHom.id_apply, Algebra.algebraMap_eq_smul_one]

variable (Φ : TensorProduct B B' QB.bigradedAlgebra ≃ₐ[B'] QB'.bigradedAlgebra)
  (hΦ : ∀ (ν : ℕ × ℕ) (x : FractionRing B) (hx : x ∈ QB.piece ν) (b : B'),
    ((Φ (b ⊗ₜ QB.generator hx) : QB'.bigradedAlgebra) : AddMonoidAlgebra (FractionRing B') (ℕ × ℕ)) =
      AddMonoidAlgebra.single ν (algebraMap B' (FractionRing B') b * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s x))

include hΦ in
theorem presented_localization (n₁ : ℕ) (hP : QB.IsPresentedInDegree n₁) : QB'.IsPresentedInDegree n₁ := by
  classical
  unfold BigradedData.IsPresentedInDegree at hP ⊢
  obtain ⟨hgen, huniv⟩ := hP
  have hM := fractionMap_mem_gradedPiece s QB QB' Φ hΦ
  have key : ∀ y ∈ Algebra.adjoin B {f | ∃ (ν : ℕ × ℕ) (x : FractionRing B), x ∈ QB.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧ f = bigradedMonomial ν x},
      ∀ hy : y ∈ QB.bigradedAlgebra,
      ((Φ ((1 : B') ⊗ₜ[B] (⟨y, hy⟩ : QB.bigradedAlgebra)) : QB'.bigradedAlgebra) : AddMonoidAlgebra (FractionRing B') (ℕ × ℕ)) ∈
        Algebra.adjoin B' {f | ∃ (ν : ℕ × ℕ) (x : FractionRing B'), x ∈ QB'.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧ f = bigradedMonomial ν x} := by
    intro y hy
    induction hy using Algebra.adjoin_induction with
    | mem y hy =>
      obtain ⟨ν, x, hx, hν, rfl⟩ := hy
      intro hy
      have e : (⟨bigradedMonomial ν x, hy⟩ : QB.bigradedAlgebra) = QB.generator hx := Subtype.ext rfl
      rw [e, hΦ ν x hx 1, map_one, one_mul]
      exact Algebra.subset_adjoin ⟨ν, _, hM ν x hx, hν, rfl⟩
    | algebraMap r =>
      intro hy
      rw [one_tmul_algebraMap (B' := B') QB r hy, AlgEquiv.commutes, Subalgebra.coe_algebraMap]
      exact Subalgebra.algebraMap_mem _ _
    | add x y hx hy ihx ihy =>
      intro hxy
      have hx' : x ∈ QB.bigradedAlgebra := hgen ▸ hx
      have hy' : y ∈ QB.bigradedAlgebra := hgen ▸ hy
      have e : (⟨x + y, hxy⟩ : QB.bigradedAlgebra) = ⟨x, hx'⟩ + ⟨y, hy'⟩ := Subtype.ext rfl
      rw [e, TensorProduct.tmul_add, map_add, Subalgebra.coe_add]
      exact add_mem (ihx hx') (ihy hy')
    | mul x y hx hy ihx ihy =>
      intro hxy
      have hx' : x ∈ QB.bigradedAlgebra := hgen ▸ hx
      have hy' : y ∈ QB.bigradedAlgebra := hgen ▸ hy
      have e : (⟨x * y, hxy⟩ : QB.bigradedAlgebra) = ⟨x, hx'⟩ * ⟨y, hy'⟩ := Subtype.ext rfl
      have e2 : (1 : B') ⊗ₜ[B] ((⟨x, hx'⟩ : QB.bigradedAlgebra) * ⟨y, hy'⟩) =
          ((1 : B') ⊗ₜ[B] (⟨x, hx'⟩ : QB.bigradedAlgebra)) * ((1 : B') ⊗ₜ[B] (⟨y, hy'⟩ : QB.bigradedAlgebra)) := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [e, e2, map_mul, Subalgebra.coe_mul]
      exact mul_mem (ihx hx') (ihy hy')
  have hgen' : Algebra.adjoin B' {f | ∃ (ν : ℕ × ℕ) (x : FractionRing B'), x ∈ QB'.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧ f = bigradedMonomial ν x} =
      QB'.bigradedAlgebra := by
    apply le_antisymm
    · apply Algebra.adjoin_le
      rintro _ ⟨ν, x, hx, _, rfl⟩
      exact QB'.bigradedMonomial_mem hx
    · intro z hz
      have key2 : ∀ t : TensorProduct B B' QB.bigradedAlgebra,
          ((Φ t : QB'.bigradedAlgebra) : AddMonoidAlgebra (FractionRing B') (ℕ × ℕ)) ∈
            Algebra.adjoin B' {f | ∃ (ν : ℕ × ℕ) (x : FractionRing B'), x ∈ QB'.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧ f = bigradedMonomial ν x} := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => rw [map_zero, Subalgebra.coe_zero]; exact zero_mem _
        | tmul b y =>
          have e : b ⊗ₜ[B] y = b • ((1 : B') ⊗ₜ[B] y) := by rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [e, map_smul, Subalgebra.coe_smul]
          exact Subalgebra.smul_mem _ (key y.1 (hgen.symm ▸ y.2) y.2) b
        | add t₁ t₂ h₁ h₂ => rw [map_add, Subalgebra.coe_add]; exact add_mem h₁ h₂
      obtain ⟨t, ht⟩ := Φ.surjective ⟨z, hz⟩
      have := key2 t
      rw [ht] at this
      exact this
  refine ⟨hgen', ?_⟩
  intro Λ _ f' hone hmul
  have hpiece0 : ∀ b' : B', algebraMap B' (FractionRing B') b' ∈ QB'.piece 0 := fun b' => by
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ b' QB'.one_mem_piece
  let g : B' →+* Λ :=
    { toFun := fun b' => f' 0 ⟨_, hpiece0 b'⟩
      map_one' := (gradedHom_congr f' rfl (map_one _) _ _).trans hone
      map_mul' := fun a b => (gradedHom_congr f' (add_zero 0).symm (map_mul _ a b) _ _).trans
        (hmul 0 0 ⟨_, hpiece0 a⟩ ⟨_, hpiece0 b⟩ (by simp))
      map_zero' := (gradedHom_congr f' rfl (map_zero _) _ (zero_mem _)).trans (map_zero (f' 0))
      map_add' := fun a b => (gradedHom_congr f' rfl (map_add _ a b) _ (add_mem (hpiece0 a) (hpiece0 b))).trans
        (map_add (f' 0) ⟨_, hpiece0 a⟩ ⟨_, hpiece0 b⟩) }
  let f : ∀ ν : ℕ × ℕ, QB.piece ν →+ Λ := fun ν =>
    { toFun := fun x => f' ν ⟨_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap (B' := B') s x.1, hM ν x.1 x.2⟩
      map_zero' := (gradedHom_congr f' rfl (map_zero _) _ (zero_mem _)).trans (map_zero (f' ν))
      map_add' := fun x y => (gradedHom_congr f' rfl (map_add _ x.1 y.1) _ (add_mem (hM ν x.1 x.2) (hM ν y.1 y.2))).trans
        (map_add (f' ν) ⟨_, hM ν x.1 x.2⟩ ⟨_, hM ν y.1 y.2⟩) }
  obtain ⟨F0, hF0, -⟩ := huniv Λ f ((gradedHom_congr f' rfl (map_one _) _ _).trans hone) (by
    intro ν ν' x y h
    exact (gradedHom_congr f' rfl (map_mul _ _ _) _ _).trans (hmul ν ν' ⟨_, hM ν x.1 x.2⟩ ⟨_, hM ν' y.1 y.2⟩ h))
  have hcompat : ∀ b : B, F0 (algebraMap B QB.bigradedAlgebra b) = g (algebraMap B B' b) := by
    intro b
    have hb : algebraMap B (FractionRing B) b ∈ QB.piece 0 := by
      rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ b QB.one_mem_piece
    have e : algebraMap B QB.bigradedAlgebra b = QB.generator hb := by
      apply Subtype.ext
      show algebraMap B (AddMonoidAlgebra (FractionRing B) (ℕ × ℕ)) b = bigradedMonomial 0 (algebraMap B (FractionRing B) b)
      rw [bigradedMonomial, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply]
    rw [e]
    exact (hF0 0 ⟨_, hb⟩ (by simp)).trans (gradedHom_congr f' rfl (fractionMap_algebraMap s b) _ _)
  letI : Algebra B Λ := (g.comp (algebraMap B B')).toAlgebra
  let gA : B' →ₐ[B] Λ := { g with commutes' := fun _ => rfl }
  let FA : QB.bigradedAlgebra →ₐ[B] Λ := { F0 with commutes' := fun b => hcompat b }
  let T : TensorProduct B B' QB.bigradedAlgebra →ₐ[B] Λ := Algebra.TensorProduct.lift gA FA (fun _ _ => Commute.all _ _)
  let F : QB'.bigradedAlgebra →+* Λ := T.toRingHom.comp Φ.symm.toRingEquiv.toRingHom
  have hspec : ∀ (ν : ℕ × ℕ) (x' : QB'.piece ν), ν.1 + ν.2 ≤ n₁ → F (QB'.generator x'.2) = f' ν x' := by
    rintro ν ⟨x', hx'⟩ hν
    obtain ⟨n, x, hx, hxx⟩ := exists_gradedPiece_preimage_up_to_power s QB QB' Φ hΦ ν x' hx'
    have hu : algebraMap B' (FractionRing B') (IsLocalization.Away.invSelf (S := B') s ^ n) *
        algebraMap B' (FractionRing B') (algebraMap B B' s) ^ n = 1 := by
      rw [← map_pow (algebraMap B' (FractionRing B')) (algebraMap B B' s), ← map_mul, ← mul_pow,
        mul_comm (IsLocalization.Away.invSelf (S := B') s), IsLocalization.Away.mul_invSelf, one_pow, map_one]
    have hx'eq : x' = algebraMap B' (FractionRing B') (IsLocalization.Away.invSelf (S := B') s ^ n) * _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s x := by
      linear_combination (-x') * hu + (algebraMap B' (FractionRing B') (IsLocalization.Away.invSelf (S := B') s ^ n)) * hxx
    have hgen_eq : QB'.generator hx' = Φ ((IsLocalization.Away.invSelf (S := B') s ^ n) ⊗ₜ[B] QB.generator hx) := by
      apply Subtype.ext
      rw [hΦ ν x hx]
      show bigradedMonomial ν x' = _
      rw [bigradedMonomial, ← hx'eq]
    show T (Φ.symm (QB'.generator hx')) = _
    rw [hgen_eq, AlgEquiv.symm_apply_apply, Algebra.TensorProduct.lift_tmul]
    have h1 : FA (QB.generator hx) = f' ν ⟨_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.fractionMap s x, hM ν x hx⟩ := hF0 ν ⟨x, hx⟩ hν
    rw [h1]
    show f' 0 ⟨_, hpiece0 _⟩ * f' ν ⟨_, hM ν x hx⟩ = _
    rw [← hmul 0 ν ⟨_, hpiece0 _⟩ ⟨_, hM ν x hx⟩ (by simpa using hν)]
    exact gradedHom_congr f' (zero_add ν) hx'eq.symm _ _
  exact ⟨F, hspec, fun G hG => ringHom_ext_of_low_degree_generators QB' n₁ hgen' G F
    (fun ν x hν => (hG ν x hν).trans (hspec ν x hν).symm)⟩

end

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization

namespace Desingularization.FunctorialResolution.GroupoidSmoothness.Rees

open Desingularization.FunctorialResolution.GroupoidSmoothness Desingularization.FunctorialResolution.GroupoidSmoothness.Rees Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization

theorem jets_transfer_to_localization : Desingularization.FunctorialResolution.ProofSteps.JetDataLocalizes.{u} := by
  intro k _ _ p _ _ B _ _ _ _ 𝔠 QB hR hP e m h1 h2 J κ' w σV hJ hpres hκ hσ d τ t hE1 hE2 hτ f hf B' _ _ _ _ _ QB' hR'
  set s : B := σV f with hs_def
  have hI' : QB'.baseIdeal = QB.baseIdeal.map (algebraMap B B') := hR'.1
  have hq : 1 ≤ p ^ e := Nat.one_le_pow _ _ (Nat.Prime.pos Fact.out)
  haveI : Algebra.Smooth B B' := Algebra.Smooth.of_isLocalization_Away s
  obtain ⟨Φ, hΦ⟩ := rees_baseChange_smooth k B (FractionRing B) B' (FractionRing B')
    (fractionMap (B' := B') s) (fractionMap_comp_algebraMap s) 𝔠 QB.baseIdeal QB QB' hR hR'
  have hdisj : Disjoint (Submonoid.powers s : Set B) (QB.baseIdeal : Set B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hf (hP.mem_of_pow_mem n hn)
  have hP' : QB'.baseIdeal.IsPrime := by
    rw [hI']
    exact IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers s) B' _ hP hdisj
  obtain ⟨κ'', hκ''⟩ := exists_frobenius_power_lift k p B' QB'.baseIdeal e m hP'.isRadical h2
  let ι := powerSubringMap (k := k) QB.baseIdeal QB'.baseIdeal hI' (p ^ e)
  have hIm : (QB.baseIdeal ^ m).map (algebraMap B B') ≤ QB'.baseIdeal ^ m := by
    rw [Ideal.map_pow, hI']
  have hιgen : ∀ x : B, ι ⟨_, pow_mem_frobeniusPowerSubalgebra k QB.baseIdeal (p ^ e) x⟩ =
      ⟨_, pow_mem_frobeniusPowerSubalgebra k QB'.baseIdeal (p ^ e) (algebraMap B B' x)⟩ := by
    intro x
    apply Subtype.ext
    simp only [ι, coe_powerSubringMap, map_pow, quotientMap_mk]
  let qm : B ⧸ QB.baseIdeal ^ m →ₐ[k] B' ⧸ QB'.baseIdeal ^ m :=
    Ideal.quotientMapₐ _ (IsScalarTower.toAlgHom k B B') (Ideal.map_le_iff_le_comap.mp hIm)
  have hqm : ∀ y : B, qm (Ideal.Quotient.mk _ y) = Ideal.Quotient.mk _ (algebraMap B B' y) := fun y => rfl
  have hκι : ∀ c, κ'' (ι c) = Ideal.Quotient.mk _ (algebraMap B B' (quotientLift _ (κ' c))) := by
    have hcomp : κ''.comp ι = qm.comp κ' := by
      apply powerSubring_algHom_ext
      intro x
      rw [AlgHom.comp_apply, AlgHom.comp_apply, hιgen, hκ'', hκ, hqm]
      simp only [map_pow]
    intro c
    calc κ'' (ι c) = qm (κ' c) := congrArg (fun F => F c) hcomp
      _ = qm (Ideal.Quotient.mk _ (quotientLift _ (κ' c))) := by rw [quotient_mk_lift]
      _ = _ := rfl
  have hval : ∀ c : powerSubalgebra k QB.baseIdeal (p ^ e),
      (c : B ⧸ QB.baseIdeal) = Ideal.Quotient.mk _ (σV c) := by
    have hle : QB.baseIdeal ^ m ≤ QB.baseIdeal := Ideal.pow_le_self (by omega)
    have hcomp : (powerSubalgebra k QB.baseIdeal (p ^ e)).val = (Ideal.Quotient.factorₐ k hle).comp κ' := by
      apply powerSubring_algHom_ext
      intro x
      rw [AlgHom.comp_apply, hκ, Subalgebra.coe_val, Ideal.Quotient.factorₐ_apply_mk, map_pow]
    intro c
    have h3 := congrArg (fun F => F c) hcomp
    simp only [Subalgebra.coe_val, AlgHom.comp_apply] at h3
    rw [h3, ← hσ c]
    rfl
  have hf' : (f : B ⧸ QB.baseIdeal) = Ideal.Quotient.mk _ s := hval f
  have hfu : IsUnit (ι f) := isUnit_powerSubringMap (s := s) (I := QB.baseIdeal) (I' := QB'.baseIdeal)
    (hI' := hI') (q := p ^ e) (f := f) (hf := hf') hq
  have hsurj := powerSubringMap_surjective_up_to_powers (s := s) (I := QB.baseIdeal) (I' := QB'.baseIdeal)
    (hI' := hI') (q := p ^ e) (f := f) (hf := hf')
  have hinjι := powerSubringMap_injective (k := k) (s := s) (I := QB.baseIdeal) (I' := QB'.baseIdeal)
    (hI' := hI') (q := p ^ e) hf
  have hM := fractionMap_mem_gradedPiece (s := s) (QB := QB) (QB' := QB') (Φ := Φ) (hΦ := hΦ)
  have hspan := exists_gradedPiece_preimage_up_to_power (s := s) (QB := QB) (QB' := QB') (Φ := Φ) (hΦ := hΦ)
  have hinj : ∀ ν, ∀ x ∈ QB.piece ν, fractionMap s x ∈ QB'.baseIdeal ^ m • QB'.piece ν →
      ∃ n : ℕ, s ^ n • x ∈ QB.baseIdeal ^ m • QB.piece ν := fun ν x _ h =>
    exists_pow_smul_mem_of_fractionMap_mem (s := s) (QB := QB) (QB' := QB') (Φ := Φ) (hΦ := hΦ) m hI' ν x h
  letI : Algebra (powerSubalgebra k QB.baseIdeal (p ^ e)) (powerSubalgebra k QB'.baseIdeal (p ^ e)) :=
    ι.toRingHom.toAlgebra
  haveI : IsLocalization.Away f (powerSubalgebra k QB'.baseIdeal (p ^ e)) :=
    isLocalizationAway_of_surjective_up_to_powers ι.toRingHom f hfu hsurj hinjι
  let g : powerSubalgebra k QB.baseIdeal (p ^ e) →+* B' := (algebraMap B B').comp σV.toRingHom
  have hg : IsUnit (g f) := IsLocalization.Away.algebraMap_isUnit s
  let σ0 : powerSubalgebra k QB'.baseIdeal (p ^ e) →+* B' := IsLocalization.Away.lift f hg
  have hσ0 : ∀ c, σ0 (ι c) = algebraMap B B' (σV c) := fun c =>
    (IsLocalization.lift_eq (M := Submonoid.powers f) _ c : _)
  let σV' : powerSubalgebra k QB'.baseIdeal (p ^ e) →ₐ[k] B' := AlgHom.mk σ0 (fun r => by
    show σ0 (algebraMap k _ r) = _
    rw [← AlgHom.commutes ι r, hσ0, AlgHom.commutes, ← IsScalarTower.algebraMap_apply])
  have hσκ : ∀ c, Ideal.Quotient.mk (QB'.baseIdeal ^ m) (σV' c) = κ'' c := by
    have hcomp : (Ideal.Quotient.mk (QB'.baseIdeal ^ m)).comp σ0 = κ''.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f)
      ext c
      show Ideal.Quotient.mk _ (σ0 (ι c)) = κ'' (ι c)
      rw [hσ0, hκι, Ideal.Quotient.eq, ← map_sub]
      apply hIm
      apply Ideal.mem_map_of_mem
      rw [← Ideal.Quotient.eq, quotient_mk_lift, hσ]
    intro c
    exact congrArg (fun F => F c) hcomp
  have hετ : ∀ i, ι (τ i) = ⟨_, pow_mem_frobeniusPowerSubalgebra k QB'.baseIdeal (p ^ e) (algebraMap B B' (t i))⟩ := by
    intro i
    rw [hτ i]
    exact hιgen (t i)
  refine ⟨ι, κ'', σV', fractionMap s, ?_, fractionMap_comp_algebraMap s, ?_, ?_, hκ'', hσ0, hσκ, ?_, ?_, hετ⟩
  · intro x
    rw [hιgen]
    exact (map_pow _ _ _).symm
  · exact isJetOf_localization (s := s) (QB := QB) (QB' := QB') (q := p ^ e) (m := m) (κ := κ') (κ'' := κ'')
      (io := ι) (hκ := hκι) (hIm := hIm) (hM := hM) f (hσ f).symm hfu hsurj hspan hinj J w hJ
  · exact presented_localization (s := s) (QB := QB) (QB' := QB') (Φ := Φ) (hΦ := hΦ) J.degreeBound hpres
  · have hE1' : RingHom.Etale (MvPolynomial.aeval (R := k) τ).toRingHom := hE1
    show RingHom.Etale (MvPolynomial.aeval (R := k) fun i => ι (τ i)).toRingHom
    rw [← MvPolynomial.comp_aeval]
    exact RingHom.Etale.stableUnderComposition _ _ hE1' (powerSubringMap_etale (s := s) (I := QB.baseIdeal)
      (I' := QB'.baseIdeal) (hI' := hI') (q := p ^ e) (f := f) (hf := hf') hf hq)
  · have hcomp : (MvPolynomial.aeval fun i => Ideal.Quotient.mk QB'.baseIdeal (algebraMap B B' (t i))) =
        (quotientMap (k := k) QB.baseIdeal QB'.baseIdeal hI').comp
          (MvPolynomial.aeval fun i => Ideal.Quotient.mk QB.baseIdeal (t i)) := by
      rw [MvPolynomial.comp_aeval]
      simp only [quotientMap_mk]
    rw [hcomp]
    exact RingHom.Etale.stableUnderComposition _ _ hE2 (quotientMap_etale (s := s) (I := QB.baseIdeal)
      (I' := QB'.baseIdeal) (hI' := hI') hf)

end Desingularization.FunctorialResolution.GroupoidSmoothness.Rees
