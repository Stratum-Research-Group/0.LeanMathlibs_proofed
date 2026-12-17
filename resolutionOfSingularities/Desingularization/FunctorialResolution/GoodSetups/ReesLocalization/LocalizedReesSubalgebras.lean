import Desingularization.FunctorialResolution.GoodSetups.Definitions
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.HomogeneousGenerators
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.JetsUnderLocalization
namespace Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.LocalizedReesSubalgebras
universe u

section

section

variable {B KB B' KB' : Type u} [CommRing B] [CommRing KB] [Algebra B KB] [CommRing B'] [CommRing KB']
  [Algebra B' KB'] [Algebra B B'] (s : B) [IsLocalization.Away s B']
  (φ : KB →+* KB') (hφ : φ.comp (algebraMap B KB) = (algebraMap B' KB').comp (algebraMap B B'))
  (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) (QB' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B' KB')

include hφ in
lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_smul_eq_mul (b : B) (x : KB) : φ (b • x) = algebraMap B' KB' (algebraMap B B' b) * φ x := by
  rw [Algebra.smul_def, map_mul, ← RingHom.comp_apply φ, hφ, RingHom.comp_apply]

def _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.localizedGradedPiece (ν : ℕ × ℕ) : Submodule B' KB' where
  carrier := {y | ∃ n : ℕ, ∃ x ∈ QB.piece ν, algebraMap B' KB' (algebraMap B B' s) ^ n * y = φ x}
  zero_mem' := ⟨0, 0, Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro y1 y2 ⟨n1, x1, hx1, h1⟩ ⟨n2, x2, hx2, h2⟩
    refine ⟨n1 + n2, s ^ n2 • x1 + s ^ n1 • x2,
      Submodule.add_mem _ (Submodule.smul_mem _ _ hx1) (Submodule.smul_mem _ _ hx2), ?_⟩
    rw [map_add, _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_smul_eq_mul φ hφ, _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_smul_eq_mul φ hφ, ← h1, ← h2]
    simp only [map_pow]; ring
  smul_mem' := by
    rintro b' y ⟨n, x, hx, h⟩
    obtain ⟨⟨a, ⟨_, j, rfl⟩⟩, hb⟩ := IsLocalization.surj (Submonoid.powers s) b'
    simp only at hb
    refine ⟨n + j, a • x, Submodule.smul_mem _ _ hx, ?_⟩
    rw [Algebra.smul_def, _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_smul_eq_mul φ hφ, ← h, ← hb]
    simp only [map_mul, map_pow]; ring

lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.mul_mem_localizedGradedPiece {μ₁ μ₂ : ℕ × ℕ} {y₁ y₂ : KB'} (h₁ : y₁ ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.localizedGradedPiece s φ hφ QB μ₁) (h₂ : y₂ ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.localizedGradedPiece s φ hφ QB μ₂) :
    y₁ * y₂ ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.localizedGradedPiece s φ hφ QB (μ₁ + μ₂) := by
  obtain ⟨n1, x1, hx1, e1⟩ := h₁
  obtain ⟨n2, x2, hx2, e2⟩ := h₂
  refine ⟨n1 + n2, x1 * x2, QB.mul_mem_piece _ _ _ _ hx1 hx2, ?_⟩
  rw [map_mul, ← e1, ← e2]; ring

lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.one_mem_localizedGradedPiece : (1 : KB') ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.localizedGradedPiece s φ hφ QB 0 := ⟨0, 1, QB.one_mem_piece, by simp⟩

def _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.localizedReesSubalgebra : Subalgebra B' (AddMonoidAlgebra KB' (ℕ × ℕ)) where
  carrier := {F | ∀ ν, F.coeff ν ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.localizedGradedPiece s φ hφ QB ν}
  mul_mem' := by
    classical
    intro F G hF hG ν
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    refine Submodule.sum_mem _ (fun a _ => Submodule.sum_mem _ (fun b _ => ?_))
    split_ifs with h
    · rw [← h]; exact _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.mul_mem_localizedGradedPiece s φ hφ QB (hF a) (hG b)
    · exact Submodule.zero_mem _
  one_mem' := by
    intro ν
    show (AddMonoidAlgebra.single (0 : ℕ × ℕ) (1 : KB')).coeff ν ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.localizedGradedPiece s φ hφ QB ν
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [← h]; exact _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.one_mem_localizedGradedPiece s φ hφ QB
    · exact Submodule.zero_mem _
  add_mem' := by
    intro F G hF hG ν
    rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
    exact Submodule.add_mem _ (hF ν) (hG ν)
  zero_mem' := fun ν => by
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; exact Submodule.zero_mem _
  algebraMap_mem' := by
    intro r ν
    show (AddMonoidAlgebra.single (0 : ℕ × ℕ) (algebraMap B' KB' r)).coeff ν ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.localizedGradedPiece s φ hφ QB ν
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [← h, Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ r (_root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.one_mem_localizedGradedPiece s φ hφ QB)
    · exact Submodule.zero_mem _

lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.one_tmul_algebraMap_eq (b : B) (hz : algebraMap B (AddMonoidAlgebra KB (ℕ × ℕ)) b ∈ QB.bigradedAlgebra) :
    (1 : B') ⊗ₜ[B] (⟨algebraMap B _ b, hz⟩ : QB.bigradedAlgebra) =
      algebraMap B' (TensorProduct B B' QB.bigradedAlgebra) (algebraMap B B' b) := by
  have e1 : (⟨algebraMap B _ b, hz⟩ : QB.bigradedAlgebra) = b • (1 : QB.bigradedAlgebra) := by
    rw [← Algebra.algebraMap_eq_smul_one]; rfl
  rw [e1, ← TensorProduct.smul_tmul, Algebra.TensorProduct.algebraMap_apply,
    Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one, ← Algebra.algebraMap_eq_smul_one]

variable (Φ : TensorProduct B B' QB.bigradedAlgebra ≃ₐ[B'] QB'.bigradedAlgebra)
  (hΦ : ∀ (ν : ℕ × ℕ) (x : KB) (hx : x ∈ QB.piece ν) (b : B'),
    ((Φ (b ⊗ₜ QB.generator hx) : QB'.bigradedAlgebra) : AddMonoidAlgebra KB' (ℕ × ℕ)) =
      AddMonoidAlgebra.single ν (algebraMap B' KB' b * φ x))

include hΦ in
lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_mem_of_mem (ν : ℕ × ℕ) (x : KB) (hx : x ∈ QB.piece ν) : φ x ∈ QB'.piece ν := by
  have h := _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.coeff_mem_gradedPiece QB' (Φ (1 ⊗ₜ QB.generator hx)).2 ν
  rw [hΦ, map_one, one_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at h
  exact h

include hΦ in
lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.one_tmul_mem_localizedReesSubalgebra (z : QB.bigradedAlgebra) : (Φ (1 ⊗ₜ z) : AddMonoidAlgebra KB' (ℕ × ℕ)) ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.localizedReesSubalgebra s φ hφ QB := by
  obtain ⟨z, hz0⟩ := z
  have hz' : z ∈ Algebra.adjoin B {f | ∃ (ν : ℕ × ℕ) (x : KB), x ∈ QB.piece ν ∧ f = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x} := hz0
  induction hz' using Algebra.adjoin_induction with
  | mem y hy =>
    obtain ⟨ν, x, hx, rfl⟩ := hy
    have e : (⟨_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x, hz0⟩ : QB.bigradedAlgebra) = QB.generator hx := rfl
    rw [e, hΦ, map_one, one_mul]
    intro μ
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs with h
    · rw [← h]; exact ⟨0, x, hx, by simp⟩
    · exact Submodule.zero_mem _
  | algebraMap b =>
    rw [_root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.one_tmul_algebraMap_eq QB b hz0, AlgEquiv.commutes, Subalgebra.coe_algebraMap]
    exact Subalgebra.algebraMap_mem _ _
  | add y z hy hz ihy ihz =>
    have e : (1 : B') ⊗ₜ[B] (⟨y + z, hz0⟩ : QB.bigradedAlgebra) = 1 ⊗ₜ ⟨y, hy⟩ + 1 ⊗ₜ ⟨z, hz⟩ := by
      rw [← TensorProduct.tmul_add]; rfl
    rw [e, map_add, Subalgebra.coe_add]; exact Subalgebra.add_mem _ (ihy hy) (ihz hz)
  | mul y z hy hz ihy ihz =>
    have e : (1 : B') ⊗ₜ[B] (⟨y * z, hz0⟩ : QB.bigradedAlgebra) = (1 ⊗ₜ ⟨y, hy⟩) * (1 ⊗ₜ ⟨z, hz⟩) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl
    rw [e, map_mul, Subalgebra.coe_mul]; exact Subalgebra.mul_mem _ (ihy hy) (ihz hz)

include hΦ in
lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.tensor_mem_localizedReesSubalgebra (t : TensorProduct B B' QB.bigradedAlgebra) :
    (Φ t : AddMonoidAlgebra KB' (ℕ × ℕ)) ∈ _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.localizedReesSubalgebra s φ hφ QB := by
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, ZeroMemClass.coe_zero]; exact Subalgebra.zero_mem _
  | tmul b' z =>
    have e : b' ⊗ₜ[B] z = b' • ((1 : B') ⊗ₜ[B] z) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [e, map_smul, Subalgebra.coe_smul]
    exact Subalgebra.smul_mem _ (_root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.one_tmul_mem_localizedReesSubalgebra s φ hφ QB QB' Φ hΦ z) b'
  | add x y hx hy => rw [map_add, Subalgebra.coe_add]; exact Subalgebra.add_mem _ hx hy

include hφ hΦ in
lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.exists_pow_mul_eq_map_of_mem (ν : ℕ × ℕ) (x' : KB') (hx' : x' ∈ QB'.piece ν) : ∃ n : ℕ, ∃ x ∈ QB.piece ν,
    algebraMap B' KB' (algebraMap B B' s) ^ n * x' = φ x := by
  obtain ⟨t, ht⟩ := Φ.surjective (QB'.generator hx')
  have h := _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.tensor_mem_localizedReesSubalgebra s φ hφ QB QB' Φ hΦ t ν
  rw [ht] at h
  have e : ((QB'.generator hx' : QB'.bigradedAlgebra) : AddMonoidAlgebra KB' (ℕ × ℕ)).coeff ν = x' := by
    show (AddMonoidAlgebra.single ν x').coeff ν = x'
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
  rw [e] at h; exact h

include hΦ in
lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.exists_pow_smul_eq_zero_of_map_eq_zero (ν : ℕ × ℕ) (x : KB) (hx : x ∈ QB.piece ν) (h : φ x = 0) : ∃ n : ℕ, s ^ n • x = 0 := by
  have h1 : Φ ((1 : B') ⊗ₜ[B] QB.generator hx) = 0 := by
    apply Subtype.ext
    rw [hΦ, h, mul_zero]; simp
  have h2 : (1 : B') ⊗ₜ[B] QB.generator hx = 0 := by
    rw [← map_zero Φ] at h1; exact Φ.injective h1
  have hloc : IsLocalizedModule (Submonoid.powers s) (TensorProduct.mk B B' QB.bigradedAlgebra 1) :=
    (isLocalizedModule_iff_isBaseChange (S := Submonoid.powers s) (A := B')
      (f := TensorProduct.mk B B' QB.bigradedAlgebra 1)).2 (TensorProduct.isBaseChange _ _ _)
  have h3 : TensorProduct.mk B B' QB.bigradedAlgebra 1 (QB.generator hx) = TensorProduct.mk B B' QB.bigradedAlgebra 1 0 := by
    rw [map_zero]; exact h2
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := Submonoid.powers s) h3
  obtain ⟨n, hn⟩ := c.2
  refine ⟨n, ?_⟩
  have h4 := congrArg (fun z : QB.bigradedAlgebra => (z : AddMonoidAlgebra KB (ℕ × ℕ)).coeff ν) hc
  simp only [smul_zero, ZeroMemClass.coe_zero, Subalgebra.coe_smul, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData.generator, _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial] at h4
  rw [Submonoid.smul_def, ← hn] at h4
  simpa [AddMonoidAlgebra.coeff_single] using h4

include hΦ hφ in
lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.exists_pow_smul_mem_of_map_mem (m : ℕ) (hI' : QB'.baseIdeal = QB.baseIdeal.map (algebraMap B B')) (ν : ℕ × ℕ) (x : KB) (hxM : x ∈ QB.piece ν)
    (h : φ x ∈ QB'.baseIdeal ^ m • QB'.piece ν) : ∃ n : ℕ, s ^ n • x ∈ QB.baseIdeal ^ m • QB.piece ν := by
  have P : ∀ y ∈ QB'.baseIdeal ^ m • QB'.piece ν, ∃ n : ℕ, ∃ z ∈ QB.baseIdeal ^ m • QB.piece ν,
      algebraMap B' KB' (algebraMap B B' s) ^ n * y = φ z := by
    intro y hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro a ha y hy
      rw [hI', ← Ideal.map_pow] at ha
      obtain ⟨⟨i, ⟨_, j, rfl⟩⟩, hi⟩ :=
        (IsLocalization.mem_map_algebraMap_iff (Submonoid.powers s) B').1 ha
      simp only at hi
      obtain ⟨n, x, hx, e⟩ := _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.exists_pow_mul_eq_map_of_mem s φ hφ QB QB' Φ hΦ ν y hy
      refine ⟨j + n, (i : B) • x, Submodule.smul_mem_smul i.2 hx, ?_⟩
      rw [Algebra.smul_def, _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_smul_eq_mul φ hφ, ← e, ← hi]
      simp only [map_mul, map_pow]; ring
    · rintro y1 y2 ⟨n1, z1, hz1, h1⟩ ⟨n2, z2, hz2, h2⟩
      refine ⟨n1 + n2, s ^ n2 • z1 + s ^ n1 • z2,
        add_mem (Submodule.smul_mem _ _ hz1) (Submodule.smul_mem _ _ hz2), ?_⟩
      rw [map_add, _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_smul_eq_mul φ hφ, _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_smul_eq_mul φ hφ, ← h1, ← h2]
      simp only [map_pow]; ring
  obtain ⟨n, z, hz, hn⟩ := P _ h
  have h0 : φ (s ^ n • x - z) = 0 := by
    rw [map_sub, _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_smul_eq_mul φ hφ, map_pow, map_pow, hn, sub_self]
  have hmem : s ^ n • x - z ∈ QB.piece ν :=
    Submodule.sub_mem _ (Submodule.smul_mem _ _ hxM) (Submodule.smul_le_right hz)
  obtain ⟨k0, hk⟩ := _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.exists_pow_smul_eq_zero_of_map_eq_zero s φ QB QB' Φ hΦ ν _ hmem h0
  refine ⟨k0 + n, ?_⟩
  have : s ^ (k0 + n) • x = s ^ k0 • z := by
    rw [smul_sub, sub_eq_zero] at hk; rw [pow_add, mul_smul]; exact hk
  rw [this]; exact Submodule.smul_mem _ _ hz

end

end

end Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.LocalizedReesSubalgebras
