import Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.LocalizedReesSubalgebras
import Desingularization.FunctorialResolution.GroupoidSmoothness.JetPresentation.BigradedDataAndJets
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.FrobeniusTruncationAndPresentation
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetValues
import Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.JetsUnderLocalization
namespace Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.Presentations
universe u

section

section

variable {B KB B' KB' : Type u} [CommRing B] [CommRing KB] [Algebra B KB] [CommRing B'] [CommRing KB']
  [Algebra B' KB'] [Algebra B B'] (s : B) [IsLocalization.Away s B']
  (φ : KB →+* KB') (hφ : φ.comp (algebraMap B KB) = (algebraMap B' KB').comp (algebraMap B B'))
  (QB : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B KB) (QB' : _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.BigradedData B' KB')
  (Φ : TensorProduct B B' QB.bigradedAlgebra ≃ₐ[B'] QB'.bigradedAlgebra)
  (hΦ : ∀ (ν : ℕ × ℕ) (x : KB) (hx : x ∈ QB.piece ν) (b : B'),
    ((Φ (b ⊗ₜ QB.generator hx) : QB'.bigradedAlgebra) : AddMonoidAlgebra KB' (ℕ × ℕ)) =
      AddMonoidAlgebra.single ν (algebraMap B' KB' b * φ x))

include s hφ hΦ in
lemma _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.presented_localization (n₁ : ℕ) (hP : QB.IsPresentedInDegree n₁) : QB'.IsPresentedInDegree n₁ := by
  have hM := _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_mem_of_mem φ QB QB' Φ hΦ
  have hspan := _root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.exists_pow_mul_eq_map_of_mem s φ hφ QB QB' Φ hΦ
  have part1 : Algebra.adjoin B' {f | ∃ (ν : ℕ × ℕ) (x : KB'), x ∈ QB'.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧
      f = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x} = QB'.bigradedAlgebra := by
    apply le_antisymm
    · exact Algebra.adjoin_le (by rintro _ ⟨ν, x, hx, -, rfl⟩; exact QB'.bigradedMonomial_mem hx)
    · have H : ∀ y ∈ Algebra.adjoin B {f | ∃ (ν : ℕ × ℕ) (x : KB), x ∈ QB.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧
          f = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x}, ∀ h : y ∈ QB.bigradedAlgebra, ((Φ (1 ⊗ₜ ⟨y, h⟩) : QB'.bigradedAlgebra) : AddMonoidAlgebra (KB') (ℕ × ℕ)) ∈
          Algebra.adjoin B' {f | ∃ (ν : ℕ × ℕ) (x : KB'), x ∈ QB'.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧
            f = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x} := by
        intro y hy
        induction hy using Algebra.adjoin_induction with
        | mem y hy0 =>
          obtain ⟨ν, x, hx, hlow, rfl⟩ := hy0
          intro h
          have e : (⟨_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x, h⟩ : QB.bigradedAlgebra) = QB.generator hx := rfl
          rw [e, hΦ, map_one, one_mul]
          exact Algebra.subset_adjoin ⟨ν, φ x, hM ν x hx, hlow, rfl⟩
        | algebraMap b =>
          intro h
          rw [_root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.one_tmul_algebraMap_eq, AlgEquiv.commutes, Subalgebra.coe_algebraMap]
          exact Subalgebra.algebraMap_mem _ _
        | add y z hy hz ihy ihz =>
          intro h
          have hy1 : y ∈ QB.bigradedAlgebra := hP.1 ▸ hy
          have hz1 : z ∈ QB.bigradedAlgebra := hP.1 ▸ hz
          have e : (1 : B') ⊗ₜ[B] (⟨y + z, h⟩ : QB.bigradedAlgebra) = 1 ⊗ₜ ⟨y, hy1⟩ + 1 ⊗ₜ ⟨z, hz1⟩ := by
            rw [← TensorProduct.tmul_add]; rfl
          rw [e, map_add, Subalgebra.coe_add]; exact Subalgebra.add_mem _ (ihy hy1) (ihz hz1)
        | mul y z hy hz ihy ihz =>
          intro h
          have hy1 : y ∈ QB.bigradedAlgebra := hP.1 ▸ hy
          have hz1 : z ∈ QB.bigradedAlgebra := hP.1 ▸ hz
          have e : (1 : B') ⊗ₜ[B] (⟨y * z, h⟩ : QB.bigradedAlgebra) = (1 ⊗ₜ ⟨y, hy1⟩) * (1 ⊗ₜ ⟨z, hz1⟩) := by
            rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]; rfl
          rw [e, map_mul, Subalgebra.coe_mul]; exact Subalgebra.mul_mem _ (ihy hy1) (ihz hz1)
      have Hall : ∀ t, ((Φ t : QB'.bigradedAlgebra) : AddMonoidAlgebra (KB') (ℕ × ℕ)) ∈ Algebra.adjoin B'
          {f | ∃ (ν : ℕ × ℕ) (x : KB'), x ∈ QB'.piece ν ∧ ν.1 + ν.2 ≤ n₁ ∧ f = _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.bigradedMonomial ν x} := by
        intro t
        induction t using TensorProduct.induction_on with
        | zero => rw [map_zero, ZeroMemClass.coe_zero]; exact Subalgebra.zero_mem _
        | tmul b' y =>
          have e : b' ⊗ₜ[B] y = b' • ((1 : B') ⊗ₜ[B] y) := by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
          rw [e, map_smul, Subalgebra.coe_smul]
          exact Subalgebra.smul_mem _ (H y.1 (by rw [hP.1]; exact y.2) y.2) b'
        | add x y hx hy => rw [map_add, Subalgebra.coe_add]; exact Subalgebra.add_mem _ hx hy
      intro z hz
      obtain ⟨t, ht⟩ := Φ.surjective ⟨z, hz⟩
      have := Hall t
      rw [ht] at this; exact this
  refine ⟨part1, ?_⟩
  intro Λ _ f' hone hmul
  have mem0 : ∀ b : B', algebraMap B' (KB') b ∈ QB'.piece 0 := fun b => by
    rw [Algebra.algebraMap_eq_smul_one]; exact Submodule.smul_mem _ b QB'.one_mem_piece
  let gν : ∀ ν : ℕ × ℕ, QB.piece ν →+ QB'.piece ν := fun ν =>
    { toFun := fun x => ⟨φ x, hM ν x x.2⟩
      map_zero' := Subtype.ext (by simp)
      map_add' := fun x y => Subtype.ext (by simp) }
  let f : ∀ ν : ℕ × ℕ, QB.piece ν →+ Λ := fun ν => (f' ν).comp (gν ν)
  have hone_f : f 0 ⟨1, QB.one_mem_piece⟩ = 1 := by
    show f' 0 ⟨φ 1, _⟩ = 1
    rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.gradedHom_congr f' rfl (map_one _) _ QB'.one_mem_piece]; exact hone
  have hmul_f : ∀ (ν ν' : ℕ × ℕ) (x : QB.piece ν) (y : QB.piece ν'), (ν + ν').1 + (ν + ν').2 ≤ n₁ →
      f (ν + ν') ⟨x * y, QB.mul_mem_piece ν ν' x y x.2 y.2⟩ = f ν x * f ν' y := by
    intro ν ν' x y hlow
    show f' (ν + ν') ⟨φ (x * y), _⟩ = f' ν ⟨φ x, _⟩ * f' ν' ⟨φ y, _⟩
    rw [← hmul ν ν' ⟨φ x, hM ν x x.2⟩ ⟨φ y, hM ν' y y.2⟩ hlow]
    exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.gradedHom_congr f' rfl (map_mul _ _ _) _ _
  obtain ⟨F, hF, -⟩ := hP.2 Λ f hone_f hmul_f
  let g : B' →+* Λ :=
    { toFun := fun b => f' 0 ⟨algebraMap B' (KB') b, mem0 b⟩
      map_one' := by
        show f' 0 ⟨algebraMap B' (KB') 1, _⟩ = 1
        rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.gradedHom_congr f' rfl (map_one _) _ QB'.one_mem_piece]; exact hone
      map_mul' := fun a b => by
        show f' 0 ⟨algebraMap B' (KB') (a * b), _⟩ = f' 0 ⟨_, mem0 a⟩ * f' 0 ⟨_, mem0 b⟩
        rw [← hmul 0 0 ⟨_, mem0 a⟩ ⟨_, mem0 b⟩ (by simp)]
        exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.gradedHom_congr f' (add_zero 0).symm (map_mul _ a b) _ _
      map_zero' := by
        show f' 0 ⟨algebraMap B' (KB') 0, _⟩ = 0
        rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.gradedHom_congr f' rfl (map_zero _) _ (QB'.piece 0).zero_mem]; exact (f' 0).map_zero
      map_add' := fun a b => by
        show f' 0 ⟨algebraMap B' (KB') (a + b), _⟩ = f' 0 ⟨_, mem0 a⟩ + f' 0 ⟨_, mem0 b⟩
        rw [← map_add (f' 0)]
        exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.gradedHom_congr f' rfl (map_add _ a b) _ _ }
  have compat : ∀ b : B, F (algebraMap B QB.bigradedAlgebra b) = g (algebraMap B B' b) := by
    intro b
    rw [_root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.algebraMap_eq_bigradedGenerator, hF 0 ⟨_, Submodule.smul_mem _ b QB.one_mem_piece⟩ (by simp)]
    show f' 0 ⟨φ (b • 1), _⟩ = f' 0 ⟨_, mem0 _⟩
    exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.gradedHom_congr f' rfl (by rw [_root_.Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.map_smul_eq_mul φ hφ, map_one, mul_one]) _ _
  let _ : Algebra B Λ := (g.comp (algebraMap B B')).toAlgebra
  let gA : B' →ₐ[B] Λ := { g with commutes' := fun b => rfl }
  let FA : QB.bigradedAlgebra →ₐ[B] Λ := { F with commutes' := fun b => compat b }
  let T := Algebra.TensorProduct.productMap gA FA
  let F' : QB'.bigradedAlgebra →+* Λ := T.toRingHom.comp Φ.symm.toAlgHom.toRingHom
  have hspec : ∀ (ν : ℕ × ℕ) (x : QB'.piece ν), ν.1 + ν.2 ≤ n₁ → F' (QB'.generator x.2) = f' ν x := by
    intro ν x hlow
    obtain ⟨n, y, hy, hn⟩ := hspan ν x x.2
    set u := IsLocalization.Away.invSelf (S := B') s with hu_def
    have hu : algebraMap B B' s * u = 1 := IsLocalization.Away.mul_invSelf (S := B') s
    have hx : algebraMap B' (KB') (u ^ n) * φ y = x := by
      rw [← hn, ← mul_assoc, map_pow, ← mul_pow, ← map_mul, mul_comm u, hu, map_one, one_pow, one_mul]
    have hΦx : Φ ((u ^ n) ⊗ₜ[B] QB.generator hy) = QB'.generator x.2 := by
      apply Subtype.ext
      rw [hΦ, hx]; rfl
    have e : F' (QB'.generator x.2) = T ((u ^ n) ⊗ₜ[B] QB.generator hy) := by
      show T (Φ.symm (QB'.generator x.2)) = _
      rw [← hΦx, AlgEquiv.symm_apply_apply]
    rw [e, Algebra.TensorProduct.productMap_apply_tmul]
    show g (u ^ n) * F (QB.generator hy) = f' ν x
    rw [hF ν ⟨y, hy⟩ hlow]
    show f' 0 ⟨_, mem0 (u ^ n)⟩ * f' ν ⟨φ y, _⟩ = f' ν x
    rw [← hmul 0 ν ⟨_, mem0 (u ^ n)⟩ ⟨φ y, hM ν y hy⟩ (by simpa using hlow)]
    exact _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.gradedHom_congr f' (zero_add ν) hx _ _
  exact ⟨F', hspec, fun F₂ hF₂ => _root_.Desingularization.FunctorialResolution.GroupoidSmoothness.Rees.JetsUnderLocalization.ringHom_ext_of_low_degree_generators QB' n₁ part1 F₂ F'
    (fun ν x hlow => (hF₂ ν x hlow).trans (hspec ν x hlow).symm)⟩

end

end

end Desingularization.FunctorialResolution.GoodSetups.ReesLocalization.Presentations
