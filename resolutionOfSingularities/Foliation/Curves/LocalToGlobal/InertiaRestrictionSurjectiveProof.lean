import Foliation.Curves.LocalToGlobal.HenselInertiaFacts

universe u

namespace Foliation.Curves.LocalToGlobal

open scoped Pointwise

section Act

variable {P F N : Type*} [CommRing P] [Field F] [Field N] [Algebra P F] [Algebra F N] [Algebra P N]
  [IsScalarTower P F N]

@[instance_reducible]
noncomputable def galoisActionIntegralClosure : MulSemiringAction (N ≃ₐ[F] N) (integralClosure P N) where
  smul g b := ⟨g b, by
    have hb : IsIntegral P (b : N) := b.2
    exact hb.map ((g : N →ₐ[F] N).restrictScalars P)⟩
  one_smul b := Subtype.ext rfl
  mul_smul g h b := Subtype.ext rfl
  smul_zero g := Subtype.ext (map_zero g)
  smul_add g a b := Subtype.ext (map_add g _ _)
  smul_one g := Subtype.ext (map_one g)
  smul_mul g a b := Subtype.ext (map_mul g _ _)

end Act

theorem inertiaRestrictionSurjective : InertiaRestrictionSurjective.{u} := by
  intro P F N _ _ _ _ _ _ _ _ _ _ _ _ F1 _ NN _ τ hτ
  classical
  letI : MulSemiringAction (N ≃ₐ[F] N) (integralClosure P N) := galoisActionIntegralClosure
  have hsmul : ∀ (g : N ≃ₐ[F] N) (b : integralClosure P N), ((g • b : integralClosure P N) : N) = g b :=
    fun _ _ => rfl
  let H : Subgroup (N ≃ₐ[F] N) := F1.fixingSubgroup
  let A1 := FixedPoints.subalgebra ℤ (integralClosure P N) H
  have hres : ∀ (g : N ≃ₐ[F] N) (x : F1), g (x : N) = ((g.restrictNormal F1 x : F1) : N) :=
    fun g x => (AlgEquiv.restrictNormal_commutes g F1 x).symm
  have hmemF1 : ∀ (g : N ≃ₐ[F] N) (x : N), x ∈ F1 → g x ∈ F1 := fun g x hx => by
    rw [hres g ⟨x, hx⟩]; exact (g.restrictNormal F1 ⟨x, hx⟩).2
  have hH : ∀ h ∈ H, ∀ x ∈ F1, h x = x := fun h hh x hx =>
    (IntermediateField.mem_fixingSubgroup_iff F1 h).1 hh x hx

  let Res : (N ≃ₐ[F] N) → Prop := fun g => ∀ x : F1, g (x : N) = ((τ x : F1) : N)
  have key : ∀ g, Res g → ∀ b : integralClosure P N, (b : N) ∈ F1 → g • b - b ∈ NN := by
    intro g hg b hb
    refine hτ b (g • b) hb (by rw [hsmul, hg ⟨b, hb⟩]; exact (τ ⟨b, hb⟩).2) fun hx => ?_
    rw [hsmul]; exact hg ⟨b, hx⟩
  have hA1 : ∀ a : A1, ((a : integralClosure P N) : N) ∈ F1 := by
    intro a
    rw [← IsGalois.fixedField_fixingSubgroup F1, IntermediateField.mem_fixedField_iff]
    intro h hh
    exact congrArg Subtype.val (a.2 ⟨h, hh⟩)
  haveI : SMulCommClass H A1 (integralClosure P N) := ⟨fun g a b => by
    change g • ((a : integralClosure P N) * b) = (a : integralClosure P N) * (g • b)
    rw [smul_mul', a.2 g]⟩
  haveI : Algebra.IsInvariant A1 (integralClosure P N) H := ⟨fun b hb => ⟨⟨b, hb⟩, rfl⟩⟩

  obtain ⟨σ0, hσ0⟩ := AlgEquiv.restrictNormalHom_surjective (F := F) (K₁ := F1) (E := N) τ
  have hσ0R : Res σ0 := fun x => by
    rw [hres, ← hσ0]; rfl

  have hunder : (σ0 • NN).under A1 = NN.under A1 := by
    ext a
    simp only [Ideal.mem_comap]
    change (a : integralClosure P N) ∈ σ0 • NN ↔ (a : integralClosure P N) ∈ NN
    rw [Ideal.mem_pointwise_smul_iff_inv_smul_mem]
    set x := σ0⁻¹ • (a : integralClosure P N)
    have hx : (x : N) ∈ F1 := by rw [hsmul]; exact hmemF1 _ _ (hA1 a)
    have h1 := key σ0 hσ0R x hx
    rw [smul_inv_smul] at h1
    constructor
    · intro h; simpa using NN.add_mem h1 h
    · intro h; simpa using NN.sub_mem h h1
  haveI : (σ0 • NN).IsPrime := Ideal.map_isPrime_of_equiv (MulSemiringAction.toRingEquiv _ _ σ0)
  obtain ⟨h, hh⟩ := Algebra.IsInvariant.exists_smul_of_under_eq A1 (integralClosure P N) H
    (σ0 • NN) NN hunder
  let σ1 : N ≃ₐ[F] N := (h : N ≃ₐ[F] N) * σ0
  have hσ1NN : σ1 • NN = NN := by
    rw [mul_smul]; exact hh.symm
  have hσ1R : Res σ1 := fun x => by
    show (h : N ≃ₐ[F] N) (σ0 x) = _
    rw [hσ0R x]; exact hH _ h.2 _ (τ x).2

  let e : integralClosure P N ≃+* integralClosure P N := MulSemiringAction.toRingEquiv _ _ σ1
  have he : NN = NN.map (e : integralClosure P N →+* integralClosure P N) := hσ1NN.symm
  let f : (integralClosure P N ⧸ NN) ≃ₐ[A1 ⧸ NN.under A1] (integralClosure P N ⧸ NN) :=
    AlgEquiv.ofRingEquiv (f := Ideal.quotientEquiv NN NN e he) (fun x => by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      show Ideal.Quotient.mk NN (σ1 • (a : integralClosure P N)) = Ideal.Quotient.mk NN (a : integralClosure P N)
      rw [Ideal.Quotient.eq]
      exact key σ1 hσ1R _ (hA1 a))
  obtain ⟨ρ, hρ⟩ := Ideal.Quotient.stabilizerHom_surjective H (NN.under A1) NN f
  have hρb : ∀ b : integralClosure P N, σ1 • b - ((ρ : H) : N ≃ₐ[F] N) • b ∈ NN := by
    intro b
    have := congrArg (fun φ => φ (Ideal.Quotient.mk NN b)) hρ
    simp only [Ideal.Quotient.stabilizerHom_apply] at this
    rw [← Ideal.Quotient.eq]
    exact this.symm
  have h2 : ((ρ : H) : N ≃ₐ[F] N) • NN = NN := ρ.2
  have hinv : ∀ z, z ∈ NN → (((ρ : H) : N ≃ₐ[F] N))⁻¹ • z ∈ NN := fun z hz => by
    have : z ∈ ((ρ : H) : N ≃ₐ[F] N) • NN := by rw [h2]; exact hz
    exact Ideal.mem_pointwise_smul_iff_inv_smul_mem.1 this

  refine ⟨((ρ : H) : N ≃ₐ[F] N)⁻¹ * σ1, ?_, ?_⟩
  · ext x
    rw [← hres]
    show ((ρ : H) : N ≃ₐ[F] N)⁻¹ (σ1 x) = _
    rw [hσ1R x]
    exact hH _ (H.inv_mem (ρ : H).2) _ (τ x).2
  · intro x y hy
    have hy' : y = (((ρ : H) : N ≃ₐ[F] N)⁻¹ * σ1) • x := Subtype.ext hy
    have hz : (((ρ : H) : N ≃ₐ[F] N))⁻¹ • (σ1 • x - ((ρ : H) : N ≃ₐ[F] N) • x) ∈ NN :=
      hinv _ (hρb x)
    rw [hy', mul_smul]
    simpa [smul_sub] using hz

end Foliation.Curves.LocalToGlobal
