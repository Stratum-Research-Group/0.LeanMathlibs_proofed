import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.ToricBoundary.ToricKrullDimension
namespace Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
universe u v w

section
variable (R : Type u) [CommRing R] {N : Type v} {H : Type w} [AddCommMonoid N] [AddCommGroup H]

noncomputable def monomials (N : Type v) [AddCommMonoid N] : Submonoid (AddMonoidAlgebra R N) :=
  MonoidHom.mrange (AddMonoidAlgebra.of R N)

theorem single_one_mem_monomials (a : N) : AddMonoidAlgebra.single a (1 : R) ∈ monomials R N :=
  ⟨Multiplicative.ofAdd a, rfl⟩

theorem isLocalization_mapDomain_of_injective (f : N →+ H) (hf : Function.Injective f) (hs : ∀ h : H, ∃ a b : N, h = f a - f b) :
    letI := (AddMonoidAlgebra.mapDomainRingHom R f).toAlgebra
    IsLocalization (monomials R N) (AddMonoidAlgebra R H) := by
  let _ := (AddMonoidAlgebra.mapDomainRingHom R f).toAlgebra
  have hmap : ∀ x : AddMonoidAlgebra R N, algebraMap (AddMonoidAlgebra R N) (AddMonoidAlgebra R H) x =
      AddMonoidAlgebra.mapDomain f x := fun x => rfl
  refine (isLocalization_iff _ _).2 ⟨?_, ?_, ?_⟩
  · rintro ⟨_, ⟨a, rfl⟩⟩
    rw [hmap]
    simp only [AddMonoidAlgebra.of_apply, AddMonoidAlgebra.mapDomain_single]
    refine ⟨⟨AddMonoidAlgebra.single (f (Multiplicative.toAdd a)) 1,
      AddMonoidAlgebra.single (-f (Multiplicative.toAdd a)) 1, ?_, ?_⟩, rfl⟩
    · rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, one_mul]; rfl
    · rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, one_mul]; rfl
  · intro x
    induction x using AddMonoidAlgebra.induction_linear with
    | zero => exact ⟨⟨0, 1⟩, by simp⟩
    | add x y hx hy =>
      obtain ⟨⟨a, s⟩, hs1⟩ := hx
      obtain ⟨⟨b, t⟩, ht1⟩ := hy
      refine ⟨⟨a * t + b * s, s * t⟩, ?_⟩
      simp only [Submonoid.coe_mul, map_mul, map_add] at hs1 ht1 ⊢
      rw [← hs1, ← ht1]
      ring
    | single h c =>
      obtain ⟨a, b, rfl⟩ := hs h
      refine ⟨⟨AddMonoidAlgebra.single a c, ⟨_, single_one_mem_monomials R b⟩⟩, ?_⟩
      simp only [hmap, AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      abel
  · intro x y hxy
    refine ⟨1, ?_⟩
    rw [hmap, hmap] at hxy
    rw [AddMonoidAlgebra.mapDomain_injective hf hxy]
end
end Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.ToricChart.ToricKrullDim
