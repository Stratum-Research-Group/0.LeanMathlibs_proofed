import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ConormalProjectivity
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras

universe u

namespace ProjectiveQuotientOfSpanSingleton

theorem projective_quotient_span_singleton_of_apply_eq_one {A P : Type u} [CommRing A] [AddCommGroup P] [Module A P]
    [Module.Projective A P] (s : P) (ψ : P →ₗ[A] A) (hψ : ψ s = 1) :
    Module.Projective A (P ⧸ Submodule.span A {s}) := by
  let f : P →ₗ[A] P := LinearMap.id - ψ.smulRight s
  have hf : Submodule.span A {s} ≤ LinearMap.ker f := by
    rw [Submodule.span_le, Set.singleton_subset_iff]
    simp [f, hψ]
  let t := (Submodule.span A {s}).liftQ f hf
  refine Module.Projective.of_split t (Submodule.span A {s}).mkQ ?_
  ext x
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, t, Submodule.liftQ_apply, LinearMap.id_apply, f,
    LinearMap.sub_apply, LinearMap.smulRight_apply]
  rw [Submodule.Quotient.eq, sub_sub_cancel_left]
  exact neg_mem (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self s))

theorem exists_apply_eq_one_of_forall_notMem_smul_top {A P : Type u} [CommRing A] [AddCommGroup P] [Module A P]
    [Module.Projective A P] (s : P) (hs : ∀ M : Ideal A, M.IsMaximal → s ∉ M • (⊤ : Submodule A P)) :
    ∃ ψ : P →ₗ[A] A, ψ s = 1 := by
  obtain ⟨σ, hσ⟩ := Module.projective_def'.mp (inferInstance : Module.Projective A P)
  let J : Ideal A := LinearMap.range (LinearMap.applyₗ (R := A) (M := P) (M₂ := A) s)
  by_cases hJ : J = ⊤
  · have h1 : (1 : A) ∈ J := hJ ▸ Submodule.mem_top
    obtain ⟨ψ, hψ⟩ := h1
    exact ⟨ψ, hψ⟩
  obtain ⟨M, hM, hJM⟩ := Ideal.exists_le_maximal J hJ
  exfalso
  apply hs M hM
  have hcoord : ∀ p : P, σ s p ∈ M := fun p =>
    hJM ⟨(Finsupp.lapply p).comp σ, rfl⟩
  have hss : Finsupp.linearCombination A id (σ s) = s := by
    simpa using congrArg (fun g => g s) hσ
  rw [← hss, Finsupp.linearCombination_apply, Finsupp.sum]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem_smul (hcoord p) Submodule.mem_top

theorem mem_comap_sq_of_toCotangent_mem_smul_top {R : Type u} [CommRing R] (I : Ideal R) (M : Ideal (R ⧸ I)) (y : I)
    (hy : I.toCotangent y ∈ M • (⊤ : Submodule (R ⧸ I) I.Cotangent)) :
    (y : R) ∈ (M.comap (Ideal.Quotient.mk I)) ^ 2 := by
  set Q := M.comap (Ideal.Quotient.mk I) with hQ
  have hIQ : I ≤ Q := fun x hx => by
    simp [Q, Ideal.Quotient.eq_zero_iff_mem.mpr hx, M.zero_mem]
  have hI2 : I ^ 2 ≤ Q ^ 2 := Ideal.pow_right_mono hIQ 2
  let N : Submodule R I.Cotangent :=
    Submodule.map I.toCotangent (Submodule.comap I.subtype (Q ^ 2 : Submodule R R))
  have hN : ∀ x ∈ M • (⊤ : Submodule (R ⧸ I) I.Cotangent), x ∈ N := by
    intro x hx
    refine Submodule.smul_induction_on hx ?_ ?_
    · intro a ha n _
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨z, rfl⟩ := I.toCotangent_surjective n
      refine ⟨r • z, ?_, ?_⟩
      · change ((r • z : I) : R) ∈ Q ^ 2
        rw [Submodule.coe_smul, smul_eq_mul, pow_two]
        exact Ideal.mul_mem_mul (show r ∈ Q from ha) (hIQ z.2)
      · rw [map_smul, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
    · intro a b ha hb
      exact N.add_mem ha hb
  obtain ⟨z, hz, hzy⟩ := hN _ hy
  rw [Ideal.toCotangent_eq] at hzy
  have h := Ideal.sub_mem _ (hz : (z : R) ∈ Q ^ 2) (hI2 hzy)
  simpa using h

end ProjectiveQuotientOfSpanSingleton

end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras
