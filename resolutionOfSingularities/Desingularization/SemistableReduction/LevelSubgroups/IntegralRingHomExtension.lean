import Desingularization.SemistableReduction.LevelSubgroups.SphericallyCompleteEmbeddings
universe u
namespace Desingularization.SemistableReduction.AnalyticFrames.AffinoidPresentation

theorem exists_ringHom_comp_eq_of_isIntegral {A B Ω : Type*} [CommRing A] [CommRing B] [Field Ω] [IsAlgClosed Ω]
    (φ : A →+* B) (hinj : Function.Injective φ) (hint : φ.IsIntegral) (f : A →+* Ω) :
    ∃ g : B →+* Ω, g.comp φ = f := by
  classical
  letI := φ.toAlgebra
  have : Algebra.IsIntegral A B := ⟨fun x => hint x⟩
  have : (RingHom.ker f).IsPrime := RingHom.ker_isPrime f
  obtain ⟨Q, -, hQ, hQp⟩ := Ideal.exists_ideal_over_prime_of_isIntegral (RingHom.ker f) (⊥ : Ideal B)
    (by
      intro a ha
      rw [Ideal.mem_comap, Ideal.mem_bot] at ha
      have : a = 0 := hinj (by rw [map_zero]; exact ha)
      rw [this]; exact (RingHom.ker f).zero_mem)
  have := hQ
  have hQp' : Q.comap φ = RingHom.ker f := hQp
  have : (Q.comap φ).IsPrime := Ideal.IsPrime.comap φ
  let φb : A ⧸ Q.comap φ →+* B ⧸ Q := Ideal.quotientMap Q φ le_rfl
  have hφb : Function.Injective φb := Ideal.quotientMap_injective
  have hφi : φb.IsIntegral := hint.quotient
  let fb : A ⧸ Q.comap φ →+* Ω := Ideal.Quotient.lift (Q.comap φ) f (fun a ha => by
    rw [hQp'] at ha; exact ha)
  have hfb : Function.Injective fb := by
    refine (injective_iff_map_eq_zero fb).2 fun z hz => ?_
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [Ideal.Quotient.eq_zero_iff_mem, hQp']
    exact hz
  letI : Algebra (A ⧸ Q.comap φ) (B ⧸ Q) := φb.toAlgebra
  letI : Algebra (A ⧸ Q.comap φ) Ω := fb.toAlgebra
  have : Module.IsTorsionFree (A ⧸ Q.comap φ) (B ⧸ Q) :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 hφb
  have : Module.IsTorsionFree (A ⧸ Q.comap φ) Ω :=
    (Module.isTorsionFree_iff_algebraMap_injective).2 hfb
  have : Algebra.IsIntegral (A ⧸ Q.comap φ) (B ⧸ Q) := ⟨fun x => hφi x⟩
  have : IsDomain (A ⧸ Q.comap φ) := Ideal.Quotient.isDomain _
  have : IsDomain (B ⧸ Q) := Ideal.Quotient.isDomain _
  have : Algebra.IsAlgebraic (A ⧸ Q.comap φ) (B ⧸ Q) := Algebra.IsIntegral.isAlgebraic
  let g0 : (B ⧸ Q) →ₐ[A ⧸ Q.comap φ] Ω := IsAlgClosed.lift
  refine ⟨(g0 : B ⧸ Q →+* Ω).comp (Ideal.Quotient.mk Q), ?_⟩
  ext a
  have h1 : Ideal.Quotient.mk Q (φ a) =
      algebraMap (A ⧸ Q.comap φ) (B ⧸ Q) (Ideal.Quotient.mk _ a) := rfl
  simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
  rw [h1, g0.commutes]
  rfl

end Desingularization.SemistableReduction.AnalyticFrames.AffinoidPresentation
