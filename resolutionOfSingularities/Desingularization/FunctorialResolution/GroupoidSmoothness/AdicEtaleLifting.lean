import Mathlib
universe u

namespace Desingularization.FunctorialResolution.GroupoidSmoothness

open Ideal

lemma isNilpotent_ker_factor_span_pow {O : Type u} [CommRing O] (T : O) (m : ℕ)
    (hle : Ideal.span {T ^ m} ≤ Ideal.span {T}) :
    IsNilpotent (RingHom.ker (Ideal.Quotient.factor hle)) := by
  refine ⟨m, le_bot_iff.mp ?_⟩
  have hsub : RingHom.ker (Ideal.Quotient.factor hle) ≤
      Ideal.span {Ideal.Quotient.mk (Ideal.span {T ^ m}) T} := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [RingHom.mem_ker, Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton'] at hx
    obtain ⟨z, rfl⟩ := hx
    rw [map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
  refine (Ideal.pow_right_mono hsub m).trans ?_
  rw [Ideal.span_singleton_pow, ← map_pow,
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)]
  simp

lemma iInf_span_pow_eq_bot {O : Type u} [CommRing O] (T : O) [IsHausdorff (Ideal.span {T}) O] :
    ⨅ n : ℕ, (Ideal.span {T}) ^ n = ⊥ := by
  have h := IsHausdorff.iInf_pow_smul (I := Ideal.span {T}) (M := O) ‹_›
  simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using h

theorem formallyEtale_lift_adic {A B O : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FormallyEtale A B] [CommRing O] (T : O) [IsAdicComplete (Ideal.span {T}) O]
    (m : ℕ) (hm : 0 < m) (φ : A →+* O) (ψm : B →+* O ⧸ Ideal.span {T ^ m})
    (h : ψm.comp (algebraMap A B) = (Ideal.Quotient.mk _).comp φ) :
    ∃! ψ : B →+* O, ψ.comp (algebraMap A B) = φ ∧
      (Ideal.Quotient.mk (Ideal.span {T ^ m})).comp ψ = ψm := by
  classical
  letI : Algebra A O := φ.toAlgebra
  have hle : Ideal.span {T ^ m} ≤ Ideal.span {T} :=
    Ideal.span_singleton_le_span_singleton.mpr (dvd_pow_self T hm.ne')
  let f : B →ₐ[A] O ⧸ Ideal.span {T ^ m} :=
    { ψm with
      commutes' := fun a => RingHom.congr_fun h a }
  have hf : ∀ b, f b = ψm b := fun _ => rfl
  obtain ⟨g, hg⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete
    (I := Ideal.span {T}) ((Ideal.Quotient.factorₐ A hle).comp f)
  have key : (Ideal.Quotient.mkₐ A (Ideal.span {T ^ m})).comp g = f := by
    refine Algebra.FormallyUnramified.lift_unique' (Ideal.Quotient.factorₐ A hle)
      (isNilpotent_ker_factor_span_pow T m hle) _ _ ?_
    rw [← hg, ← AlgHom.comp_assoc]
    rfl
  refine ⟨(g : B →+* O), ⟨?_, ?_⟩, ?_⟩
  · ext a
    exact g.commutes a
  · ext b
    exact (AlgHom.congr_fun key b).trans (hf b)
  · rintro ψ ⟨h1, h2⟩
    let ψ' : B →ₐ[A] O :=
      { ψ with
        commutes' := fun a => RingHom.congr_fun h1 a }
    have hψ' : ∀ b, ψ' b = ψ b := fun _ => rfl
    have heq : ψ' = g := by
      refine Algebra.FormallyUnramified.ext_of_iInf
        (hI := iInf_span_pow_eq_bot T) (H := fun b => ?_)
      have e1 := AlgHom.congr_fun hg b
      have e2 := RingHom.congr_fun h2 b
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.factorₐ_apply,
        hf] at e1
      rw [e1, hψ', ← Ideal.Quotient.factor_mk hle, ← e2]
      rfl
    ext b
    rw [← hψ', heq]
    rfl

end Desingularization.FunctorialResolution.GroupoidSmoothness
