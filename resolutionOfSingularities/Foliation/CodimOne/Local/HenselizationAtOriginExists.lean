import Foliation.CodimOne.Local.Statement.AdmissibleRingsAndCharts
import Foliation.Curves.LocalToGlobal.NormalLocalDomainHenselizationExists
import Foliation.Curves.LocalToGlobal.RegularOfLocalIndEtale
import Foliation.Curves.Local.Uniformization.SubalgebraInterField

set_option linter.style.haveILetI false

universe u

namespace Foliation.CodimOne.Local

open IsLocalRing

theorem exists_isHenselizationAtOrigin (κ : Type u) [Field κ] [CharZero κ] (V : Type) [Fintype V] :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsDomain R) (_ : Algebra κ R) (y : V → R),
      Statement.IsHenselizationAtOrigin κ R y ∧ IsNoetherianRing R ∧
      ∀ z : R, ∃ Q : Polynomial (MvPolynomial V κ), Q ≠ 0 ∧
        (Q.map (MvPolynomial.aeval y).toRingHom).eval z = 0 := by
  classical
  let A := MvPolynomial V κ
  let p : Ideal A := RingHom.ker (MvPolynomial.constantCoeff : A →+* κ)
  haveI hp : p.IsPrime := RingHom.ker_isPrime _
  let P := Localization.AtPrime p
  haveI : IsIntegrallyClosed A := UniqueFactorizationMonoid.instIsIntegrallyClosed
  haveI : IsIntegrallyClosed P :=
    isIntegrallyClosed_of_isLocalization P p.primeCompl p.primeCompl_le_nonZeroDivisors
  obtain ⟨H, iH, aH, hHens, hdom, halg, hinj, hInd⟩ := Foliation.Curves.LocalToGlobal.existsHenselizationOfNormalLocalDomain_holds κ P
  obtain ⟨hHH, hPH, hUPH⟩ := hHens
  haveI := hHH
  haveI := hPH
  haveI : IsNoetherianRing H := Curves.LocalToGlobal.isNoetherianRing_of_localIndEtale hInd
  letI algκ : Algebra κ H := ((algebraMap P H).comp (algebraMap κ P)).toAlgebra
  have hκP : ∀ c : κ, algebraMap κ P c = algebraMap A P (MvPolynomial.C c) := by
    intro c; rw [IsScalarTower.algebraMap_apply κ A P c, MvPolynomial.algebraMap_eq]
  let y : V → H := fun v => algebraMap P H (algebraMap A P (MvPolynomial.X v))
  have hpX : ∀ a ∈ p, a ∈ Ideal.span (Set.range (MvPolynomial.X : V → A)) := by
    intro a ha
    rw [← Set.image_univ, MvPolynomial.mem_ideal_span_X_image]
    intro m hm
    by_contra hc
    push Not at hc
    have hm0 : m = 0 := by ext i; simpa using hc i
    subst hm0
    rw [MvPolynomial.mem_support_iff, ← MvPolynomial.constantCoeff_eq] at hm
    exact hm ha
  have hXp : ∀ v, (MvPolynomial.X v : A) ∈ p := fun v => by
    show MvPolynomial.constantCoeff (MvPolynomial.X v : A) = 0
    exact MvPolynomial.constantCoeff_X κ v
  have hy : ∀ v, y v ∈ maximalIdeal H := fun v =>
    map_nonunit (algebraMap P H) _ ((IsLocalization.AtPrime.to_map_mem_maximal_iff P p _).mpr (hXp v))
  have hspan : Ideal.span (Set.range y) = maximalIdeal H := by
    apply le_antisymm
    · rw [Ideal.span_le]; rintro _ ⟨v, rfl⟩; exact hy v
    · rw [← Curves.Local.Uniformization.map_maximalIdeal_of_localIndEtale hInd, ← IsLocalization.AtPrime.map_eq_maximalIdeal p P,
        Ideal.map_map]
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap]
      have h1 := Ideal.mem_map_of_mem ((algebraMap P H).comp (algebraMap A P)) (hpX a ha)
      rw [Ideal.map_span] at h1
      have h2 : ((algebraMap P H).comp (algebraMap A P)) '' Set.range (MvPolynomial.X : V → A) =
          Set.range y := by
        ext z; simp [y]
      rwa [h2] at h1
  have hmem_span : ∀ h : H, h ∈ maximalIdeal H → h ∈ Ideal.span (Set.range y) := fun h hh => hspan ▸ hh
  refine ⟨H, iH, hdom, algκ, y, ⟨hHH, hy, hspan, ?_⟩, inferInstance, ?_⟩
  · intro B _ _ _ b hb
    let g : A →ₐ[κ] B := MvPolynomial.aeval b
    have hgp : ∀ a ∈ p, g a ∈ maximalIdeal B := by
      intro a ha
      have h1 := Ideal.mem_map_of_mem (g : A →+* B) (hpX a ha)
      rw [Ideal.map_span] at h1
      refine (Ideal.span_le.2 ?_) h1
      rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      have e : (g : A →+* B) (MvPolynomial.X v) = b v := MvPolynomial.aeval_X b v
      rw [e]; exact hb v
    have hunit : ∀ s : p.primeCompl, IsUnit ((g : A →+* B) s) := by
      rintro ⟨s, hs⟩
      have hc : MvPolynomial.constantCoeff s ≠ 0 := hs
      have e : (g : A →+* B) s = algebraMap κ B (MvPolynomial.constantCoeff s) +
          g (s - MvPolynomial.C (MvPolynomial.constantCoeff s)) := by
        rw [map_sub, MvPolynomial.algHom_C]; simp
      have hm : g (s - MvPolynomial.C (MvPolynomial.constantCoeff s)) ∈ maximalIdeal B := by
        apply hgp
        show MvPolynomial.constantCoeff _ = 0
        simp
      have hu : IsUnit (algebraMap κ B (MvPolynomial.constantCoeff s)) := (Ne.isUnit hc).map _
      rw [e]
      by_contra hn
      have : algebraMap κ B (MvPolynomial.constantCoeff s) ∈ maximalIdeal B := by
        have := (maximalIdeal B).sub_mem ((mem_maximalIdeal _).2 hn) hm
        simpa using this
      exact this hu
    let f0 : P →+* B := IsLocalization.lift hunit
    have hf0 : ∀ a, f0 (algebraMap A P a) = g a := fun a => IsLocalization.lift_eq hunit a
    letI algPB : Algebra P B := f0.toAlgebra
    have hloc : IsLocalHom (algebraMap P B) := by
      constructor
      intro q hq
      by_contra hqn
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl q
      have ha : a ∈ p := by
        by_contra hna
        exact hqn ((IsLocalization.AtPrime.isUnit_mk'_iff P p a s).2 hna)
      have : algebraMap P B (IsLocalization.mk' P a s) ∈ maximalIdeal B := by
        show f0 (IsLocalization.mk' P a s) ∈ maximalIdeal B
        rw [IsLocalization.lift_mk']
        exact Ideal.mul_mem_right _ _ (hgp a ha)
      exact this hq
    obtain ⟨ψ, hψloc, hψuniq⟩ := hUPH B hloc
    have hψκ : ∀ c : κ, ψ (algebraMap κ H c) = algebraMap κ B c := by
      intro c
      show ψ (algebraMap P H (algebraMap κ P c)) = _
      rw [ψ.commutes]
      show f0 (algebraMap κ P c) = _
      rw [hκP, hf0, MvPolynomial.algHom_C]
    let ψκ : H →ₐ[κ] B := { (ψ : H →+* B) with commutes' := hψκ }
    have hψy : ∀ v, ψκ (y v) = b v := by
      intro v
      show ψ (algebraMap P H _) = b v
      rw [ψ.commutes]
      show f0 _ = b v
      rw [hf0]; exact MvPolynomial.aeval_X b v
    refine ⟨ψκ, hψy, fun φ hφ => ?_⟩
    have hφP : ∀ q : P, φ (algebraMap P H q) = algebraMap P B q := by
      have : (φ : H →+* B).comp (algebraMap P H) = f0 := by
        apply IsLocalization.ringHom_ext p.primeCompl
        apply MvPolynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply]
          rw [hf0, MvPolynomial.algHom_C, ← hκP]
          exact φ.commutes c
        · intro v
          simp only [RingHom.comp_apply]
          rw [hf0]
          show φ (y v) = g (MvPolynomial.X v)
          rw [hφ v]; exact (MvPolynomial.aeval_X b v).symm
      intro q; exact congrArg (fun t : P →+* B => t q) this
    let φP : H →ₐ[P] B := { (φ : H →+* B) with commutes' := hφP }
    have hφloc : IsLocalHom (φP : H →+* B) := by
      constructor
      intro h hu
      by_contra hn
      have hm : h ∈ Ideal.span (Set.range y) := hmem_span h ((mem_maximalIdeal _).2 hn)
      have : φ h ∈ maximalIdeal B := by
        have h1 := Ideal.mem_map_of_mem (φ : H →+* B) hm
        rw [Ideal.map_span] at h1
        refine (Ideal.span_le.2 ?_) h1
        rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
        simpa [hφ v] using hb v
      exact this hu
    have e := hψuniq φP hφloc
    ext h
    exact congrArg (fun t : H →ₐ[P] B => t h) e
  · intro z
    obtain ⟨Q, hQ0, hQ⟩ := halg.isAlgebraic z
    refine ⟨IsLocalization.integerNormalization p.primeCompl Q, ?_, ?_⟩
    · intro h; apply hQ0
      exact (IsLocalization.integerNormalization_eq_zero_iff p.primeCompl_le_nonZeroDivisors Q).1 h
    · have hay : (MvPolynomial.aeval y).toRingHom = (algebraMap P H).comp (algebraMap A P) := by
        apply MvPolynomial.ringHom_ext
        · intro c
          show MvPolynomial.aeval y (MvPolynomial.C c) = _
          rw [MvPolynomial.aeval_C]
          show algebraMap P H (algebraMap κ P c) = _
          rw [hκP]; rfl
        · intro v
          show MvPolynomial.aeval y (MvPolynomial.X v) = _
          rw [MvPolynomial.aeval_X]; rfl
      rw [hay, ← Polynomial.map_map]
      obtain ⟨s, -, hs⟩ := IsLocalization.integerNormalization_spec p.primeCompl Q
      rw [hs, Polynomial.eval_map, ← Polynomial.aeval_def, ← algebraMap_smul P s Q, map_smul, hQ,
        smul_zero]
