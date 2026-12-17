import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.UnramifiedRegularity
import Mathlib
namespace Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.IndependenceOfKernel
section

open MvPolynomial

universe u

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.comap_span_p_eq {n : ℕ} {S : Type u} [CommRing S] [Algebra (MvPolynomial (Fin n) ℤ) S]
    [Algebra.FormallyEtale (MvPolynomial (Fin n) ℤ) S] [Algebra.EssFiniteType (MvPolynomial (Fin n) ℤ) S]
    (p : ℕ) [Fact p.Prime] (hP : (Ideal.span {(p : S)}).IsPrime) (f : MvPolynomial (Fin n) ℤ)
    (hf : algebraMap (MvPolynomial (Fin n) ℤ) S f ∈ Ideal.span {(p : S)}) :
    MvPolynomial.map (Int.castRingHom (ZMod p)) f = 0 := by
  have : Module.Flat (MvPolynomial (Fin n) ℤ) S := _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.CenterIdeal.flat_of_formallySmooth_of_essFiniteType _ S
  let p0 : Ideal (MvPolynomial (Fin n) ℤ) :=
    RingHom.ker (MvPolynomial.map (σ := Fin n) (Int.castRingHom (ZMod p)))
  have hp0 : p0.IsPrime := RingHom.ker_isPrime _
  let P := Ideal.span {(p : S)}
  let q := P.comap (algebraMap (MvPolynomial (Fin n) ℤ) S)
  have hq : q.IsPrime := Ideal.comap_isPrime _ _
  have hCp : ∀ g : MvPolynomial (Fin n) ℤ, g ∈ p0 ↔ g ∈ Ideal.span {C (p : ℤ)} := by
    intro g
    show g ∈ RingHom.ker _ ↔ _
    rw [MvPolynomial.ker_map, ZMod.ker_intCastRingHom, Ideal.map_span, Set.image_singleton]
  have hle : p0 ≤ q := by
    intro g hg
    rw [hCp] at hg
    have hsp : Ideal.span {C (p : ℤ)} ≤ q := by
      rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, Ideal.mem_comap]
      have halg : algebraMap (MvPolynomial (Fin n) ℤ) S (C (p : ℤ)) = (p : S) := by simp
      rw [halg]
      exact Ideal.subset_span rfl
    exact hsp hg
  have : P.LiesOver q := ⟨rfl⟩
  obtain ⟨P', hP'P, hP', hlo⟩ :=
    Ideal.exists_ideal_le_liesOver_of_le (R := MvPolynomial (Fin n) ℤ) (p := p0) (q := q) P hle
  have hpP' : (p : S) ∈ P' := by
    have h1 : C (p : ℤ) ∈ p0 := (hCp _).2 (Ideal.subset_span rfl)
    rw [hlo.over, Ideal.under, Ideal.mem_comap] at h1
    simpa using h1
  have hPP' : P ≤ P' := by
    rw [Ideal.span_le, Set.singleton_subset_iff]
    exact hpP'
  have hPe : P' = P := le_antisymm hP'P hPP'
  have hq0 : q = p0 := by rw [hlo.over, hPe]
  have hfq : f ∈ q := hf
  rw [hq0] at hfq
  exact hfq

theorem _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.algebraicIndependent_of_ker {n : ℕ} {K : Type*} [Field K] (kb : Type*) [CommRing kb] [Algebra kb K] (p : ℕ) [Fact p.Prime]
    (hsurj : Function.Surjective (Int.castRingHom kb)) (hkb : ∀ z : ℤ, (z : ZMod p) = 0 → (z : kb) = 0)
    (ρ : MvPolynomial (Fin n) ℤ →+* K) (hρ : ∀ f, ρ f = 0 → MvPolynomial.map (Int.castRingHom (ZMod p)) f = 0) :
    AlgebraicIndependent kb (fun i => ρ (X i)) := by
  rw [AlgebraicIndependent, injective_iff_map_eq_zero]
  intro g hg
  obtain ⟨f, rfl⟩ := MvPolynomial.map_surjective (Int.castRingHom kb) hsurj g
  have hρf : ρ f = aeval (fun i => ρ (X i)) (MvPolynomial.map (Int.castRingHom kb) f) := by
    have hcomp : ρ = (aeval (R := kb) (fun i => ρ (X i))).toRingHom.comp
        (MvPolynomial.map (Int.castRingHom kb)) := by
      apply MvPolynomial.ringHom_ext
      · intro r; simp
      · intro i; simp
    exact congrArg (fun φ : MvPolynomial (Fin n) ℤ →+* K => φ f) hcomp
  have h0 := hρ f (hρf.trans hg)
  ext m
  rw [coeff_map, MvPolynomial.coeff_zero_apply]
  have hm := congrArg (coeff m) h0
  rw [coeff_map, MvPolynomial.coeff_zero_apply] at hm
  exact hkb _ hm

end

end Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.ChartExistenceCharP.IndependenceOfKernel
