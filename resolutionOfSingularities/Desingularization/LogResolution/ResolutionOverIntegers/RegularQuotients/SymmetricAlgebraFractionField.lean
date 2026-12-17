import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.GradedPresentations
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.ComapBaseLocalSubalgebra
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.SpecOfAwayChart
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.GradingProperties
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.HomogeneousComponents
import Desingularization.LogResolution.ResolutionOverIntegers.EquivariantBoundaryVarieties.InvarianceOfNormalization
open scoped BigOperators
namespace Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.SymmetricQuotientLocalization
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension
universe u

section
variable {Λ K : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [FaithfulSMul Λ K] {j : ℕ}

theorem le_of_spec_subset {A B : Subalgebra Λ K} (h : spec B ⊆ spec A) : A ≤ B := fun _x hx =>
  (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_iff_forall_mem_spec (A := B)).2 fun _ hR => Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec (h hR) hx

theorem isHomogeneous_of_isCoveredByHomogeneousCharts {G : TorusGrading Λ K j} {A : Subalgebra Λ K} (hinv : G.IsCoveredByHomogeneousCharts (spec A)) : G.IsHomogeneous A := by
  classical
  intro x hx
  have hx' : x ∈ A := hx
  have hbot : (⊥ : Ideal A).IsPrime := Ideal.isPrime_bot
  obtain ⟨A₀, -, hA₀, -, hsub⟩ := hinv _ ⟨⊥, hbot, rfl⟩
  have hxA₀ : x ∈ A₀ := le_of_spec_subset hsub hx'
  obtain ⟨s, c, hc, hxs⟩ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalizationInvariant.exists_sum_piece_of_mem hA₀ hxA₀
  let r : NormalizationInvariant.HomogeneousDirectSum G := ∑ l ∈ s, DirectSum.of (fun l => G.pc l) l ⟨c l, (hc l).1⟩
  have hr : NormalizationInvariant.coeRingHom G r = x := by
    rw [hxs, map_sum]; exact Finset.sum_congr rfl fun l _ => NormalizationInvariant.coeRingHom_of G l _
  have hcomp : ∀ a, ((r a : G.pc a) : K) ∈ A := by
    intro a
    refine (Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.mem_iff_forall_mem_spec (A := A)).2 fun R hR => ?_
    obtain ⟨A₁, -, hA₁, hR₁, hsub₁⟩ := hinv R hR
    have : NormalizationInvariant.coeRingHom G r ∈ A₁ := hr ▸ le_of_spec_subset hsub₁ hx'
    exact Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.le_of_mem_spec hR₁ (NormalizationInvariant.component_mem_of_isHomogeneous G hA₁ r this a)
  rw [← hr, NormalizationInvariant.coeRingHom_apply_eq_sum]
  exact Submodule.sum_mem _ fun a _ => Submodule.mem_iSup_of_mem a (Submodule.mem_inf.2 ⟨(r a).2, hcomp a⟩)

end

section
variable {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) (Q : Ideal A) {e : ℕ} (h : A) (z : Fin e → B)

def localizedContractionIdeal (hgen : ∀ a : B, ∃ (k : ℕ) (q : MvPolynomial (Fin e) A), φ h ^ k * a = MvPolynomial.eval₂ φ z q) : Ideal B where
  carrier := {y | ∃ (k : ℕ) (q : MvPolynomial (Fin e) A), q ∈ Ideal.map MvPolynomial.C Q ∧
    φ h ^ k * y = MvPolynomial.eval₂ φ z q}
  zero_mem' := ⟨0, 0, zero_mem _, by simp⟩
  add_mem' := by
    rintro a b ⟨k, q, hq, e1⟩ ⟨k', q', hq', e2⟩
    refine ⟨k + k', q * MvPolynomial.C (h ^ k') + q' * MvPolynomial.C (h ^ k),
      add_mem (Ideal.mul_mem_right _ _ hq) (Ideal.mul_mem_right _ _ hq'), ?_⟩
    rw [MvPolynomial.eval₂_add, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C,
      MvPolynomial.eval₂_C, ← e1, ← e2, map_pow, map_pow]
    ring
  smul_mem' := by
    rintro c y ⟨k, q, hq, e1⟩
    obtain ⟨k₁, q₁, e3⟩ := hgen c
    refine ⟨k₁ + k, q₁ * q, Ideal.mul_mem_left _ _ hq, ?_⟩
    rw [MvPolynomial.eval₂_mul, ← e1, ← e3, smul_eq_mul]
    ring

theorem exists_isPrime_comap_eq [hQ : Q.IsPrime] (hh : h ∉ Q)
    (hind : ∀ q : MvPolynomial (Fin e) A, MvPolynomial.eval₂ φ z q = 0 → q = 0)
    (hgen : ∀ a : B, ∃ (k : ℕ) (q : MvPolynomial (Fin e) A), φ h ^ k * a = MvPolynomial.eval₂ φ z q) :
    ∃ P : Ideal B, P.IsPrime ∧ P.comap φ = Q := by
  have hcomap : ∀ x : A, φ x ∈ localizedContractionIdeal φ Q h z hgen → x ∈ Q := by
    rintro x ⟨k, q, hq, e1⟩
    have e2 : MvPolynomial.eval₂ φ z (q - MvPolynomial.C (h ^ k * x)) = 0 := by
      rw [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_C, ← e1, map_mul, map_pow, sub_self]
    have e3 := sub_eq_zero.1 (hind _ e2)
    have := (MvPolynomial.mem_map_C_iff.1 hq) 0
    rw [e3, MvPolynomial.coeff_C, if_pos rfl] at this
    rcases hQ.mem_or_mem this with h1 | h1
    · exact absurd (hQ.mem_of_pow_mem _ h1) hh
    · exact h1
  have hmap : Q.map φ ≤ localizedContractionIdeal φ Q h z hgen := by
    rw [Ideal.map_le_iff_le_comap]
    intro q hq
    exact ⟨0, MvPolynomial.C q, Ideal.mem_map_of_mem _ hq, by rw [pow_zero, one_mul, MvPolynomial.eval₂_C]⟩
  have hdisj : Disjoint ((localizedContractionIdeal φ Q h z hgen : Ideal B) : Set B) (Submonoid.map φ Q.primeCompl) := by
    rw [Set.disjoint_left]
    rintro y hy ⟨s, hs, rfl⟩
    exact hs (hcomap s hy)
  obtain ⟨P, hP, hle, hPd⟩ := Ideal.exists_le_prime_disjoint _ _ hdisj
  refine ⟨P, hP, le_antisymm (fun x hx => ?_) ?_⟩
  · by_contra hxQ
    exact Set.disjoint_left.1 hPd hx ⟨x, hxQ, rfl⟩
  · exact fun x hx => hle (hmap (Ideal.mem_map_of_mem _ hx))

end

section
variable {Λ K₂ K₃ : Type u} [CommRing Λ] [Field K₂] [Algebra Λ K₂] [FaithfulSMul Λ K₂] [Field K₃] [Algebra Λ K₃]
  {AA₀ : Subalgebra Λ K₂} {AA : Subalgebra Λ K₃}

noncomputable def fractionFieldLift (hF : IsFractionField AA₀) (φ : AA₀ →ₐ[Λ] AA) (hφ : Function.Injective φ) : K₂ →+* K₃ :=
  letI := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isFractionRing_of_isFractionField hF
  IsFractionRing.lift (A := AA₀) (K := K₂) (g := (AA.val.comp φ).toRingHom) (Subtype.val_injective.comp hφ)

theorem fractionFieldLift_coe (hF : IsFractionField AA₀) (φ : AA₀ →ₐ[Λ] AA) (hφ : Function.Injective φ) (x : AA₀) :
    fractionFieldLift hF φ hφ (x : K₂) = ((φ x : AA) : K₃) := by
  let _ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isFractionRing_of_isFractionField hF
  exact IsFractionRing.lift_algebraMap (A := AA₀) (K := K₂) (g := (AA.val.comp φ).toRingHom) _ x

theorem algebraMap_eq_fractionFieldLift_algebraMap (hF : IsFractionField AA₀) (φ : AA₀ →ₐ[Λ] AA) (hφ : Function.Injective φ) (c : Λ) :
    algebraMap Λ K₃ c = fractionFieldLift hF φ hφ (algebraMap Λ K₂ c) := by
  have e1 : algebraMap Λ K₂ c = ((algebraMap Λ AA₀ c : AA₀) : K₂) := rfl
  rw [e1, fractionFieldLift_coe, AlgHom.commutes]; rfl

theorem algebraicIndependent_of_eval₂_eq_zero [Algebra K₂ K₃] {e : ℕ} (hF : IsFractionField AA₀) (φ : AA₀ →ₐ[Λ] AA)
    (hmap : ∀ x : AA₀, algebraMap K₂ K₃ (x : K₂) = ((φ x : AA) : K₃)) (z : Fin e → AA)
    (hz : ∀ q : MvPolynomial (Fin e) AA₀, MvPolynomial.eval₂ φ.toRingHom z q = 0 → q = 0) :
    AlgebraicIndependent K₂ (fun i => (z i : K₃)) := by
  classical
  let _ := Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.NormalAffineChart.isFractionRing_of_isFractionField hF
  rw [algebraicIndependent_iff]
  intro p hp
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors AA₀) (p.support.image p.coeff)
  have hrange : MvPolynomial.C ((b : AA₀) : K₂) * p ∈ (MvPolynomial.map (σ := Fin e) (algebraMap AA₀ K₂)).range := by
    have e : MvPolynomial.C ((b : AA₀) : K₂) * p =
        ∑ m ∈ p.support, MvPolynomial.C ((b : AA₀) : K₂) * MvPolynomial.monomial m (p.coeff m) := by
      rw [← Finset.mul_sum, ← p.as_sum]
    rw [e]
    refine Subring.sum_mem _ fun m hm => ?_
    obtain ⟨c, hc⟩ := hb _ (Finset.mem_image_of_mem _ hm)
    refine ⟨MvPolynomial.monomial m c, ?_⟩
    rw [MvPolynomial.map_monomial, hc, MvPolynomial.C_mul_monomial, Algebra.smul_def]; rfl
  obtain ⟨p₀, hp₀⟩ := hrange
  have hcomp : (algebraMap K₂ K₃).comp (algebraMap AA₀ K₂) = AA.val.toRingHom.comp φ.toRingHom := by
    ext x; exact hmap x
  have h0 : MvPolynomial.eval₂ φ.toRingHom z p₀ = 0 := by
    apply Subtype.val_injective
    have := congrArg (MvPolynomial.aeval (R := K₂) (fun i => (z i : K₃))) hp₀
    rw [map_mul, hp, mul_zero, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, hcomp] at this
    rw [ZeroMemClass.coe_zero, ← this]
    exact MvPolynomial.eval₂_comp_left AA.val.toRingHom φ.toRingHom z p₀
  have h1 := hz _ h0
  rw [h1, map_zero] at hp₀
  have hb0 : ((b : AA₀) : K₂) ≠ 0 := by
    intro h; exact nonZeroDivisors.coe_ne_zero b (Subtype.val_injective h)
  exact (mul_eq_zero.1 hp₀.symm).resolve_left (fun h => hb0 (MvPolynomial.C_eq_zero.1 h))

end
end Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.SymmetricQuotientLocalization
