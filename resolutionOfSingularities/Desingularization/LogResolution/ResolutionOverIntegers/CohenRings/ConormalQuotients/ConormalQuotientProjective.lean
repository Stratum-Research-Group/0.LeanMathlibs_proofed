import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ConormalQuotients.SymmetricAlgebraRegularity
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.ConormalQuotientByElement
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.ConormalRegularQuotient
import Desingularization.LogResolution.ResolutionOverIntegers.RegularQuotients.RegularQuotientKernel
import Desingularization.LogResolution.ResolutionOverIntegers.TeichmullerCorrespondence.SymmetricAlgebraCharts
import Desingularization.LogResolution.ResolutionOverIntegers.HironakaResolution.AlgebraicPreliminaries.RegularLocalRing
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras IsLocalRing
universe u

namespace ProjectiveConormalQuotient

theorem exists_dual_family_of_coeff_mem_maximal {A : Type u} [CommRing A] (k : ℕ) : ∀ (P : Type u) [AddCommGroup P] [Module A P]
    [Module.Projective A P] (v : Fin k → P),
    (∀ M : Ideal A, M.IsMaximal → ∀ c : Fin k → A, ∑ j, c j • v j ∈ M • (⊤ : Submodule A P) → ∀ j, c j ∈ M) →
    ∃ ψ : P →ₗ[A] (Fin k → A), ∀ j, ψ (v j) = Pi.single j 1 := by
  induction k with
  | zero => intro P _ _ _ v _; exact ⟨0, fun j => j.elim0⟩
  | succ k ih =>
    intro P _ _ _ v hv
    have hs : ∀ M : Ideal A, M.IsMaximal → v 0 ∉ M • (⊤ : Submodule A P) := by
      intro M hM h
      have h1 := hv M hM (Pi.single 0 1) (by
        have : ∑ j, (Pi.single 0 1 : Fin (k + 1) → A) j • v j = v 0 := by
          rw [Fin.sum_univ_succ]
          simp [Pi.single_apply, Fin.succ_ne_zero]
        rw [this]; exact h) 0
      simp only [Pi.single_eq_same] at h1
      exact hM.ne_top ((Ideal.eq_top_iff_one _).2 h1)
    obtain ⟨ψ₀, hψ₀⟩ := ProjectiveQuotientOfSpanSingleton.exists_apply_eq_one_of_forall_notMem_smul_top (v 0) hs
    have hproj := ProjectiveQuotientOfSpanSingleton.projective_quotient_span_singleton_of_apply_eq_one (v 0) ψ₀ hψ₀
    set S := Submodule.span A {v 0} with hS
    let v' : Fin k → P ⧸ S := fun j => S.mkQ (v j.succ)
    have hv' : ∀ M : Ideal A, M.IsMaximal → ∀ c : Fin k → A,
        ∑ j, c j • v' j ∈ M • (⊤ : Submodule A (P ⧸ S)) → ∀ j, c j ∈ M := by
      intro M hM c hc j
      have hmap : M • (⊤ : Submodule A (P ⧸ S)) = (M • (⊤ : Submodule A P)).map S.mkQ := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
      rw [hmap] at hc
      obtain ⟨y, hy, hyc⟩ := hc
      have hdiff : ∑ j, c j • v j.succ - y ∈ S := by
        rw [← Submodule.Quotient.eq]
        change S.mkQ _ = S.mkQ y
        rw [hyc, map_sum]
        simp only [map_smul, v']
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hdiff
      have h2 := hv M hM (Fin.cons (-a) c) (by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        have : -a • v 0 + ∑ j, c j • v j.succ = y := by rw [neg_smul, ha]; abel
        rw [this]; exact hy) j.succ
      simpa using h2
    obtain ⟨ψ', hψ'⟩ := ih (P ⧸ S) v' hv'
    let χ : P →ₗ[A] (Fin k → A) := ψ'.comp S.mkQ
    have hχ0 : χ (v 0) = 0 := by
      simp [χ, (Submodule.Quotient.mk_eq_zero S).2 (Submodule.mem_span_singleton_self (v 0))]
    have hχs : ∀ j, χ (v j.succ) = Pi.single j 1 := fun j => hψ' j
    let ψ₁ : P →ₗ[A] A := ψ₀ - ∑ j, ψ₀ (v j.succ) • (LinearMap.proj j).comp χ
    have hψ₁0 : ψ₁ (v 0) = 1 := by simp [ψ₁, hψ₀, hχ0]
    have hψ₁s : ∀ i : Fin k, ψ₁ (v i.succ) = 0 := by
      intro i
      simp [ψ₁, hχs, Pi.single_apply]
    refine ⟨LinearMap.pi (Fin.cons ψ₁ (fun j => (LinearMap.proj j).comp χ) : Fin (k + 1) → (P →ₗ[A] A)), ?_⟩
    intro j
    funext i
    rw [LinearMap.pi_apply]
    refine Fin.cases ?_ (fun j => ?_) j <;> refine Fin.cases ?_ (fun i => ?_) i
    · simp [hψ₁0]
    · simp [hχ0]
    · simp [hψ₁s]
    · simp [hχs, Pi.single_apply]

theorem projective_quotient_span_of_exists_dual_family {A P : Type u} [CommRing A] [AddCommGroup P] [Module A P] [Module.Projective A P]
    {k : ℕ} (v : Fin k → P) (ψ : P →ₗ[A] (Fin k → A)) (hψ : ∀ j, ψ (v j) = Pi.single j 1) :
    Module.Projective A (P ⧸ Submodule.span A (Set.range v)) := by
  let f : P →ₗ[A] P := LinearMap.id - ∑ j, ((LinearMap.proj j).comp ψ).smulRight (v j)
  have hf : Submodule.span A (Set.range v) ≤ LinearMap.ker f := by
    rw [Submodule.span_le]
    rintro _ ⟨l, rfl⟩
    simp [f, hψ, Pi.single_apply]
  let t := (Submodule.span A (Set.range v)).liftQ f hf
  refine Module.Projective.of_split t (Submodule.span A (Set.range v)).mkQ ?_
  ext x
  simp only [LinearMap.comp_apply, Submodule.mkQ_apply, t, Submodule.liftQ_apply, LinearMap.id_apply, f,
    LinearMap.sub_apply]
  rw [Submodule.Quotient.eq, sub_sub_cancel_left, LinearMap.sum_apply]
  refine neg_mem (Submodule.sum_mem _ fun j _ => ?_)
  rw [LinearMap.smulRight_apply]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end ProjectiveConormalQuotient

theorem conormalQuotientByIndependentFamilyProjective_of_regularQuotient (hC : ConormalOfRegularQuotientProjective.{u}) : ConormalQuotientByIndependentFamilyProjective.{u} := by
  intro R _ I k F hF hR hIdealLeMaximal hind
  have := hC R I hR hIdealLeMaximal
  have key : ∀ M : Ideal (R ⧸ I), M.IsMaximal → ∀ c : Fin k → R ⧸ I,
      ∑ j, c j • I.toCotangent ⟨F j, hF j⟩ ∈ M • (⊤ : Submodule (R ⧸ I) I.Cotangent) → ∀ j, c j ∈ M := by
    intro M hM c hc
    choose c' hc' using fun j => Ideal.Quotient.mk_surjective (c j)
    have hsum : ∑ j, c j • I.toCotangent ⟨F j, hF j⟩ =
        I.toCotangent ⟨∑ j, c' j * F j, Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hF j)⟩ := by
      have e : (⟨∑ j, c' j * F j, Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hF j)⟩ : I) =
          ∑ j, c' j • (⟨F j, hF j⟩ : I) := by ext; simp
      rw [e, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [map_smul, ← hc' j, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]
    rw [hsum] at hc
    have hQ2 := ProjectiveQuotientOfSpanSingleton.mem_comap_sq_of_toCotangent_mem_smul_top I M _ hc
    have : M.IsPrime := hM.isPrime
    have hIQ : I ≤ M.comap (Ideal.Quotient.mk I) := fun x hx => by
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hx, M.zero_mem]
    have hm2 : ∑ j, algebraMap R (Localization.AtPrime (M.comap (Ideal.Quotient.mk I))) (c' j) *
        algebraMap R _ (F j) ∈ maximalIdeal (Localization.AtPrime (M.comap (Ideal.Quotient.mk I))) ^ 2 := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, ← Ideal.map_pow]
      have := Ideal.mem_map_of_mem (algebraMap R (Localization.AtPrime (M.comap (Ideal.Quotient.mk I)))) hQ2
      simpa [map_sum, map_mul] using this
    intro j
    have hcj := (hind _ hIQ).2 _ hm2 j
    have hQ := (IsLocalization.AtPrime.to_map_mem_maximal_iff
      (Localization.AtPrime (M.comap (Ideal.Quotient.mk I))) (M.comap (Ideal.Quotient.mk I)) (c' j)).1 hcj
    rw [← hc' j]; exact hQ
  obtain ⟨ψ, hψ⟩ := ProjectiveConormalQuotient.exists_dual_family_of_coeff_mem_maximal k I.Cotangent _ key
  exact ⟨ProjectiveConormalQuotient.projective_quotient_span_of_exists_dual_family _ ψ hψ, ψ, hψ⟩

theorem conormalQuotientByIndependentFamilyProjective : ConormalQuotientByIndependentFamilyProjective.{u} :=
  conormalQuotientByIndependentFamilyProjective_of_regularQuotient (Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.conormalOfRegularQuotientProjective Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc.RegularQuotientsAndSymmetricAlgebras.kerOfRegularQuotientGeneratedByParameters)

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence.ConormalProjectivity
