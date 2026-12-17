import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.ProductCharts.NormalizedBlowupProductCharts.PolynomialFieldEvaluation
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.ResidueEvaluation

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart MvPolynomial

section
variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p] {Vp : PerfectCompleteValuation p O}
  {Λ K K' : Type u} [CommRing Λ] [Field K] [Algebra Λ K] [Field K'] [Algebra Λ K'] {m : ℕ} {t : Fin m → Λ}
  {N : ℕ} (ι : K →ₐ[Λ] K') (z : Fin N → K') (Q : UntiltPoint Vp Λ K t) [IsDomain (UntiltRing Vp Q.ξ)] (c : Fin N → UntiltField Vp Q.ξ)
  (hz : AlgebraicIndependent ι.toRingHom.fieldRange z)

theorem extensionResidueMap_eq_zero_iff (x : extensionSupport ι z Q c hz) : extensionResidueMap ι z Q c hz x = 0 ↔ ¬ IsUnitIn (extensionSupport ι z Q c hz) (x : K') := by
  obtain ⟨⟨a, s⟩, hy⟩ := IsLocalization.mk'_surjective (evalNonvanishingSubmonoid Q c) (localizationPreimage x)
  have hx : (x : K') = evalAtLocalization ι z Q c hz (IsLocalization.mk' (EvalLocalization Q c) a s) := by
    simp only at hy; rw [hy, evalAtLocalization_localizationPreimage]
  have hη : extensionResidueMap ι z Q c hz x = evalResiduesLocalization Q c (IsLocalization.mk' (EvalLocalization Q c) a s) := by
    show evalResiduesLocalization Q c (localizationPreimage x) = _
    simp only at hy; rw [hy]
  have hφ := evalResidues_eq_mul_evalResiduesLocalization_mk Q c a s
  have hι := evalAt_eq_mul_evalAtLocalization_mk ι z Q c hz a s
  constructor
  · rintro h ⟨-, hx0, hinv⟩
    obtain ⟨w, hw⟩ := (mem_extensionSupport_iff ι z Q c hz).mp hinv
    have h2 : evalAtLocalization ι z Q c hz (IsLocalization.mk' (EvalLocalization Q c) a s * w) = evalAtLocalization ι z Q c hz 1 := by
      rw [RingHom.map_mul, ← hx, hw, RingHom.map_one, mul_inv_cancel₀ hx0]
    have h1 := congrArg (evalResiduesLocalization Q c) (evalAtLocalization_injective ι z Q c hz h2)
    rw [RingHom.map_mul, RingHom.map_one, ← hη, h, zero_mul] at h1
    exact zero_ne_one h1
  · intro h
    by_contra h0
    have ha : evalResidues Q c a ≠ 0 := by rw [hφ]; exact mul_ne_zero ((mem_evalNonvanishingSubmonoid_iff Q c).mp s.2) (by rwa [← hη])
    apply h
    have hιa : evalAt ι z Q a ≠ 0 := evalAt_ne_zero ι z Q c hz ⟨a, (mem_evalNonvanishingSubmonoid_iff Q c).mpr ha⟩
    have hιs : evalAt ι z Q s ≠ 0 := evalAt_ne_zero ι z Q c hz s
    have hx0 : (x : K') ≠ 0 := by
      intro h0'; rw [← hx, h0', mul_zero] at hι; exact hιa hι
    refine ⟨x.2, hx0, (mem_extensionSupport_iff ι z Q c hz).mpr
      ⟨IsLocalization.mk' (EvalLocalization Q c) (s : MvPolynomial (Fin N) Q.R) (⟨a, (mem_evalNonvanishingSubmonoid_iff Q c).mpr ha⟩ : evalNonvanishingSubmonoid Q c), ?_⟩⟩
    have hs := evalAt_eq_mul_evalAtLocalization_mk ι z Q c hz (s : MvPolynomial (Fin N) Q.R) ⟨a, (mem_evalNonvanishingSubmonoid_iff Q c).mpr ha⟩
    simp only at hs
    rw [hι, ← hx, mul_assoc] at hs
    have h3 : (x : K') * evalAtLocalization ι z Q c hz (IsLocalization.mk' (EvalLocalization Q c) (s : MvPolynomial (Fin N) Q.R)
        ⟨a, (mem_evalNonvanishingSubmonoid_iff Q c).mpr ha⟩) = 1 :=
      (mul_left_cancel₀ hιs (hs.symm.trans (mul_one _).symm))
    exact eq_inv_of_mul_eq_one_right h3

theorem evalAt_mem_extensionSupport (f : MvPolynomial (Fin N) Q.R) : evalAt ι z Q f ∈ extensionSupport ι z Q c hz :=
  (mem_extensionSupport_iff ι z Q c hz).mpr ⟨algebraMap _ (EvalLocalization Q c) f, by simp only [evalAtLocalization, IsLocalization.lift_eq]⟩

theorem extensionResidueMap_evalAt (f : MvPolynomial (Fin N) Q.R) :
    extensionResidueMap ι z Q c hz ⟨_, evalAt_mem_extensionSupport ι z Q c hz f⟩ = evalResidues Q c f := by
  show evalResiduesLocalization Q c (localizationPreimage _) = _
  rw [localizationPreimage_eq _ (algebraMap _ (EvalLocalization Q c) f) (by simp only [evalAtLocalization, IsLocalization.lift_eq])]
  simp only [evalResiduesLocalization, IsLocalization.lift_eq]

theorem map_mem_extensionSupport {x : K} (hx : x ∈ Q.R) : ι x ∈ extensionSupport ι z Q c hz := by
  have := evalAt_mem_extensionSupport ι z Q c hz (C ⟨x, hx⟩)
  rwa [evalAt_C] at this

theorem extensionResidueMap_apply_map {x : K} (hx : x ∈ Q.R) (h : ι x ∈ extensionSupport ι z Q c hz) :
    extensionResidueMap ι z Q c hz ⟨ι x, h⟩ = Q.η ⟨x, hx⟩ := by
  have e : (⟨ι x, h⟩ : extensionSupport ι z Q c hz) = ⟨_, evalAt_mem_extensionSupport ι z Q c hz (C ⟨x, hx⟩)⟩ :=
    Subtype.ext (evalAt_C ι z Q ⟨x, hx⟩).symm
  rw [e, extensionResidueMap_evalAt, evalResidues_C]

theorem extensionResidueMap_algebraMap (a : Λ) : extensionResidueMap ι z Q c hz (algebraMap Λ (extensionSupport ι z Q c hz) a) = Q.η (algebraMap Λ Q.R a) := by
  have h : ι (algebraMap Λ K a) ∈ extensionSupport ι z Q c hz := map_mem_extensionSupport ι z Q c hz (Q.R.algebraMap_mem a)
  have e : algebraMap Λ (extensionSupport ι z Q c hz) a = ⟨ι (algebraMap Λ K a), h⟩ := Subtype.ext (by simp)
  rw [e, extensionResidueMap_apply_map ι z Q c hz (Q.R.algebraMap_mem a) h]
  rfl

noncomputable def extension : UntiltPoint Vp Λ K' t where
  ξ := Q.ξ
  dist := Q.dist
  R := extensionSupport ι z Q c hz
  η := extensionResidueMap ι z Q c hz
  ker := extensionResidueMap_eq_zero_iff ι z Q c hz
  adm := fun i => by rw [extensionResidueMap_algebraMap]; exact Q.adm i
  bdd := fun a => by rw [extensionResidueMap_algebraMap]; exact Q.bdd a

theorem support_eq_comap_extensionSupport : Q.R = (extensionSupport ι z Q c hz).comap ι := by
  ext x
  rw [Subalgebra.mem_comap]
  constructor
  · intro hx; exact map_mem_extensionSupport ι z Q c hz hx
  · intro hx
    obtain ⟨y, hy⟩ := (mem_extensionSupport_iff ι z Q c hz).mp hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (evalNonvanishingSubmonoid Q c) y
    have hι := evalAt_eq_mul_evalAtLocalization_mk ι z Q c hz a s
    simp only at hy
    rw [hy] at hι
    have hpoly : map (toFieldRange ι Q) a = C (⟨ι x, RingHom.mem_fieldRange_self _ _⟩ : ι.toRingHom.fieldRange) *
        map (toFieldRange ι Q) (s : MvPolynomial (Fin N) Q.R) := by
      apply hz
      rw [map_mul, aeval_C, ← evalAt_eq_aeval_map, ← evalAt_eq_aeval_map, hι, mul_comm]
      rfl
    obtain ⟨d, hd⟩ : ∃ d, Q.η ((s : MvPolynomial (Fin N) Q.R).coeff d) ≠ 0 := by
      by_contra hall
      push Not at hall
      apply (mem_evalNonvanishingSubmonoid_iff Q c).mp s.2
      rw [evalResidues, coe_eval₂Hom, eval₂_eq]
      exact Finset.sum_eq_zero (fun d _ => by rw [hall d, zero_mul])
    have hu : IsUnitIn Q.R (((s : MvPolynomial (Fin N) Q.R).coeff d : Q.R) : K) := by
      by_contra h
      exact hd ((Q.ker _).mpr h)
    have hc := congrArg (fun q => q.coeff d) hpoly
    simp only [coeff_map, coeff_C_mul] at hc
    have hc' : ι ((a.coeff d : Q.R) : K) = ι (x * (((s : MvPolynomial (Fin N) Q.R).coeff d : Q.R) : K)) := by
      rw [map_mul]; exact congrArg Subtype.val hc
    have hc2 := ι.toRingHom.injective hc'
    have hfe : x = ((a.coeff d : Q.R) : K) * (((s : MvPolynomial (Fin N) Q.R).coeff d : Q.R) : K)⁻¹ := by
      rw [hc2]; field_simp [hu.2.1]
    rw [hfe]
    exact Q.R.mul_mem (a.coeff d).2 hu.2.2
end
end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.NormalizedBlowupPolynomialLocalization.ResidueEvaluation
