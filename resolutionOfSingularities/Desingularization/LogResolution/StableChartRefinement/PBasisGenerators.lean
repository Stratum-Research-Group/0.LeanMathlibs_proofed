import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.StableChartRefinement.ApproximateRoots
open MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.PBasis
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

theorem isPBasis_of_isPIndependent_of_pSpansWithin (p : ℕ) [hp : Fact p.Prime] {K : Type u} [Field K] [CharP K p] (R : Subring K) {D : ℕ}
    (t : Fin D → K) (hfr : ∀ f : K, ∃ b ∈ R, b ≠ 0 ∧ f * b ∈ R) (hi : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.IsPIndependent p t)
    (hs : Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.PSpansWithin p (R : Set K) t) : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p t := by
  intro f
  obtain ⟨b, hb, hb0, hfb⟩ := hfr f
  have hm : f * b * b ^ (p - 1) ∈ R := R.mul_mem hfb (R.pow_mem hb _)
  obtain ⟨a, -, ha⟩ := hs _ hm
  have hpb : b * b ^ (p - 1) = b ^ p := by
    rw [← pow_succ', Nat.sub_add_cancel hp.out.one_le]
  have hbp : b ^ p ≠ 0 := pow_ne_zero _ hb0
  have h1 : f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * (a I / b) ^ p := by
    have : f = (f * b * b ^ (p - 1)) / b ^ p := by rw [mul_assoc, hpb]; field_simp
    rw [this, ha, Finset.sum_div]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [div_pow, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial, mul_div_assoc]
  refine ⟨fun I => a I / b, ?_, fun a' ha' => ?_⟩
  · show f = ∑ I, (∏ i, t i ^ (I i : ℕ)) * (a I / b) ^ p
    exact h1
  · have h0 := hi (fun I => a' I - a I / b) (by
      simp only [sub_pow_char, mul_sub, Finset.sum_sub_distrib, Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness.pMonomial]
      rw [← ha', ← h1, sub_self])
    funext I
    exact sub_eq_zero.1 (h0 I)

theorem exists_charP_of_isFFiniteSubfield {K : Type u} [Field K] {γ : Subfield K} (h : IsFFiniteSubfield γ) :
    ∃ p : ℕ, p.Prime ∧ CharP K p ∧ ringExpChar K = p := by
  haveI : Fact (ringChar γ).Prime := ⟨h.2.1⟩
  haveI := ringChar.charP γ
  haveI : CharP K (ringChar γ) := (γ.subtype.charP_iff_charP (ringChar γ)).1 inferInstance
  exact ⟨ringChar γ, h.2.1, inferInstance, ringExpChar.eq K _⟩

variable {K : Type u} [Field K] {F : Type u} [NormedField F] [IsUltrametricDist F] [CompleteSpace F] [IsAlgClosed F]

theorem exists_finset_determining_twisted_ringHom {γ : Subfield K} (hγ : IsFFiniteSubfield γ) : ∃ s : Finset K, (∀ x ∈ s, x ∈ γ) ∧
    ∀ (R : Subring K) (h : γ.toSubring ≤ R) (e : ℕ) (I : Ideal (MvPolynomial (Fin e) R))
      (σ : K → (MvPolynomial (Fin e) R →+* F) → F), (∀ x ∈ s, IsPresentedFunctionWithResidue (groundPolynomial γ R e) I (σ x) 0) →
      ∃ χ : (MvPolynomial (Fin e) R →+* F) → (γ →+* F),
        (∀ c : γ, IsPresentedFunctionWithResidue (groundPolynomial γ R e) I (fun π => χ π c) (C ⟨c, h c.2⟩)) ∧
        (∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → ∃ θ : ℝ, θ < 1 ∧ ∀ c : γ, ‖χ π c - π (C ⟨c, h c.2⟩)‖ ≤ θ) ∧
        ∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → ∀ χ' : γ →+* F, (∃ θ : ℝ, θ < 1 ∧ ∀ c : γ, ‖χ' c - π (C ⟨c, h c.2⟩)‖ ≤ θ) →
          (∀ c : γ, (c : K) ∈ s → χ' c = π (C ⟨c, h c.2⟩) + σ c π) → χ π = χ' := by
  classical
  haveI : Fact (ringChar γ).Prime := ⟨hγ.2.1⟩
  haveI := ringChar.charP γ
  obtain ⟨n, ⟨t⟩⟩ := IsPresentedFunction.exists_taylorDatum_of_isFFiniteField (R := γ) hγ
  refine ⟨Finset.univ.image fun b => (t.s b : K), fun x hx => ?_, fun R h e I σ hσ => ?_⟩
  · obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hx; exact (t.s b).2
  let ι : γ →+* MvPolynomial (Fin e) R := C.comp (Subring.inclusion h)
  letI : Algebra γ (MvPolynomial (Fin e) R) := ι.toAlgebra
  have ha : ∀ c : γ, algebraMap γ (MvPolynomial (Fin e) R) c = C ⟨c, h c.2⟩ := fun _ => rfl
  have hs : ∀ b, IsPresentedFunctionWithResidue (groundPolynomial γ R e) I (σ (t.s b)) 0 := fun b =>
    hσ _ (Finset.mem_image_of_mem _ (Finset.mem_univ b))
  have hsm : ∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → ∀ b, ‖σ (t.s b) π‖ < 1 := fun π hπ b => by
    have := (IsPresentedFunction.norm_sub_lt_one_and_norm_le_one (hs b) π hπ).1
    rwa [map_zero, sub_zero] at this
  have hex : ∀ π, Desingularization.HenselianFunctions.IsAdmissible I π → ∃! χ : γ →+* F, IsTwist t (π.comp ι) (fun b => σ (t.s b) π) χ := fun π hπ =>
    twistExistsUnique t F _ _ (fun c => hπ.1 _) (hsm π hπ)
  let χ : (MvPolynomial (Fin e) R →+* F) → (γ →+* F) := fun π =>
    if hπ : Desingularization.HenselianFunctions.IsAdmissible I π then (hex π hπ).exists.choose else π.comp ι
  have hχ : ∀ π (hπ : Desingularization.HenselianFunctions.IsAdmissible I π), IsTwist t (π.comp ι) (fun b => σ (t.s b) π) (χ π) := fun π hπ => by
    simp only [χ, dif_pos hπ]; exact (hex π hπ).exists.choose_spec
  refine ⟨χ, fun c => ?_, fun π hπ => (hχ π hπ).2, fun π hπ χ' h1 h2 => ?_⟩
  · have h1 := Desingularization.LogResolution.ThickLocalUniformization.henselValues.isPresentedFunctionWithResidue_tsum (κ := γ) (I := I) (F := F) t (fun b => σ (t.s b)) (fun _ => 0) (fun _ => I.zero_mem)
      (fun b => (IsPresentedFunction.groundPolynomial_iff_overField hγ h ha).1 (hs b)) (t.T c)
    rw [t.const] at h1
    refine IsPresentedFunction.congr ((IsPresentedFunction.groundPolynomial_iff_overField hγ h ha).2 h1) fun π hπ => ?_
    exact Desingularization.LogResolution.ThickLocalUniformization.henselValues.apply_eq_tsum_taylorMap_of_isTwist t (π.comp ι) (fun c => hπ.1 _) _ (hsm π hπ) _ (hχ π hπ) c
  · exact (hex π hπ).unique (hχ π hπ)
      ⟨fun b => h2 (t.s b) (Finset.mem_image_of_mem _ (Finset.mem_univ b)), h1⟩

end Desingularization.LogResolution.PushedBall.PBasis
