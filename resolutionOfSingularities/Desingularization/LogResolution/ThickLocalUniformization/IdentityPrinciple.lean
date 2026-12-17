import Desingularization.LogResolution.ThickLocalUniformization.HenselValuesExtendToSubrings
import Desingularization.LogResolution.ThickLocalUniformization.HenselFunctionIdentityPrinciple
open MvPolynomial
open scoped NNReal

universe u

namespace Desingularization.LogResolution.ThickLocalUniformization
open Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.FFiniteRings.SharpClosureProperties.HenselianFunctions Desingularization.LogResolution.ThickLocalUniformization.henselValues

theorem existsTwistedRingHomOfHenselValues : ExistsTwistedRingHomOfHenselValues.{u} := by
  classical
  intro Ω _ _ _ _ κ p e _ _ t A h hA hid D _ _ Hs hHs g hg hl χ hχ
  letI := algebraOfLE h
  have hL := henselValues.closedUnderRingOperations (F := Ω) κ (normLtOneIdeal A)
  have hAi := isAdmissible_normLtOneIdeal_subtype hA
  obtain ⟨σ, hσ, htw⟩ := hl
  have h0 : ∀ b, ∃ G, IsPresentedFunctionWithResidue κ (normLtOneIdeal A) G 0 ∧ σ b = G A.subtype := fun b => by
    obtain ⟨⟨_, G, a, hG, e1⟩, h1⟩ := hσ b
    refine ⟨G, hL.2.2.1 G a 0 hG ?_, e1⟩
    have h2 := (hL.2.2.2.2.1 G a hG _ hAi).1
    rw [← e1] at h2
    rw [sub_zero, mem_normLtOneIdeal_iff hA]
    have : (a : Ω) = σ b - (σ b - A.subtype a) := by simp
    rw [this]; exact (norm_sub_le_max _ _).trans_lt (max_lt h1 h2)
  choose G hG hGσ using h0
  have hser := fun c => isPresentedFunctionWithResidue_tsum t G (fun _ => 0) (fun _ => zero_mem _) hG (t.T c)
  have hval : ∀ c, (∑' d : Fin e →₀ ℕ, A.subtype (algebraMap κ A (t.T c d)) * ∏ i, G i A.subtype ^ d i) =
      g (algebraMap κ D c) := fun c => by
    have := Desingularization.LogResolution.ThickLocalUniformization.henselValues.apply_eq_tsum_taylorMap_of_isTwist t κ.subtype (fun c => hA _ (h c.2)) σ (fun b => (hσ b).2) _ htw c
    simp only [hGσ] at this
    exact this.symm
  have hmem : ∀ d, g d ∈ henselValues κ A := fun d => by
    have hd : d ∈ Algebra.adjoin κ Hs := hHs ▸ Algebra.mem_top
    induction hd using Algebra.adjoin_induction with
    | mem x hx => exact hg x hx
    | algebraMap c => exact ⟨h, _, _, hser c, (hval c).symm⟩
    | add x y _ _ hx hy => rw [map_add]; exact (subring κ A h).add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact (subring κ A h).mul_mem hx hy
  choose _ fa ra hfa hv using hmem
  have hΓ : ∀ d F, IsHenselFunction κ (normLtOneIdeal A) F → F A.subtype = g d → F χ = fa d χ := by
    rintro d F ⟨b, hF⟩ hFd
    have hD := (hL.2.1 _ _ _ _ hF (hL.2.1 _ _ _ _ (hfa d) (hfa d)).2.2).1
    have := hid _ ⟨_, hD⟩ (by simp only [hFd, ← hv d, add_neg_cancel]) χ hχ
    simpa only [← sub_eq_add_neg, sub_eq_zero] using this
  let Γ : D →+* Ω :=
    { toFun := fun d => fa d χ
      map_one' := (hΓ 1 _ ⟨_, hL.1 1⟩ (by simp)).symm.trans (by simp)
      map_zero' := (hΓ 0 _ ⟨_, hL.1 0⟩ (by simp)).symm.trans (by simp)
      map_mul' := fun x y => (hΓ (x * y) _ ⟨_, (hL.2.1 _ _ _ _ (hfa x) (hfa y)).2.1⟩
        (by show fa x A.subtype * fa y A.subtype = g (x * y); rw [map_mul, hv x, hv y])).symm
      map_add' := fun x y => (hΓ (x + y) _ ⟨_, (hL.2.1 _ _ _ _ (hfa x) (hfa y)).1⟩
        (by show fa x A.subtype + fa y A.subtype = g (x + y); rw [map_add, hv x, hv y])).symm }
  have hGs : ∀ b, ‖G b χ‖ < 1 := fun b => by simpa using (hL.2.2.2.2.1 _ _ (hG b) χ hχ).1
  refine ⟨Γ, fun d => ⟨⟨_, ⟨_, hfa d⟩, (hv d).symm⟩, hΓ d⟩, fun b => G b χ, hGs, ?_⟩
  obtain ⟨χ', hχ', -⟩ := twistExistsUnique t Ω (χ.comp (algebraMap κ A)) (fun b => G b χ) (fun _ => hχ.1 _) hGs
  have : Γ.comp (algebraMap κ D) = χ' := by
    ext c
    rw [Desingularization.LogResolution.ThickLocalUniformization.henselValues.apply_eq_tsum_taylorMap_of_isTwist t _ (fun _ => hχ.1 _) _ hGs _ hχ' c]
    exact (hΓ _ _ ⟨_, hser c⟩ (hval c)).symm
  rw [this]; exact hχ'

theorem identityPrinciple_of_isThickPBasisRing (p : ℕ) [Fact p.Prime] {K Ω : Type u} [Field K] [CharP K p] [NormedField Ω] [IsUltrametricDist Ω]
    [CompleteSpace Ω] [IsAlgClosed Ω] (v : Valuation K ℝ≥0) (R : Subring K) {D : ℕ} (t : Fin D → K) (hT : IsThickPBasisRing p v R t)
    (P : K →+* Ω) (hP : ∀ f, ‖P f‖₊ = v f) (κ : Subfield Ω) (h : κ.toSubring ≤ R.map P) : IdentityPrinciple κ (R.map P) h := by
  letI := algebraOfLE h
  let ε : R ≃+* R.map P := R.equivMapOfInjective P P.injective
  letI : Algebra κ R := (ε.symm.toRingHom.comp (algebraMap κ (R.map P))).toAlgebra
  have hA : ∀ x ∈ R.map P, ‖x‖ ≤ 1 := by
    rintro _ ⟨r, hr, rfl⟩
    have : ‖P r‖₊ ≤ 1 := by rw [hP]; exact hT.le hr
    exact_mod_cast this
  rintro F ⟨a, hF⟩ h0 π hπ
  have hm : ∀ r : R, r ∈ (normLtOneIdeal (R.map P)).comap ε.toRingHom ↔ v (r : K) < 1 := fun r => by
    rw [Ideal.mem_comap, mem_normLtOneIdeal_iff hA, ← hP]
    show ‖P r‖ < 1 ↔ _
    exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩
  have hF' := isPresentedFunctionWithResidue_comp (I' := (normLtOneIdeal (R.map P)).comap ε.toRingHom) (RingHom.id κ) ε.symm.toRingHom (fun _ => rfl)
    (fun b hb => by rw [Ideal.mem_comap]; simpa using hb) hF
  have e1 : ∀ ρ : R.map P →+* Ω, (ρ.comp ε.toRingHom).comp ε.symm.toRingHom = ρ := fun ρ => by ext x; simp
  have := (henselFunctionIdentityPrinciple p κ K Ω v R D t hT P hP).1 _ hm _ ⟨_, hF'⟩
    (by show F ((((R.map P).subtype).comp ε.toRingHom).comp ε.symm.toRingHom) = 0; rw [e1]; exact h0)
    (π.comp ε.toRingHom) ⟨fun _ => hπ.1 _, fun _ hb => hπ.2 _ hb⟩
  rwa [e1] at this

end Desingularization.LogResolution.ThickLocalUniformization
