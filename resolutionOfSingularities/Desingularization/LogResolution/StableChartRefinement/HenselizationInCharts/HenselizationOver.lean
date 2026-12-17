import Desingularization.LogResolution.StableChartRefinement.AutomorphismFamily
import Desingularization.LogResolution.StableChartRefinement.PresentedFunctionIdentityPrinciple
import Desingularization.LogResolution.ThickLocalUniformization.TwistTaylorSeries
import Desingularization.LogResolution.ThickLocalUniformization.UniqueSolutions
import Desingularization.LogResolution.ThickLocalUniformization.HenselValuesClosure
open IntermediateField MvPolynomial
open scoped NNReal
universe u
namespace Desingularization.LogResolution.PushedBall.RelativeHenselization
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.FFiniteRings.SharpClosureProperties Desingularization.LogResolution.ThickLocalUniformization

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] {κ : Subfield Ω}
  {L L' : IntermediateField k Ω}

theorem henselizationOver_eq_sharpClosure (h : ∀ c ∈ κ, c ∈ L) : henselizationOver κ (normValuation Ω) L = HenselianFunctions.sharpClosure κ L.toSubfield := by
  unfold henselizationOver
  rw [inf_eq_left.2 (show κ ≤ L.toSubfield from h)]

theorem mem_closure_of_mem_henselizationOver {z : Ω} (hz : z ∈ henselizationOver κ (normValuation Ω) L) : z ∈ closure (L : Set Ω) := NondegenerateZeros.sharpClosure_subset_closure hz

theorem norm_eq_one_of_isAffineModel_of_ne_zero {A : Subalgebra k Ω} (hA : IsAffineModel κ (normValuation Ω) L A) (c : κ) (hc : c ≠ 0) : ‖(c : Ω)‖ = 1 := by
  have h1 : ‖(c : Ω)‖₊ ≤ 1 := hA.2.1 _ (hA.1.1 _ c.2)
  have h2 : ‖(c : Ω)⁻¹‖₊ ≤ 1 := hA.2.1 _ (hA.1.1 _ (κ.inv_mem c.2))
  have h0 : (c : Ω) ≠ 0 := fun h => hc (Subtype.ext h)
  have h1' : ‖(c : Ω)‖ ≤ 1 := h1
  have h2' : ‖(c : Ω)⁻¹‖ ≤ 1 := h2
  rw [norm_inv] at h2'
  exact le_antisymm h1' ((inv_le_one₀ (norm_pos_iff.2 h0)).1 h2')

def groundEquivComap (h : ∀ c ∈ κ, c ∈ L) : κ ≃+* (κ.comap (L.val : L →+* Ω)) where
  toFun c := ⟨⟨c, h c c.2⟩, c.2⟩
  invFun c := ⟨(c : L), c.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

theorem isFFiniteSubfield_comap (hκ : IsFFiniteSubfield κ) (h : ∀ c ∈ κ, c ∈ L) : IsFFiniteSubfield (κ.comap (L.val : L →+* Ω)) :=
  IsPresentedFunction.RingEquivTransfer.of_ringEquiv (groundEquivComap h) hκ

variable [CompleteSpace Ω]

theorem mem_henselizationOver_of_mem {z : Ω} (hz : z ∈ L) : z ∈ henselizationOver κ (normValuation Ω) L := NondegenerateZeros.mem_sharpClosure_of_mem hz

def sharpClosureIntermediateField (κ : Subfield Ω) (L : IntermediateField k Ω) : IntermediateField k Ω :=
  (NondegenerateZeros.sharpClosureSubfield (κ ⊓ L.toSubfield) L.toSubfield).toIntermediateField fun c => NondegenerateZeros.mem_sharpClosure_of_mem (L.algebraMap_mem c)

theorem mem_sharpClosureIntermediateField_iff {z : Ω} : z ∈ sharpClosureIntermediateField κ L ↔ z ∈ henselizationOver κ (normValuation Ω) L := Iff.rfl

theorem le_sharpClosureIntermediateField : L ≤ sharpClosureIntermediateField κ L := fun _ hz => mem_henselizationOver_of_mem hz

theorem henselizationOver_mono (h : ∀ c ∈ κ, c ∈ L) (hle : L ≤ L') : henselizationOver κ (normValuation Ω) L ⊆ henselizationOver κ (normValuation Ω) L' := by
  rw [henselizationOver_eq_sharpClosure h, henselizationOver_eq_sharpClosure fun c hc => hle (h c hc)]
  rintro _ ⟨S, y, j, hS, rfl⟩
  obtain ⟨h1, h2⟩ := (NondegenerateZeros.isSimpleZero_iff_isNondegenerateZero S y).1 hS
  exact NondegenerateZeros.mem_sharpClosure_of_coeffs_subset_sharpClosure (L := L'.toSubfield) (L' := L.toSubfield) (fun x hx => NondegenerateZeros.mem_sharpClosure_of_mem (hle hx))
    ⟨fun i => closure_mono (fun x hx => hle hx) (h1 i), h2⟩ j

theorem eq_on_henselizationOver_of_eq_on {j j' : Ω → Ω} (hj : Continuous j) (hj' : Continuous j') (h : ∀ f ∈ L, j f = j' f) :
    ∀ x ∈ henselizationOver κ (normValuation Ω) L, j x = j' x := fun _ hx =>
  (isClosed_eq hj hj').closure_subset_iff.2 (fun f hf => h f hf) (mem_closure_of_mem_henselizationOver hx)

theorem continuous_of_norm_map_eq (j : Ω →+* Ω) (hj : ∀ z, ‖j z‖ = ‖z‖) : Continuous j :=
  (AddMonoidHomClass.isometry_of_norm j hj).continuous

theorem image_henselizationOver_subset (hκ : IsFFiniteSubfield κ) (h : ∀ c ∈ κ, c ∈ L) (htr : ∀ c : κ, c ≠ 0 → ‖(c : Ω)‖ = 1) (g : Ω ≃ₐ[k] Ω)
    (hg : ∀ z, ‖g z‖ = ‖z‖) (hl : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c ∈ κ, ‖g c - c‖ ≤ ρ)
    (hL : ∀ x ∈ L, g x ∈ henselizationOver κ (normValuation Ω) L) : g '' henselizationOver κ (normValuation Ω) L ⊆ henselizationOver κ (normValuation Ω) L := by
  obtain ⟨ρ, hρ, hl⟩ := hl
  obtain ⟨e, ⟨t⟩⟩ := IsPresentedFunction.exists_taylorDatum_of_isFFiniteField hκ
  haveI : Fact (ringChar κ).Prime := ⟨hκ.2.1⟩
  haveI : CharP κ (ringChar κ) := ringChar.charP κ
  rw [henselizationOver_eq_sharpClosure h] at hL ⊢
  refine NondegenerateZeros.image_sharpClosure_subset_of_isTwist htr t (fun b => g (t.s b) - t.s b) (fun b => ⟨?_, (hl _ (t.s b).2).trans_lt hρ⟩) g.toRingEquiv hg
    ⟨fun b => by simp, ρ, hρ, fun c => hl c c.2⟩ hL
  exact (NondegenerateZeros.sharpClosureSubfield κ L.toSubfield).sub_mem (hL _ (h _ (t.s b).2)) (NondegenerateZeros.mem_sharpClosure_of_mem (h _ (t.s b).2))

theorem norm_symm_apply_eq (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, ‖g z‖ = ‖z‖) (z : Ω) : ‖g.symm z‖ = ‖z‖ := by
  rw [← hg (g.symm z), AlgEquiv.apply_symm_apply]

theorem exists_norm_symm_sub_le_of_lt_one (g : Ω ≃ₐ[k] Ω) (hg : ∀ z, ‖g z‖ = ‖z‖) (hl : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c ∈ κ, ‖g c - c‖ ≤ ρ) :
    ∃ ρ : ℝ, ρ < 1 ∧ ∀ c ∈ κ, ‖g.symm c - c‖ ≤ ρ := by
  obtain ⟨ρ, hρ, hl⟩ := hl
  refine ⟨ρ, hρ, fun c hc => ?_⟩
  rw [← hg, map_sub, AlgEquiv.apply_symm_apply, norm_sub_rev]
  exact hl c hc

theorem image_henselizationOver_eq (hκ : IsFFiniteSubfield κ) (h : ∀ c ∈ κ, c ∈ L) (htr : ∀ c : κ, c ≠ 0 → ‖(c : Ω)‖ = 1) (g : Ω ≃ₐ[k] Ω)
    (hg : ∀ z, ‖g z‖ = ‖z‖) (hl : ∃ ρ : ℝ, ρ < 1 ∧ ∀ c ∈ κ, ‖g c - c‖ ≤ ρ)
    (hL : ∀ x ∈ L, g x ∈ henselizationOver κ (normValuation Ω) L) (hL' : ∀ x ∈ L, g.symm x ∈ henselizationOver κ (normValuation Ω) L) :
    g '' henselizationOver κ (normValuation Ω) L = henselizationOver κ (normValuation Ω) L := by
  refine le_antisymm (image_henselizationOver_subset hκ h htr g hg hl hL) fun z hz => ⟨g.symm z, ?_, by simp⟩
  exact image_henselizationOver_subset hκ h htr g.symm (norm_symm_apply_eq g hg) (exists_norm_symm_sub_le_of_lt_one g hg hl) hL' ⟨z, hz, rfl⟩

theorem apply_mem_henselizationOver_of_generators (g : Ω ≃ₐ[k] Ω) {M : IntermediateField k Ω} (S : Set Ω) (hM : ∀ x ∈ M, g x ∈ henselizationOver κ (normValuation Ω) L)
    (hS : ∀ x ∈ S, g x ∈ henselizationOver κ (normValuation Ω) L) : ∀ x ∈ M ⊔ adjoin k S, g x ∈ henselizationOver κ (normValuation Ω) L := by
  have : M ⊔ adjoin k S ≤ (sharpClosureIntermediateField κ L).comap (g : Ω →ₐ[k] Ω) := sup_le hM (adjoin_le_iff.2 hS)
  exact fun x hx => this hx

theorem exists_isPresentedFunctionWithResidue_of_mem [IsAlgClosed Ω] (hκ : IsFFiniteSubfield κ) (h : ∀ c ∈ κ, c ∈ L) (h1 : ∀ c ∈ κ, ‖c‖ ≤ 1) (hnt : ∃ x ∈ L, x ≠ 0 ∧ ‖x‖ < 1)
    (e : ℕ) {z : Ω} (hz : z ∈ henselizationOver κ (normValuation Ω) L) (hz1 : ‖z‖ = 1) :
    ∃ c : (Desingularization.restrict (normValuation Ω) L).integer, Desingularization.restrict (normValuation Ω) L (c : L) = 1 ∧
      ∃ g : (MvPolynomial (Fin e) (Desingularization.restrict (normValuation Ω) L).integer →+* Ω) → Ω,
      IsPresentedFunctionWithResidue (groundPolynomial (κ.comap (L.val : L →+* Ω)) (Desingularization.restrict (normValuation Ω) L).integer e)
        (Desingularization.HenselianFunctions.maximalIdealMvPolynomial (Desingularization.restrict (normValuation Ω) L) (Desingularization.restrict (normValuation Ω) L).integer e) g (C c) ∧
      ∀ (P : L →ₐ[k] Ω) (s : Fin e → Ω) (j : Ω →+* Ω), (∀ z, ‖j z‖ = ‖z‖) → (∀ z : L, j z = P z) →
          g (Desingularization.HenselianFunctions.evalPoint (restrictPoint P (Desingularization.restrict (normValuation Ω) L).integer) s) = j z := by
  set V := (Desingularization.restrict (normValuation Ω) L).integer
  let B : Subring Ω := V.map (L.val : L →+* Ω)
  let ε : V ≃+* B := V.equivMapOfInjective _ (L.val : L →+* Ω).injective
  have hε : ∀ b : B, (((ε.symm b : V) : L) : Ω) = b := fun b => by
    obtain ⟨r, rfl⟩ := ε.surjective b
    rw [RingEquiv.symm_apply_apply]; rfl
  have hB1 : ∀ x ∈ B, ‖x‖ ≤ 1 := by
    rintro _ ⟨r, hr, rfl⟩; exact (hr : ‖(r : Ω)‖₊ ≤ 1)
  have hmem : ∀ x (hx : x ∈ L), ‖x‖ ≤ 1 → x ∈ B := fun x hx h1 => ⟨⟨x, hx⟩, (h1 : ‖x‖₊ ≤ 1), rfl⟩
  have hκB : κ.toSubring ≤ B := fun c hc => hmem c (h c hc) (h1 c hc)
  rw [henselizationOver_eq_sharpClosure h] at hz
  obtain ⟨T, hT, hcap⟩ := sharpClosureValueFromFiniteSet Ω κ L.toSubfield h (hasUniqueSolutions κ) (fun c => h1 c c.2) hnt z hz hz1.le
  letI := algebraOfLE hκB
  obtain ⟨F, z₀, hF, hFz, hzz⟩ := hcap B (fun _ => rfl) hB1 fun x hx => hmem x (hT x hx).1 (hT x hx).2
  have hF' : IsPresentedFunctionWithResidue (groundIn κ B) (Desingularization.LogResolution.ThickLocalUniformization.normLtOneIdeal B) F z₀ := (IsPresentedFunction.groundIn_iff_overField hκ hκB fun _ => rfl).2 hF
  let α : B →+* MvPolynomial (Fin e) V := C.comp ε.symm.toRingHom
  have hγV : (κ.comap (L.val : L →+* Ω)).toSubring ≤ V := fun c hc => (h1 _ hc : ‖(c : Ω)‖₊ ≤ 1)
  refine ⟨ε.symm z₀, ?_, fun π => F (π.comp α), IsPresentedFunction.comp_ringHom α (fun x hx => ?_) (fun _ => ⟨?_, fun c hc => ?_⟩) hF',
    fun P s j hj hjP => ?_⟩
  · show ‖(((ε.symm z₀ : V) : L) : Ω)‖₊ = 1
    rw [hε]
    have : ‖(z₀ : Ω)‖ = ‖z‖ := by
      have h2 : ‖(z₀ : Ω) - z‖ < ‖z‖ := by rw [norm_sub_rev, hz1]; exact hzz
      have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h2.ne
      rw [sub_add_cancel] at this; rw [this, max_eq_right h2.le]
    exact NNReal.eq (by simpa [hz1] using this)
  · refine Ideal.subset_span ⟨ε.symm x, ?_, rfl⟩
    show ‖(((ε.symm x : V) : L) : Ω)‖₊ < 1
    rw [hε]; exact (henselValues.mem_normLtOneIdeal_iff hB1 x).1 hx
  · exact (IsPresentedFunction.isGround_groundPolynomial_iff hγV e).2 (isFFiniteSubfield_comap hκ h)
  · refine ⟨ε.symm c, ?_, rfl⟩
    show (((ε.symm c : V) : L) : Ω) ∈ κ
    rw [hε]; exact hc
  · have e1 : (Desingularization.HenselianFunctions.evalPoint (restrictPoint P V) s).comp α = j.comp B.subtype := by
      ext b
      show Desingularization.HenselianFunctions.evalPoint (restrictPoint P V) s (C (ε.symm b)) = j b
      rw [Desingularization.HenselianFunctions.evalPoint, coe_eval₂Hom, eval₂_C, ← hε b, hjP]; rfl
    show F ((Desingularization.HenselianFunctions.evalPoint (restrictPoint P V) s).comp α) = j z
    rw [e1, IsPresentedFunction.comp_isometry hF' j hj _ (henselValues.isAdmissible_normLtOneIdeal_subtype hB1), hFz]

end Desingularization.LogResolution.PushedBall.RelativeHenselization
