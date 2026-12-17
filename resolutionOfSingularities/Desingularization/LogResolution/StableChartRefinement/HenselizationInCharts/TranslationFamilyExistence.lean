import Desingularization.LogResolution.StableChartRefinement.HenselizationInCharts.UniformPolynomialLimit
open IntermediateField Cardinal MvPolynomial
open scoped NNReal
universe u

namespace Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
open Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions Desingularization.AbsorbingWords Desingularization.LogResolution.FFiniteRings.PBasisAndFrobeniusFiniteness Desingularization.LogResolution.FFiniteRings.SharpClosureProperties

variable {k : Type u} [Field k] {Ω : Type u} [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  (p : ℕ) [Fact p.Prime] [CharP Ω p] (hk : ∀ c : k, algebraMap k Ω c ∈ (⊥ : Subfield Ω)) [PerfectField k] [CompleteSpace Ω]
include p hk

theorem existsTranslationFamily : ExistsTranslationFamily k Ω := by
  classical
  intro c hB g K hK C hCG j r hR m z rz i₀ h0 hr N a j₀ hGa L hL
  have hr1 : (r : ℝ) < 1 := hR.2.1
  have hG : Desingularization.LogResolution.PushedBall.IsGaussTuple (normValuation Ω) K.val z rz := by
    have := isGaussTuple_comp_injective hGa (Fin.castAdd N) (Fin.castAdd_injective _ _)
    rwa [show Fin.append z a ∘ Fin.castAdd N = z from funext fun i => Fin.append_left _ _ i,
      show Fin.append rz 1 ∘ Fin.castAdd N = rz from funext fun i => Fin.append_left _ _ i] at this
  have ha1 : ∀ i, ‖a i‖ = 1 := fun i => by
    have := hGa.1 (Fin.natAdd m i)
    rw [Fin.append_right, Fin.append_right] at this; exact congrArg NNReal.toReal this
  have hval : PreservesValuation (normValuation Ω) L.val := fun _ => rfl
  have spec := fun {P : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Ω} (hs : ‖s‖ ≤ 1) => isTranslateByCoord_shiftAction C j r hL i₀ p hk hR h0 hr hG hP hs
  have uniq := fun {P Q Q' : L →ₐ[k] Ω} (hP : PreservesValuation (normValuation Ω) P) {s : Ω} (hs : ‖s‖ ≤ 1) (h : IsTranslateByCoord C j r hL i₀ P s Q)
    (h' : IsTranslateByCoord C j r hL i₀ P s Q') => isTranslateByCoord_unique C j r hL i₀ p hk hR h0 hG hP hs h h'
  have hneg : ∀ {s : Ω}, ‖s‖ ≤ 1 → ‖-s‖ ≤ 1 := fun h => by rwa [norm_neg]
  obtain ⟨B, hBa, hBR⟩ := hCG
  have hgR : ∀ x ∈ g, x ∈ C.R := fun x hx => by rw [← SetLike.mem_coe, hBR]; exact le_centerSubalgebra B (hBa.ground_subset x hx)
  have hgL : ∀ x ∈ g, x ∈ L := fun x hx => le_of_eq_adjoinTuple hL (C.mem_of_mem_centerRing (hgR x hx))
  have lkA : ∀ {P Q : L →ₐ[k] Ω} {s}, IsTranslateByCoord C j r hL i₀ P s Q → ∀ f : L, (f : Ω) ∈ g → ‖Q f - P f‖ ≤ r :=
    fun h f hf => h.1.1 ⟨f, hgR _ hf⟩
  have hb : ‖z i₀ * a j₀‖ ≤ r := norm_coord_mul_le r hL i₀ h0 hG hval (ha1 j₀).le
  obtain ⟨Q₀, ⟨⟨β, hβ, s1⟩, s2⟩, s3⟩ := hR.2.2.1 K.val (z i₀ * a j₀) (fun _ => rfl) (show ‖_‖₊ ≤ r from hb)
  have hL₂ : adjoinTuple K (Fin.append z a) = adjoinTuple K (Fin.append z a) := rfl
  obtain ⟨Q₂, e1, e2, e3⟩ := exists_extend_sameGraded hL₂ (fun i => by refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [hr]) hGa
    (adjoinTuple K (Fin.append z a)).val (fun _ => rfl) Q₀ s3
  obtain ⟨γ, hγ, hγQ⟩ := hB.ext _ (mk_adjoinTuple_lt hB.inf hK hL₂) Q₂ e3.norm_eq
  have γK : ∀ f : K, γ f = Q₀ f := fun f => (hγQ (inclusion (le_of_eq_adjoinTuple hL₂) f)).trans (congrArg (fun φ => φ f) e1)
  have γy : ∀ i, γ (Fin.append z a i) = Fin.append z a i := fun i => (hγQ ⟨_, mem_of_eq_adjoinTuple hL₂ i⟩).trans (e2 i)
  have γz : ∀ i, γ (z i) = z i := fun i => by simpa using γy (Fin.castAdd N i)
  have γa : ∀ i, γ (a i) = a i := fun i => by simpa using γy (Fin.natAdd m i)
  have I1 : IsTranslateByCoord C j r hL i₀ L.val (a j₀) ((γ : Ω →ₐ[k] Ω).comp L.val) := by
    have e : restrictAdjoinToCenterRing C hL ((γ : Ω →ₐ[k] Ω).comp L.val) = restrictToCenterRing C Q₀ := AlgHom.ext fun f => γK (toField C f)
    refine ⟨?_, fun i => γz i⟩
    rw [e]
    exact (isCenterRingShift_norm_radius C j p hk (norm_restrictToCenterRing_val C) (hb.trans_lt hr1) hβ (Q := restrictToCenterRing C Q₀)
      ⟨fun f => s1 (toField C f) f.2, fun i => s2 i _ rfl⟩).mono C j hb
  have E1 : (γ : Ω →ₐ[k] Ω).comp L.val = shiftAction C j r hL i₀ L.val (a j₀) := uniq hval (ha1 j₀).le I1 (spec hval (ha1 j₀).le).1
  have E2 : (γ.symm : Ω →ₐ[k] Ω).comp L.val = shiftAction C j r hL i₀ L.val (-a j₀) := by
    have h1 := (spec hval (hneg (ha1 j₀).le)).1.map C j r hL i₀ (γ : Ω →ₐ[k] Ω) hγ
    rw [show (γ : Ω →ₐ[k] Ω) (-a j₀) = -a j₀ by simp [γa]] at h1
    have h2 := I1.comp C j r hL i₀ h1
    rw [neg_add_cancel] at h2
    have h3 := uniq hval (by simp) h2 (isTranslateByCoord_zero C j r hL i₀ L.val)
    ext f
    have := congrArg (fun φ => γ.symm (φ f)) h3
    simpa using this.symm
  have hγs : ∀ x, ‖γ.symm x‖ = ‖x‖ := fun x => by rw [← hγ, AlgEquiv.apply_symm_apply]
  haveI : CharP g p := RingHom.charP g.subtype g.subtype_injective p
  have hF : IsFFinite g p := Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.frobenius_finite_of_isAffineModel hBa
  obtain ⟨e₀, ⟨t₀⟩⟩ := exists_taylorDatum p g hF
  have htr : ∀ x : g, x ≠ 0 → ‖(x : Ω)‖ = 1 := fun x hx => congrArg NNReal.toReal (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.valuation_algebraMap_eq_one_of_isAffineModel hBa x hx)
  letI := algebraOfSubfieldLE g L hgL
  haveI := adjoinTuple_of_isAffineModel hk hBa hL hgL
  haveI : CharP K p := (RingHom.charP_iff_charP K.val.toRingHom p).2 inferInstance
  have hGT : Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.IsGaussTuple (normValuation Ω) K z := ⟨fun i e => by have := hG.1 i; rw [e, map_zero] at this; exact (hr i).ne this,
    fun F d => by simp only [hG.1]; exact hG.2 F d⟩
  have hpb := (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.GaussExtensions.isPBasis_append_and_isThick_iff_of_isGaussTuple p hGT hL (le_of_eq_adjoinTuple hL) (mem_of_eq_adjoinTuple hL) _ (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.isPBasis_comp_equiv (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.finIdxEquiv C) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.isPBasis_coordInField (p := p) C))).1
  let τ : ℤ → Fin (C.r + C.c + C.s + m) → MvPolynomial (Fin 1) L := fun σ => Fin.append
    (fun i => MvPolynomial.C (inclusion (le_of_eq_adjoinTuple hL) (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInField C (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.finIdxEquiv C i))) +
      if Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.finIdxEquiv C i = Sum.inr (Sum.inl j) then MvPolynomial.C (⟨z i₀, mem_of_eq_adjoinTuple hL i₀⟩ : L) * ((σ : MvPolynomial (Fin 1) L) * X 0) else 0)
    fun i => MvPolynomial.C ⟨z i, mem_of_eq_adjoinTuple hL i⟩
  have hτ : ∀ σ P s, IsIsometricPolydiscPoint (Desingularization.restrict (normValuation Ω) L) P s → ∀ i, shiftActionRingHom hk C j r hL i₀ σ P s
      (Fin.append (fun i => inclusion (le_of_eq_adjoinTuple hL) ((Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInField C ∘ Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.finIdxEquiv C) i)) (fun i => (⟨z i, mem_of_eq_adjoinTuple hL i⟩ : L)) i) =
      eval₂ P s (τ σ i) := fun σ P s gp' i => by
    have h := (spec (preservesValuation_of_isIsometricPolydiscPoint hk σ gp').1 (preservesValuation_of_isIsometricPolydiscPoint hk σ gp').2).1
    refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · simp only [τ, Fin.append_left]
      refine (h.1.2 (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.finIdxEquiv C i)).trans ?_
      rw [← coe_eval₂Hom, map_add, eval₂Hom_C]
      split_ifs
      · rw [map_mul, map_mul, map_intCast, eval₂Hom_C, eval₂Hom_X']; rfl
      · rw [map_zero]; rfl
    · simp only [τ, Fin.append_right, eval₂_C]; exact h.2 i
  have hLc := mk_adjoinTuple_lt hB.inf hK hL
  have let1 : ∀ σ : ℤ, IsActionByPresentedFunction g L fun P s => shiftAction C j r hL i₀ P (σ * s 0) := fun σ _ hc f hf => by
    obtain ⟨s₀, hs₀⟩ := hB.gauss L hLc 1 (fun _ => 1) fun _ => one_pos
    have hz0 : ‖z i₀‖ = r := congrArg NNReal.toReal ((hG.1 i₀).trans h0)
    obtain ⟨c₀, h1, G, h2, h3⟩ := existsHenselFactorOfAction p e₀ g t₀ L (Desingularization.restrict (normValuation Ω) L) (fun x => Subtype.ext (hc x)) hF
      ⟨⟨z i₀, mem_of_eq_adjoinTuple hL i₀⟩, fun e => hGT.1 i₀ (congrArg Subtype.val e), normValuation_lt_iff.2 (hz0.trans_lt hr1)⟩ _ _ hpb Ω 1
      (shiftActionRingHom hk C j r hL i₀ σ) (τ σ) ⊤ (fun f => ⟨f, trivial, 1, trivial, one_ne_zero, by simp⟩)
      ⟨L.val, s₀, ⟨fun _ => rfl, fun i => (congrArg NNReal.toReal (hs₀.1 i)).le⟩, fun q d => by
        simpa using norm_coeff_mul_prod_pow_le_norm_eval₂ hs₀ q d⟩ (hτ σ)
      (fun P s gp' => ⟨r, hr1, fun x => lkA (spec (preservesValuation_of_isIsometricPolydiscPoint hk σ gp').1 (preservesValuation_of_isIsometricPolydiscPoint hk σ gp').2).1 _ x.2⟩)
      (fun f _ => (isUniformPolynomialLimit_and_isUniformlyGradedTrivial p hk C j r hL i₀ hR h0 hr hG hB hK σ f).1)
      (fun f _ => (isUniformPolynomialLimit_and_isUniformlyGradedTrivial p hk C j r hL i₀ hR h0 hr hG hB hK σ f).2) f hf
    exact ⟨c₀, h1, G, h2, fun P s hP hs => h3 P s ⟨fun f => congrArg NNReal.toReal (hP f), hs⟩⟩
  have hM : adjoinTuple L a = adjoinTuple L a := rfl
  have hgM : g ≤ (adjoinTuple L a).toSubfield := fun x hx => le_of_eq_adjoinTuple hM (hgL x hx)
  have evM : ∀ q : MvPolynomial (Fin 1) L, eval₂ (L.val : L →+* Ω) ![a j₀] q ∈ adjoinTuple L a := fun q => by
    induction q using MvPolynomial.induction_on with
    | C x => simpa using le_of_eq_adjoinTuple hM x.2
    | add F G hF hG => rw [eval₂_add]; exact add_mem hF hG
    | mul_X F i hF =>
      rw [eval₂_mul, eval₂_X]; exact mul_mem hF (by rw [Subsingleton.elim i 0]; exact mem_of_eq_adjoinTuple hM j₀)
  have gv : IsIsometricPolydiscPoint (Desingularization.restrict (normValuation Ω) L) (L.val : L →+* Ω) ![a j₀] := ⟨fun _ => rfl, fun i => by
    rw [Subsingleton.elim i 0]; exact (ha1 j₀).le⟩
  have step : ∀ (δ : Ω ≃ₐ[k] Ω) (σ : ℤ), (∀ x, ‖δ x‖ = ‖x‖) → (∀ i, δ (a i) = a i) →
      (δ : Ω →ₐ[k] Ω).comp L.val = shiftAction C j r hL i₀ L.val (σ * a j₀) →
      δ '' HenselianFunctions.sharpClosure g (adjoinTuple L a).toSubfield ⊆ HenselianFunctions.sharpClosure g (adjoinTuple L a).toSubfield := fun δ σ hδ hδa E => by
    have ER : ∀ f : L, shiftActionRingHom hk C j r hL i₀ σ (L.val : L →+* Ω) ![a j₀] f = δ f := fun f =>
      (congrArg (fun φ => φ f) E).symm
    have lk : ∀ x : g, ‖δ x - x‖ ≤ r := fun x => by
      rw [← ER ⟨x, hgL x x.2⟩]; exact lkA (spec (preservesValuation_of_isIsometricPolydiscPoint hk σ gv).1 (preservesValuation_of_isIsometricPolydiscPoint hk σ gv).2).1 ⟨x, hgL x x.2⟩ x.2
    have hZ := mapMemSharpClosureOfPBasis p e₀ Ω g (adjoinTuple L a).toSubfield t₀ L hgM htr hF _ _ hpb
      (shiftActionRingHom hk C j r hL i₀ σ (L.val : L →+* Ω) ![a j₀]) r hr1 (fun x => by rw [ER]; exact lk x)
      (fun x => Metric.mem_closure_iff.2 fun ε hε => by
        obtain ⟨q, hq⟩ := (isUniformPolynomialLimit_and_isUniformlyGradedTrivial p hk C j r hL i₀ hR h0 hr hG hB hK σ x).1 (ε / 2) (half_pos hε)
        exact ⟨_, evM q, by rw [dist_eq_norm]; exact (hq _ _ gv).trans_lt (half_lt_self hε)⟩)
      (fun i => by rw [hτ σ _ _ gv]; exact NondegenerateZeros.mem_sharpClosure_of_mem (evM _))
    have hZ' : ∀ x : L, δ x ∈ NondegenerateZeros.sharpClosureSubfield g (adjoinTuple L a).toSubfield := fun x => ER x ▸ hZ x
    refine NondegenerateZeros.image_sharpClosure_subset_of_isTwist htr t₀ (fun b => δ (t₀.s b) - t₀.s b) (fun b => ⟨sub_mem (hZ' ⟨t₀.s b, hgL _ (t₀.s b).2⟩)
      (show _ ∈ NondegenerateZeros.sharpClosureSubfield g _ from NondegenerateZeros.mem_sharpClosure_of_mem (hgM (t₀.s b).2)), (lk _).trans_lt hr1⟩) δ.toRingEquiv hδ
      ⟨fun b => by simp, r, hr1, lk⟩ fun x hx => ?_
    have poly : ∀ F, δ (aevalTuple hM F) ∈ NondegenerateZeros.sharpClosureSubfield g (adjoinTuple L a).toSubfield := fun F => by
      rw [coe_aevalTuple]
      induction F using MvPolynomial.induction_on with
      | C y => simpa using hZ' y
      | add F G hF hG => rw [eval₂_add, map_add]; exact add_mem hF hG
      | mul_X F i hF =>
        rw [eval₂_mul, eval₂_X, map_mul, hδa]; exact mul_mem hF (show _ ∈ NondegenerateZeros.sharpClosureSubfield g _ from NondegenerateZeros.mem_sharpClosure_of_mem (mem_of_eq_adjoinTuple hM i))
    obtain ⟨F, G, -, e⟩ := exists_eq_aevalTuple_div hM ⟨x, hx⟩
    have e' : x = aevalTuple hM F / aevalTuple hM G := by simpa using congrArg Subtype.val e
    show δ x ∈ NondegenerateZeros.sharpClosureSubfield g _
    rw [e', map_div₀]; exact div_mem (poly F) (poly G)
  have mv : ∀ (b : Bool) a' Q Q', PreservesValuation (normValuation Ω) Q → IsTransportByAutomorphism γ a b a' Q Q' → ‖a' j₀‖ ≤ 1 ∧
      Q' = shiftAction C j r hL i₀ Q (if b then a' j₀ else -a' j₀) := by
    rintro b a' Q Q' hQ ⟨J, hJ, h1, h2, h3⟩
    have n1 : ‖a' j₀‖ ≤ 1 := by rw [← h2, hJ]; exact (ha1 j₀).le
    have eQ : (J : Ω →ₐ[k] Ω).comp L.val = Q := AlgHom.ext h1
    refine ⟨n1, ?_⟩
    cases b
    · have := (spec hval (hneg (ha1 j₀).le)).1.map C j r hL i₀ (J : Ω →ₐ[k] Ω) hJ
      rw [eQ, ← E2, show (J : Ω →ₐ[k] Ω) (-a j₀) = -a' j₀ by simp [h2]] at this
      exact uniq hQ (hneg n1) (by convert this using 1; exact AlgHom.ext h3) (spec hQ (hneg n1)).1
    · have := I1.map C j r hL i₀ (J : Ω →ₐ[k] Ω) hJ
      rw [eQ, show (J : Ω →ₐ[k] Ω) (a j₀) = a' j₀ from h2 j₀] at this
      exact uniq hQ n1 (by convert this using 1; exact AlgHom.ext h3) (spec hQ n1).1
  have addF : ∀ P s t, PreservesValuation (normValuation Ω) P → ‖s‖ ≤ 1 → ‖t‖ ≤ 1 →
      shiftAction C j r hL i₀ (shiftAction C j r hL i₀ P t) s = shiftAction C j r hL i₀ P (s + t) := fun P s t hP hs ht =>
    have hst : ‖s + t‖ ≤ 1 := (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hs ht)
    uniq hP hst ((spec hP ht).1.comp C j r hL i₀ (spec (preservesValuation_of_sameGraded hP (spec hP ht).2) hs).1) (spec hP hst).1
  have zer : ∀ P, PreservesValuation (normValuation Ω) P → shiftAction C j r hL i₀ P 0 = P := fun P hP =>
    uniq hP (by simp) (spec hP (by simp)).1 (isTranslateByCoord_zero C j r hL i₀ P)
  refine ⟨{
      γ := γ, iso := hγ, map_tuple := γa
      hens_eq := ?_
      linked := ⟨r, hr1, fun x hx => lkA I1 ⟨x, hgL x hx⟩ hx⟩
      act := fun P s => shiftAction C j r hL i₀ P (s 0)
      acti := fun P s => shiftAction C j r hL i₀ P (-s 0)
      hf := by have h := @let1 1; simp only [Int.cast_one, one_mul] at h; exact @h
      hfi := by have h := @let1 (-1); simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul] at h; exact @h
      lk := ⟨r, hr1, fun P s hP hs f hf => ⟨lkA (spec hP (hs 0)).1 f hf, lkA (spec hP (hneg (hs 0))).1 f hf⟩⟩
      act_eq := fun b a' Q Q' hQ h => by rw [(mv b a' Q Q' hQ h).2]; cases b <;> rfl
      gr := fun P s hP hs => (spec hP (hs 0)).2
      gri := fun P s hP hs => (spec hP (hneg (hs 0))).2
      inv := fun P s hP hs => ⟨by rw [addF P _ _ hP (hneg (hs 0)) (hs 0), neg_add_cancel, zer P hP],
        by rw [addF P _ _ hP (hs 0) (hneg (hs 0)), add_neg_cancel, zer P hP]⟩
      add := fun P s t hP hs ht => addF P s t hP hs ht
      ne := ?_
      grp := fun a' a'' Q₁ Q₂ Q₃ h1 h2 h3 => ?_
      grTrivial := fun f hf h => ?_ }, γz, fun i => ?_⟩
  · unfold henselizationOver
    rw [inf_eq_left.2 hgM]
    refine (step γ 1 hγ γa (by simpa using E1)).antisymm fun x hx => ⟨γ.symm x, step γ.symm (-1) hγs
      (fun i => by rw [AlgEquiv.symm_apply_eq, γa]) (by simpa using E2) ⟨x, hx, rfl⟩, by simp⟩
  · rintro ⟨θ, hθ, h⟩
    refine hR.2.2.2 K.val (z i₀ * a j₀) Q₀ (fun _ => rfl) ⟨fun i => ?_, fun F d => ?_⟩ ⟨⟨β, hβ, s1⟩, s2⟩ ⟨θ, hθ, fun f => ?_⟩
    · rw [Subsingleton.elim i 0]; refine NNReal.eq ?_
      show ‖z i₀ * a j₀‖ = r
      rw [norm_mul, ha1, mul_one]; exact congrArg NNReal.toReal ((hG.1 i₀).trans h0)
    · let u : Fin (m + N) := Fin.castAdd N i₀
      let v : Fin (m + N) := Fin.natAdd m j₀
      have huv : u ≠ v := fun e => by have := congrArg Fin.val e; simp [u, v] at this; omega
      let D : (Fin 1 →₀ ℕ) → (Fin (m + N) →₀ ℕ) := fun d => Finsupp.single u (d 0) + Finsupp.single v (d 0)
      have hD : Function.Injective D := fun d d' e => by
        refine Finsupp.ext fun i => ?_
        rw [Subsingleton.elim i 0]; simpa [D, huv.symm, huv] using congrArg (fun x => x u) e
      have hpr : ∀ {M : Type u} [CommMonoid M] (y : Fin (m + N) → M) d, ∏ i, y i ^ D d i = (y u * y v) ^ d 0 := fun y d => by
        simp only [D, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib, mul_pow]
        rw [Finset.prod_eq_single u (fun i _ hi => by simp [hi]) (by simp),
          Finset.prod_eq_single v (fun i _ hi => by simp [hi]) (by simp)]; simp
      have h2 := norm_coeff_mul_prod_pow_le_norm_eval₂ hGa (∑ d' ∈ F.support, monomial (D d') (F.coeff d')) (D d)
      have c1 : (∑ d' ∈ F.support, monomial (D d') (F.coeff d')).coeff (D d) = F.coeff d := by
        simp only [coeff_sum, coeff_monomial, hD.eq_iff, Finset.sum_ite_eq']
        split_ifs with hd
        · rfl
        · exact (notMem_support_iff.1 hd).symm
      have c2 : eval₂ (K.val : K →+* Ω) (Fin.append z a) (∑ d' ∈ F.support, monomial (D d') (F.coeff d')) =
          eval₂ (K.val : K →+* Ω) ![z i₀ * a j₀] F := by
        rw [eval₂_sum, eval₂_eq' _ _ F]
        refine Finset.sum_congr rfl fun d' _ => ?_
        rw [eval₂_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), hpr]; simp [u, v]
      have c3 : ∏ i, ((Fin.append rz 1 i : ℝ≥0) : ℝ) ^ D d i = (r : ℝ) ^ d 0 := by
        simp only [D, Finsupp.add_apply, pow_add, Finset.prod_mul_distrib]
        rw [Finset.prod_eq_single u (fun i _ hi => by simp [hi]) (by simp),
          Finset.prod_eq_single v (fun i _ hi => by simp [hi]) (by simp)]; simp [u, v, h0]
      rw [c1, c2, c3] at h2
      rw [← NNReal.coe_le_coe]; simpa [coe_normValuation] using h2
    · have := h (inclusion (le_of_eq_adjoinTuple hL) f)
      simp only [Matrix.cons_val_zero] at this
      rw [← E1] at this; rw [← γK]; exact this
  · obtain ⟨n1, rfl⟩ := mv true a' _ _ hval h1
    obtain ⟨n2, rfl⟩ := mv true a'' _ _ (preservesValuation_of_sameGraded hval (spec hval n1).2) h2
    obtain ⟨-, rfl⟩ := mv true _ _ _ hval h3
    simp only [if_true]
    rw [addF _ _ _ hval n2 n1]
    exact ⟨0, one_pos, fun f => by simp [add_comm]⟩
  · have := (spec hval (ha1 j₀).le).2 ⟨f, hf⟩ fun e => h (congrArg Subtype.val e)
    rw [← E1] at this; exact this
  · exact (γK (Desingularization.LogResolution.LocalUniformizationCharts.LocalUniformizationCharts.coordInField C i)).trans (s2 i _ rfl)

end Desingularization.LogResolution.ThickLocalUniformization.TranslationFamilies
