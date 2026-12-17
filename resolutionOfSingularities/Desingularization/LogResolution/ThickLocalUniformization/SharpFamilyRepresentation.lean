import Desingularization.LogResolution.ThickLocalUniformization.RepresentingFamilyDefs
import Desingularization.LogResolution.ThickLocalUniformization.FormalGroupLaw
import Desingularization.LogResolution.ThickLocalUniformization.TaylorDatum
open MvPowerSeries
namespace Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
open Desingularization.LogResolution.FFiniteRings.PDegree.LocalCubeCharts Desingularization.LogResolution.FFiniteRings.PDegree.GlobalPresentations Desingularization.LogResolution.FFiniteRings.PDegree.BirationalSubalgebras Desingularization.LogResolution.FFiniteRings.PDegree.BallFamilies Desingularization.LogResolution.LocalMonomialization Desingularization.LogResolution.PushedBall Desingularization.HenselianFunctions
universe u
section
variable {k K Ω : Type u} [Field k] [Field K] [Algebra k K] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
  {η : SeminormPoint k K} {P : K →ₐ[k] Ω} {R₀ S : Subalgebra k K} {p : LocalPresentation k K}

theorem isGaussPoint_of_isGaussTuple {k' : Type u} [Field k'] [Algebra k' Ω] {L : IntermediateField k' Ω} {N : ℕ} {a : Fin N → Ω} (Q : K →+* Ω)
    (hL : ∀ f, Q f ∈ L) (hg : IsGaussTuple (normValuation Ω) L.val a 1) : IsGaussPoint Q a := by
  refine ⟨fun i => ?_, fun F d => ?_⟩
  · have := hg.1 i
    simp only [NormedField.valuation_apply, Pi.one_apply] at this
    rw [← coe_nnnorm, this, NNReal.coe_one]
  · let PL : K →+* L := RingHom.codRestrict Q L hL
    have := hg.2 (MvPolynomial.map PL F) d
    rw [MvPolynomial.eval₂_map, MvPolynomial.coeff_map] at this
    simp only [NormedField.valuation_apply, Pi.one_apply, one_pow, Finset.prod_const_one, mul_one] at this
    exact this

theorem isBoundedConstantCoeffSection_expansion (hP : IsIsometricEmbedding η P) (hF : IsFamily η R₀ S p) : IsBoundedConstantCoeffSection (P : K →+* Ω) (p.τ : K →+* MvPowerSeries (Fin p.N) K) :=
  ⟨p.id0, fun f d => by
    have := (hF.isInvariantUnderUnitPolydisc f (by rw [hP.1]; trivial)).2 d
    simp only [radiusPow, Finsupp.prod, one_pow, Finset.prod_const_one, mul_one] at this
    rw [← hP.2, ← hP.2] at this; exact this⟩

theorem coeffsBoundedBy_one_of_hasCoeffsIn (hP : IsIsometricEmbedding η P) (hc : η.HasCenterOn R₀) (hS : S ≤ R₀) {σ : Type} {G : MvPowerSeries σ K} (h : HasCoeffsIn S G) :
    CoeffsBoundedBy (P : K →+* Ω) G 1 := fun d => by
  have := (hc.2 _ (hS (h d))).1
  rwa [← hP.2] at this

theorem exists_ringHom_hasValueAt_expansion [CompleteSpace Ω] (hP : IsIsometricEmbedding η P) (hc : η.HasCenterOn R₀) (hF : IsFamily η R₀ S p) {b : Fin p.N → Ω}
    (hg : IsGaussPoint (P : K →+* Ω) b) : ∃ χ : K →+* Ω, ∀ f, HasValueAt (P : K →+* Ω) b (p.τ f) (χ f) := by
  obtain ⟨hS, -, ⟨t, -, ht, hrat, -⟩, -⟩ := hF.car
  have ht1 : ‖P t‖ < 1 := by rw [hP.2]; exact ((hc.2 t ht.1).2).2 ht.2
  have key : ∀ f ∈ S, ∃ z, HasValueAt (P : K →+* Ω) b (p.τ f) z := fun f hf =>
    exists_hasValueAt_of_approx_quotients hg ⟨_, (isBoundedConstantCoeffSection_expansion hP hF).bounded_apply f⟩ fun ε hε => by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε ht1
      obtain ⟨h, Q, G, h1, -, h3, h4, h5⟩ := hrat f hf n
      refine ⟨h, Q, _, _, HasValueAt.coe_mvPolynomial h, HasValueAt.coe_mvPolynomial Q, coeffsBoundedBy_one_of_hasCoeffsIn hP hc hS fun d => by rw [MvPolynomial.coeff_coe]; exact h1 d,
        by rw [constantCoeff_coe_mvPolynomial, h3], ?_⟩
      rw [mul_comm, h5]
      exact (CoeffsBoundedBy.of_norm_C_le _ (by rw [map_pow, norm_pow]; exact hn.le)).mul_of_coeffsBoundedBy_one_right (coeffsBoundedBy_one_of_hasCoeffsIn hP hc hS h4)
  refine (isBoundedConstantCoeffSection_expansion hP hF).exists_ringHom_hasValueAt hg fun f => ?_
  obtain ⟨x, hx, y, hy, h0, rfl⟩ := hF.frac f
  exact ⟨x, y, h0, rfl, key x hx, key y hy⟩

theorem approxRepresents_of_hasValueAt (hP : IsIsometricEmbedding η P) {σ : Type} {b : σ → Ω} {τ : K → MvPowerSeries σ K} {g : Ω ≃+* Ω}
    (h : ∀ f, HasValueAt (P : K →+* Ω) b (τ f) (g (P f))) : ApproxRepresents η P b τ g := fun f ε hε => by
  obtain ⟨N, Q, h1, -, h3, h4⟩ := (h f).2 ε hε
  exact ⟨N, Q, h1, fun d => by rw [← hP.2]; exact h3 d, h4⟩

theorem hasValueAt_of_approxRepresents [CompleteSpace Ω] (hP : IsIsometricEmbedding η P) (hc : η.HasCenterOn R₀) (hF : IsFamily η R₀ S p) {b : Fin p.N → Ω}
    (hg : IsGaussPoint (P : K →+* Ω) b) {g : Ω ≃+* Ω} (h : ApproxRepresents η P b p.τ g) (f : K) : HasValueAt (P : K →+* Ω) b (p.τ f) (g (P f)) := by
  obtain ⟨χ, hχ⟩ := exists_ringHom_hasValueAt_expansion hP hc hF hg
  rw [(hχ f).eq_of_approx hg (z' := g (P f)) fun ε hε => by
    obtain ⟨N, Q, h1, h3, h4⟩ := h f ε hε
    exact ⟨N, Q, h1, fun d => by have := h3 d; rwa [← hP.2] at this, h4⟩]
  exact hχ f

theorem mapCoeffsToSumHom_expansion_eq_subst_formalGroupLaw (hF : IsFamily η R₀ S p) (f : K) :
    mapCoeffsToSumHom (p.τ : K →+* MvPowerSeries (Fin p.N) K) (p.τ f) = subst (formalGroupLaw p.T p.ε) (p.τ f) := hF.grp f

theorem hasValueAt_inverseMove_symm [CompleteSpace Ω] (hP : IsIsometricEmbedding η P) (hF : IsFamily η R₀ S p) {b : Fin p.N → Ω} (hg : IsGaussPoint (P : K →+* Ω) b)
    {g : Ω ≃+* Ω} (hi : ∀ z, ‖g z‖ = ‖z‖) (hb : ∀ i, g (b i) = b i) (hv : ∀ f, HasValueAt (P : K →+* Ω) b (p.τ f) (g (P f)))
    (f : K) : HasValueAt (P : K →+* Ω) b (inverseMove p f) (g.symm (P f)) := by
  have hT : ‖(P : K →+* Ω) p.T‖ ≤ 1 := by have := hF.T_le; rwa [← hP.2] at this
  have hgT : g (P p.T) = P p.T := (hv p.T).unique hg (by rw [p.apply_radius]; exact HasValueAt.hasValueAt_C p.T)
  obtain ⟨z, h1, h2⟩ := (isBoundedConstantCoeffSection_expansion hP hF).exists_hasValueAt_subst_formalGroupInverse hg hT (mapCoeffsToSumHom_expansion_eq_subst_formalGroupLaw hF) g.toRingHom hi hb hgT hv f
  rw [show g.symm (P f) = z from (g.symm_apply_eq).2 h1.symm]; exact h2

theorem mem_subfield_of_isRationalModulo {σ σ' : Type} {Q : K →+* Ω} {b : σ' → Ω} (hg : IsGaussPoint Q b) {Φ : MvPowerSeries σ K →+* MvPowerSeries σ' K}
    {w : σ → Ω} (T : IsBoundedSeriesHomWithValues Q b Φ (evalHom Q w)) {F : MvPowerSeries σ K} {z : Ω} (hz : HasValueAt Q b (Φ F) z)
    (hr : IsRationalModulo (Set.univ : Set K) 0 F) (L : Subfield Ω) (hQ : ∀ f, Q f ∈ L) (hw : ∀ i, w i ∈ L) : z ∈ L := by
  obtain ⟨h, N, G, -, -, h3, -, h5⟩ := hr
  rw [map_zero, zero_mul, sub_eq_zero] at h5
  have hL : ∀ A : MvPolynomial σ K, evalHom Q w A ∈ L := fun A => by
    induction A using MvPolynomial.induction_on with
    | C a => simpa [evalHom] using hQ a
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | mul_X p i hp => rw [map_mul]; exact mul_mem hp (by simpa [evalHom] using hw i)
  have e1 : evalHom Q w h * z = evalHom Q w N := ((T.val h).mul hg.1 hz).unique hg (by rw [← map_mul, h5]; exact T.val N)
  have h0 : evalHom Q w h ≠ 0 := fun h0 => by
    have := (T.val h).coeffsBoundedBy_norm hg 0
    rw [coeff_zero_eq_constantCoeff_apply, T.c0, h3, h0, map_one, norm_one, norm_zero] at this
    exact absurd this (by norm_num)
  rw [show z = evalHom Q w N / evalHom Q w h by rw [← e1]; field_simp]
  exact div_mem (hL N) (hL h)
end

variable (k : Type u) [Field k] [Desingularization.LogResolution.FFiniteCharPos k]

theorem existsIsometricAutomorphismRepresenting : ExistsIsometricAutomorphismRepresenting k := by
  intro K _ _ Ω _ _ _ _ N c η P L a R₀ S p e hB hcard hP hL hg hc hF
  have ga : IsGaussPoint (P : K →+* Ω) a := isGaussPoint_of_isGaussTuple _ (fun f => (hL _).2 ⟨f, rfl⟩) hg
  obtain ⟨χ, hχ⟩ := exists_ringHom_hasValueAt_expansion hP hc hF (ga.comp_embedding e)
  obtain ⟨M, s, hM, hs, hsQ⟩ := exists_small_subfield_isometry_extension ga (χ := χ)
    (((isBoundedConstantCoeffSection_expansion hP hF).comp_rename e).norm_evalHom_eq ga fun f => HasValueAt.rename ga.1 e (hχ f))
  obtain ⟨j, hj, hjs⟩ := hB M (hM.trans_lt hcard) s hs
  have hjQ : ∀ Q, j (evalHom (P : K →+* Ω) a Q) = evalHom χ a Q := fun Q => by
    obtain ⟨h, h'⟩ := hsQ Q
    rw [← h']; exact hjs ⟨_, h⟩
  have hjP : ∀ f, j (P f) = χ f := fun f => by simpa [evalHom] using hjQ (MvPolynomial.C f)
  refine ⟨j, hj, fun i => by simpa [evalHom] using hjQ (MvPolynomial.X i), ?_, approxRepresents_of_hasValueAt hP fun f => by rw [hjP]; exact hχ f⟩
  obtain ⟨hS, -, ⟨t, -, ht, -, hkt⟩, -⟩ := hF.car
  refine ⟨‖P t‖, by rw [hP.2]; exact ((hc.2 t ht.1).2).2 ht.2, fun x => ?_⟩
  obtain ⟨G, hG, hG'⟩ := hkt x
  rw [← P.commutes, hjP]
  exact ((hχ _).sub (ga.comp_embedding e).1 (HasValueAt.hasValueAt_C _)).norm_le (ga.comp_embedding e)
    (by rw [hG']; exact (CoeffsBoundedBy.of_norm_C_le t le_rfl).mul_of_coeffsBoundedBy_one_right (coeffsBoundedBy_one_of_hasCoeffsIn hP hc hS hG))

theorem satisfiesGroupLawOfRepresents : SatisfiesGroupLawOfRepresents k := by
  classical
  intro K _ _ Ω _ _ _ _ N η P L a R₀ S p e g hP hL hg hc hF hR
  have hPL : ∀ f, P f ∈ overPrimeSubfield L := fun f => (hL _).2 ⟨f, rfl⟩
  have ga : IsGaussPoint (P : K →+* Ω) a := isGaussPoint_of_isGaussTuple _ (fun f => (hL _).2 ⟨f, rfl⟩) hg
  have hv := hasValueAt_of_approxRepresents hP hc hF (ga.comp_embedding e) hR
  have hT : ‖(P : K →+* Ω) p.T‖ ≤ 1 := by have := hF.T_le; rwa [← hP.2] at this
  let c : Fin N → overPrimeSubfield L := fun i => if ∃ j, e j = i ∧ p.ε j = true then ⟨P p.T, hPL _⟩ else 0
  have hce : ∀ j, (c (e j) : Ω) = if p.ε j then P p.T else 0 := fun j => by
    by_cases h : p.ε j = true
    · simp only [c]; rw [if_pos ⟨j, rfl, h⟩, if_pos h]
    · simp only [c]
      rw [if_neg (by rintro ⟨j', h1, h2⟩; exact h (e.injective h1 ▸ h2)), if_neg h]; rfl
  refine ⟨c, fun i => ?_, ?_⟩
  · simp only [c]; split_ifs
    · exact hT
    · simp
  rintro a' a'' hg' Q₁ Q₂ Q₃ ⟨j₁, i₁, k₁, l₁, m₁⟩ ⟨j₂, i₂, k₂, l₂, m₂⟩ ⟨j₃, i₃, k₃, l₃, m₃⟩
  simp only [if_true] at m₁ m₂ m₃
  have gb : IsGaussPoint (P : K →+* Ω) (Sum.elim (fun i => a' (e i)) fun i => a'' (e i)) := by
    have := (isGaussPoint_of_isGaussTuple (P : K →+* Ω) hPL hg').comp_embedding ((e.sumMap e).trans finSumFinEquiv.toEmbedding)
    convert this using 1
    funext i
    rcases i with i | i
    · exact (Fin.append_left a' a'' (e i)).symm
    · exact (Fin.append_right a' a'' (e i)).symm
  let χ : K →+* Ω := j₁.toRingHom.comp (g.toRingHom.comp (P : K →+* Ω))
  have hχ : ∀ f, HasValueAt (P : K →+* Ω) (fun i => a' (e i)) (p.τ f) (χ f) := fun f => by
    have := (hv f).map_isometry j₁.toRingHom i₁ fun f => k₁ ⟨P f, hPL f⟩
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, l₁] at this
    exact this
  have e₂ : j₂.toRingHom.comp (evalHom (P : K →+* Ω) fun i => a (e i)) = evalHom χ fun i => a'' (e i) :=
    MvPolynomial.ringHom_ext (fun x => by
      have := (k₂ ⟨P x, hPL x⟩).trans (m₁ ⟨P x, hPL x⟩)
      simpa [evalHom, χ] using this) (fun i => by simp [evalHom, l₂])
  refine ⟨0, zero_lt_one, fun z => ?_⟩
  obtain ⟨f, hf⟩ := (hL z).1 z.2
  have v₂ := ((isBoundedConstantCoeffSection_expansion hP hF).isBoundedSeriesHomWithValues_mapCoeffsToSumHom gb.1 hχ).hasValueAt_of_approx (F := p.τ f) (z := j₂ (g (P f))) gb.1 (hv f).1 fun ε hε => by
    obtain ⟨M, Q, h1, h2, h3, h4⟩ := (hv f).2 ε hε
    refine ⟨M, Q, h1, h2, h3, ?_⟩
    rw [← i₂, map_sub, map_mul] at h4
    rw [← e₂]; exact h4
  have v₃ : HasValueAt (P : K →+* Ω) (Sum.elim (fun i => a' (e i)) fun i => a'' (e i)) (subst (formalGroupLaw p.T p.ε) (p.τ f))
      (j₃ (g (P f))) := by
    refine HasValueAt.subst gb.1 constantCoeff_formalGroupLaw (formalGroupLaw_coeffsBoundedBy_one hT) (formalGroupLaw_hasValueAt gb.1) ?_
    have := (hv f).map_isometry j₃.toRingHom i₃ fun f => k₃ ⟨P f, hPL f⟩
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, l₃, hce] at this
    exact this
  rw [mapCoeffsToSumHom_expansion_eq_subst_formalGroupLaw hF] at v₂
  rw [m₂, m₃, ← hf, v₂.unique gb v₃]; simp

theorem preservesSharpClosureOfRepresents : PreservesSharpClosureOfRepresents k := by
  intro K _ _ Ω _ _ _ _ N η P L a R₀ S p e g hP hL hft hg hc hF hi ha hl hR
  have ga : IsGaussPoint (P : K →+* Ω) a := isGaussPoint_of_isGaussTuple _ (fun f => (hL _).2 ⟨f, rfl⟩) hg
  have gb := ga.comp_embedding e
  have hv := hasValueAt_of_approxRepresents hP hc hF gb hR
  have hw := hasValueAt_inverseMove_symm hP hF gb hi (fun i => ha _) hv
  have hT : ‖(P : K →+* Ω) p.T‖ ≤ 1 := by have := hF.T_le; rwa [← hP.2] at this
  set L' := (adjoinTuple L a).toSubfield with hL'
  have hPL : ∀ f, P f ∈ L' := fun f => (le_sup_left : L ≤ adjoinTuple L a) ((hL _).2 ⟨f, rfl⟩)
  have haL : ∀ i, a i ∈ L' := fun i =>
    (le_sup_right : _ ≤ adjoinTuple L a) (IntermediateField.subset_adjoin k _ ⟨i, rfl⟩)
  have hcl : L' = Subfield.closure (Set.range P ∪ Set.range a) := by
    refine le_antisymm ?_ (Subfield.closure_le.2 (by rintro _ (⟨f, rfl⟩ | ⟨i, rfl⟩); exacts [hPL f, haL i]))
    let E := (Subfield.closure (Set.range P ∪ Set.range a)).toIntermediateField (K := k) fun x =>
      Subfield.subset_closure (Or.inl ⟨algebraMap k K x, P.commutes x⟩)
    have : adjoinTuple L a ≤ E := sup_le (fun z hz => Subfield.subset_closure (Or.inl ((hL z).1 hz)))
      (IntermediateField.adjoin_le_iff.2 fun z hz => Subfield.subset_closure (Or.inr hz))
    exact this
  have htr : ∀ c : k, ‖algebraMap k Ω c‖ ≤ 1 := fun c => by rw [← P.commutes, hP.2]; exact η.triv c
  obtain ⟨S₀, ⟨-, -, hS₀⟩, hrat⟩ := hF.car.2.2.2
  have hS₁ : ∀ f, f ∈ Subring.closure ({x | ∃ g, x = g ^ ringExpChar K} ∪ S₀) := fun f => by
    simpa using hS₀ f trivial
  have T0 := isBoundedSeriesHomWithValues_substRingHom (P := (P : K →+* Ω)) gb.1 (c := X) (fun i => by simp) (fun i => CoeffsBoundedBy.coeffsBoundedBy_one_X i) (fun i => HasValueAt.hasValueAt_X i)
  have T1 := isBoundedSeriesHomWithValues_substRingHom gb.1 constantCoeff_formalGroupInverse (formalGroupInverse_coeffsBoundedBy_one (ε := p.ε) hT) (formalGroupInverse_hasValueAt gb hT)
  have h1 := image_sharpClosure_subset P htr L' _ hcl g hi (by rintro _ ⟨i, rfl⟩; exact ha i) hl
    (fun f => (hv f).mem_closure gb L' hPL fun i => haL _) S₀ hS₁ fun f hf =>
      mem_subfield_of_isRationalModulo gb T0 (by rw [substRingHom_apply, subst_self]; exact hv f) (hrat f hf) L' hPL fun i => haL _
  have hi' : ∀ z, ‖g.symm z‖ = ‖z‖ := fun z => by rw [← hi, g.apply_symm_apply]
  have h2 := image_sharpClosure_subset P htr L' _ hcl g.symm hi' (by rintro _ ⟨i, rfl⟩; exact g.symm_apply_eq.2 (ha i).symm)
    (hl.imp fun ρ h => ⟨h.1, fun c => by rw [← hi, map_sub, g.apply_symm_apply, norm_sub_rev]; exact h.2 c⟩)
    (fun f => (hw f).mem_closure gb L' hPL fun i => haL _) S₀ hS₁ fun f hf =>
      mem_subfield_of_isRationalModulo gb T1 (by rw [substRingHom_apply]; exact hw f) (hrat f hf) L' hPL fun i => by
        split_ifs
        exacts [div_mem (neg_mem (haL _)) (add_mem (one_mem _) (mul_mem (hPL _) (haL _))), neg_mem (haL _)]
  exact h1.antisymm fun z hz => ⟨g.symm z, h2 ⟨z, hz, rfl⟩, g.apply_symm_apply z⟩

end Desingularization.LogResolution.ThickLocalUniformization.SharpClosureRepresentation
