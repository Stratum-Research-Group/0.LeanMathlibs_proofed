import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.GaussPointStability.CenterEvaluation
namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EvaluationOnCenter
universe u

theorem span_untiltGenerator_eq_span_definingEquation_of_isChartLift {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] {p : ℕ} [Fact p.Prime] {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}
    {π : IdealSheaf k K'} {U : PointSpace k K'} {c : ZariskiChart p π U} {P : UntiltPoint V k K' t} {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hL : IsChartLift c (AlgHom.id k K') P j τ) :
    Ideal.span {P.ξ} = Ideal.span {j (c.C.definingEquation p)} := by
  refine span_eq_of_isDistinguished_of_mem_span P.dist (isDistinguished_definingEquation_of_isLift hL.2.1) ?_
  obtain ⟨h, he⟩ := hL.2.2 0 (c.C.definingEquation p) (by rw [Ideal.Quotient.mk_singleton_self, map_zero])
  have h0 : P.η ⟨_, h⟩ = 0 := by
    have : (⟨(AlgHom.id k K') ((0 : c.A) : K'), h⟩ : P.R) = 0 := Subtype.ext (by simp)
    rw [this, map_zero]
  rw [h0, ← map_zero (algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ))] at he
  exact Ideal.Quotient.eq_zero_iff_mem.mp (algebraMap_untiltRing_injective (V := V) P.ξ he)

theorem eval_inclusion_eq_mk_of_isChartLift {k K' : Type u} [CommRing k] [Field K'] [Algebra k K'] {p : ℕ} [Fact p.Prime] {O : Type u}
    [CommRing O] [CharP O p] [PerfectRing O p] {V : PerfectCompleteValuation p O} {mt : ℕ} {t : Fin mt → k}
    {π : IdealSheaf k K'} {U : PointSpace k K'} {c : ZariskiChart p π U} {P : UntiltPoint V k K' t} {j : c.S →+* WittVector p O}
    {τ : Fin c.n → O} (hL : IsChartLift c (AlgHom.id k K') P j τ) {R : Subalgebra k K'} (hAR : c.A ≤ R)
    (ηP : R →+* UntiltRing V P.ξ)
    (hη : ∀ (x : R) (h : (x : K') ∈ P.R), algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (ηP x) = P.η ⟨x, h⟩)
    (r : c.A) (s : c.S) (hs : Ideal.Quotient.mk _ s = c.fch.ι r) :
    ηP (Subalgebra.inclusion hAR r) = Ideal.Quotient.mk _ (j s) := by
  obtain ⟨h, he⟩ := hL.2.2 r s hs
  apply algebraMap_untiltRing_injective (V := V) P.ξ
  rw [hη _ h, he]
  rfl

theorem nearOnChartOfNearAtCenter : NearOnChartOfNearAtCenter.{u} := by
  intro k K' _ _ _ p _ O _ _ _ V mt t _hAC hCy π U c R hR P Q j j' τ τ' hChartLiftP hLQ _ _ hN
  obtain ⟨ηP, ηQ, hηP, hηQ, hcf⟩ := hN
  have hAR : c.A ≤ R := le_of_mem_spec hR
  let incl : c.A →+* R := (Subalgebra.inclusion hAR).toRingHom
  have hsP := span_untiltGenerator_eq_span_definingEquation_of_isChartLift hChartLiftP
  have hsQ := span_untiltGenerator_eq_span_definingEquation_of_isChartLift hLQ
  set πA : Ideal c.A := Ideal.span {∏ i, c.xA i ^ c.C.α i} with hπA
  have hπ : ∀ x ∈ πA, incl x ∈ Ideal.span {x : R | (x : K') ∈ π R} := by
    intro x hx
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.mp hx
    rw [map_mul]
    refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
    show ((((∏ i, c.xA i ^ c.C.α i : c.A)) : K')) ∈ π R
    rw [c.pi R hR]
    exact Submodule.subset_span rfl
  have h1 := isChartFreeNear_comp incl hπ hcf
  have h2 := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartFreeNearSpanInvariant V _ πA P.ξ _ hsP (ηP.comp incl) Q.ξ (ηQ.comp incl)).mp h1
  have h3 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartFreeNearSymm V _ πA _ _ _ _ h2
  have h4 := (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartFreeNearSpanInvariant V _ πA Q.ξ _ hsQ (ηQ.comp incl) _ _).mp h3
  have h5 := Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartFreeNearSymm V _ πA _ _ _ _ h4
  refine (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.chartNearIffChartFreeNear V hCy c.n c.S c.C c.A πA c.fch j j' τ τ' hChartLiftP.2.1 hLQ.2.1 (isDistinguished_definingEquation_of_isLift hChartLiftP.2.1)
    (isDistinguished_definingEquation_of_isLift hLQ.2.1) _ _ ?_ ?_).mpr h5
  · intro r s hs
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    have := eval_inclusion_eq_mk_of_isChartLift hChartLiftP hAR ηP hηP r s hs
    simp only [incl, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [this, Ideal.quotEquivOfEq_mk]
  · intro r s hs
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom]
    have := eval_inclusion_eq_mk_of_isChartLift hLQ hAR ηQ hηQ r s hs
    simp only [incl, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [this, Ideal.quotEquivOfEq_mk]

theorem openMoveNearAtCenterOfSameGeomCenter (k : Type u) [CommRing k] [IsLocalRing k] : OpenMoveNearAtCenterOfSameGeometricCenter k := by
  intro K K' _ _ _ _ _ _ _ _ p _ O _ _ _ V κ _ _ red eB mt sB t φB _hB _hAC hCy F₀ N? l X' _hbase J U _hJ hU P Q R
    _hPU hRU hc hmove hsg
  classical
  obtain ⟨A, hA, hRA, -⟩ := hU.2 R hRU
  obtain ⟨q, -, rfl⟩ := hRA
  obtain ⟨s₀, hs₀⟩ := hA.1
  have hcQ : IsCenter Q (localizationAt A q) := hsg.2.1
  set ηP := evalOnCenter hCy P (localizationAt A q) hc with hηPdef
  set ηQ := evalOnCenter hCy Q (localizationAt A q) hcQ with hηQdef
  have hΛ : ∃ c : O, V.v c < 1 ∧ ∀ (ϖ : O) (hP : WittVector.constantCoeff P.ξ ∈ Ideal.span {ϖ})
      (hQ : WittVector.constantCoeff Q.ξ ∈ Ideal.span {ϖ}), V.v c ≤ V.v ϖ → ∀ c0 : k,
      constantCoeffReduction V P.ξ ϖ hP (ηP (algebraMap k _ c0)) = constantCoeffReduction V Q.ξ ϖ hQ (ηQ (algebraMap k _ c0)) := by
    obtain ⟨-, -, hm, -⟩ := hmove
    rcases N? with _ | N
    · obtain ⟨hsp, hf⟩ := hm
      refine ⟨WittVector.constantCoeff P.ξ, v_constantCoeff_lt_one_of_isDistinguished P.dist, fun ϖ hP _ _ c0 => ?_⟩
      have ey : ((algebraMap k (localizationAt A q) c0 : localizationAt A q) : K') = algebraMap K K' (algebraMap k K c0) := by
        rw [← IsScalarTower.algebraMap_apply]; rfl
      have hyP : algebraMap K K' (algebraMap k K c0) ∈ P.R := ey ▸ hc.1 (algebraMap k (localizationAt A q) c0).2
      have hyQ : algebraMap K K' (algebraMap k K c0) ∈ Q.R := ey ▸ hcQ.1 (algebraMap k (localizationAt A q) c0).2
      obtain ⟨a, b, hbP, -, haP, haQ⟩ := (hf (algebraMap k K c0)).2 hyP hyQ
      obtain ⟨wP, hwP⟩ := Ideal.Quotient.mk_surjective (ηP (algebraMap k _ c0))
      obtain ⟨wQ, hwQ⟩ := Ideal.Quotient.mk_surjective (ηQ (algebraMap k _ c0))
      have hP' : algebraMap (UntiltRing V P.ξ) (UntiltField V P.ξ) (Ideal.Quotient.mk _ wP) = P.η ⟨_, hyP⟩ := by
        rw [hwP, hηPdef, algebraMap_evalOnCenter hCy P _ hc _ (ey ▸ hyP)]; exact congrArg P.η (Subtype.ext ey)
      have hQ' : algebraMap (UntiltRing V Q.ξ) (UntiltField V Q.ξ) (Ideal.Quotient.mk _ wQ) = Q.η ⟨_, hyQ⟩ := by
        rw [hwQ, hηQdef, algebraMap_evalOnCenter hCy Q _ hcQ _ (ey ▸ hyQ)]; exact congrArg Q.η (Subtype.ext ey)
      rw [← hP', ← map_mul, ← map_mul] at haP
      rw [← hQ', ← map_mul, ← map_mul] at haQ
      have h1 := Ideal.Quotient.eq.mp (algebraMap_untiltRing_injective (V := V) P.ξ haP)
      have h2 := Ideal.Quotient.eq.mp (algebraMap_untiltRing_injective (V := V) Q.ξ haQ)
      rw [← hsp] at h2
      have h3 : b * (wP - wQ) ∈ Ideal.span {P.ξ} := by
        have := Ideal.sub_mem _ h1 h2
        rwa [show b * wP - a - (b * wQ - a) = b * (wP - wQ) by ring] at this
      have := (hCy P.ξ P.dist).2.1
      have h4 : Ideal.Quotient.mk (Ideal.span {P.ξ}) (wP - wQ) = 0 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul] at h3
        exact (mul_eq_zero.mp h3).resolve_left hbP
      rw [Ideal.Quotient.eq_zero_iff_mem] at h4
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp h4
      rw [← hwP, ← hwQ, constantCoeffReduction_mk, constantCoeffReduction_mk, Ideal.Quotient.eq, ← map_sub, ← hz, map_mul]
      exact Ideal.mul_mem_left _ _ hP
    · obtain ⟨c, jj, jj', τ, τ', hChartLiftP, hLQ, hNF, -⟩ := hm
      obtain ⟨ϖ₀, hϖ₀, hϖs⟩ := hNF
      refine ⟨Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MaxByValuation.maxByValuation V ϖ₀ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MaxByValuation.monomialValue c.C τ'), Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MaxByValuation.maxByValuation_lt_one V hϖ₀ hLQ.2.1.2.2,
        fun ϖ hP hQ hle c0 => ?_⟩
      obtain ⟨sS, hsS⟩ := Ideal.Quotient.mk_surjective (c.fch.ι (algebraMap k c.A c0))
      obtain ⟨hP1, eP⟩ := hChartLiftP.2.2 (algebraMap k c.A c0) sS hsS
      obtain ⟨hQ1, eQ⟩ := hLQ.2.2 (algebraMap k c.A c0) sS hsS
      have ey : (IsScalarTower.toAlgHom k K K') (((algebraMap k c.A c0 : c.A)) : K) =
          ((algebraMap k (localizationAt A q) c0 : localizationAt A q) : K') := by
        rw [IsScalarTower.coe_toAlgHom', Subalgebra.coe_algebraMap, ← IsScalarTower.algebraMap_apply]; rfl
      have hηP : ηP (algebraMap k _ c0) = Ideal.Quotient.mk _ (jj sS) := by
        apply algebraMap_untiltRing_injective (V := V) P.ξ
        rw [hηPdef, algebraMap_evalOnCenter hCy P _ hc _ (ey ▸ hP1), eP]; exact congrArg P.η (Subtype.ext ey.symm)
      have hηQ : ηQ (algebraMap k _ c0) = Ideal.Quotient.mk _ (jj' sS) := by
        apply algebraMap_untiltRing_injective (V := V) Q.ξ
        rw [hηQdef, algebraMap_evalOnCenter hCy Q _ hcQ _ (ey ▸ hQ1), eQ]; exact congrArg Q.η (Subtype.ext ey.symm)
      rw [hηP, hηQ, constantCoeffReduction_mk, constantCoeffReduction_mk, Ideal.Quotient.eq]
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp (hϖs sS)
      obtain ⟨z', rfl⟩ := Ideal.Quotient.mk_surjective z
      rw [RingHom.comp_apply, ← map_sub, ← map_mul, Ideal.Quotient.eq] at hz
      obtain ⟨w, hw⟩ := Ideal.mem_span_singleton'.mp hz
      have hcc : WittVector.constantCoeff (jj sS) - WittVector.constantCoeff (jj' sS) =
          WittVector.constantCoeff (w * jj' (c.C.definingEquation p)) -
            WittVector.constantCoeff (z' * WittVector.teichmuller p ϖ₀) := by
        rw [hw, map_sub, map_sub]; ring
      rw [hcc]
      refine Ideal.sub_mem _ ?_ ?_
      · rw [map_mul]
        exact Ideal.mul_mem_left _ _ (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MaxByValuation.mem_span_singleton_of_valuation_le V (Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MaxByValuation.constantCoeff_definingEquation_mem_span hLQ.2.1)
          ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MaxByValuation.le_maxByValuation_right V _ _).trans hle))
      · rw [map_mul, WittVector.constantCoeff_apply (WittVector.teichmuller p ϖ₀), WittVector.teichmuller_coeff_zero]
        exact Ideal.mul_mem_left _ _ (mem_span_singleton_of_v_le ((Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MaxByValuation.le_maxByValuation_left V _ _).trans hle))
  have hg : ∀ x : localizationAt A q, ∃ c : O, V.v c < 1 ∧ ∀ (ϖ : O) (hP : WittVector.constantCoeff P.ξ ∈ Ideal.span {ϖ})
      (hQ : WittVector.constantCoeff Q.ξ ∈ Ideal.span {ϖ}), V.v c ≤ V.v ϖ →
      constantCoeffReduction V P.ξ ϖ hP (ηP x) = constantCoeffReduction V Q.ξ ϖ hQ (ηQ x) := constantCoeffReduction_evalOnCenter_eq_of_sameGeometricCenter hCy hc hcQ hsg
  choose cf hcf1 hcf2 using hg
  obtain ⟨cΛ, hcΛ1, hcΛ2⟩ := hΛ
  have huP : untiltIdealNorm X'.F.X X'.F.π P < 1 := hmove.1.2.2.2
  have huQ : untiltIdealNorm X'.F.X X'.F.π Q < 1 := hmove.2.1.2.2.2
  let g : K' → NNReal := fun f => if h : f ∈ localizationAt A q then V.v (cf ⟨f, h⟩) else 0
  set r0 : NNReal := max (max (Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π P)) (Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π Q)))
    (max (max (V.v (WittVector.constantCoeff P.ξ)) (V.v (WittVector.constantCoeff Q.ξ))) (max (V.v cΛ) (s₀.sup g)))
    with hr0def
  have hg1 : s₀.sup g < 1 := by
    refine (Finset.sup_lt_iff (by norm_num)).mpr (fun f _ => ?_)
    simp only [g]; split_ifs
    · exact hcf1 _
    · norm_num
  have hr0 : r0 < 1 := by
    simp only [hr0def, max_lt_iff]
    exact ⟨⟨Real.toNNReal_lt_one.mpr huP, Real.toNNReal_lt_one.mpr huQ⟩,
      ⟨⟨v_constantCoeff_lt_one_of_isDistinguished P.dist, v_constantCoeff_lt_one_of_isDistinguished Q.dist⟩, hcΛ1, hg1⟩⟩
  have hr0' : (r0 : ℝ) < 1 := by exact_mod_cast hr0
  obtain ⟨ϖ, hϖ⟩ := V.exists_val ((r0 + 1) / 2) (by positivity)
    (by rw [← NNReal.coe_le_coe]; push_cast; linarith)
  have hr0ϖ : r0 ≤ V.v ϖ := by rw [hϖ, ← NNReal.coe_le_coe]; push_cast; linarith
  have hϖ1 : V.v ϖ < 1 := by rw [hϖ, ← NNReal.coe_lt_coe]; push_cast; linarith
  have hPϖ : WittVector.constantCoeff P.ξ ∈ Ideal.span {ϖ} :=
    mem_span_singleton_of_v_le ((le_max_of_le_right (le_max_of_le_left (le_max_left _ _)) : _ ≤ r0).trans hr0ϖ)
  have hQϖ : WittVector.constantCoeff Q.ξ ∈ Ideal.span {ϖ} :=
    mem_span_singleton_of_v_le ((le_max_of_le_right (le_max_of_le_left (le_max_right _ _)) : _ ≤ r0).trans hr0ϖ)
  have hagree := localizationAt_ringHom_ext (s₀ := (s₀ : Set K')) hs₀ ((constantCoeffReduction V P.ξ ϖ hPϖ).comp ηP) ((constantCoeffReduction V Q.ξ ϖ hQϖ).comp ηQ)
    (fun c0 => hcΛ2 ϖ hPϖ hQϖ
      ((le_max_of_le_right (le_max_of_le_right (le_max_left _ _)) : V.v cΛ ≤ r0).trans hr0ϖ) c0)
    (fun f h hf => hcf2 ⟨f, h⟩ ϖ hPϖ hQϖ (by
      have h1 : g f ≤ s₀.sup g := Finset.le_sup (f := g) (Finset.mem_coe.mp hf)
      have h2 : g f = V.v (cf ⟨f, h⟩) := by simp only [g]; rw [dif_pos h]
      rw [h2] at h1
      exact (h1.trans (le_max_of_le_right (le_max_of_le_right (le_max_right _ _)) : s₀.sup g ≤ r0)).trans hr0ϖ))
  have hbound : ∀ (P' : UntiltPoint V k K' t) (hc' : IsCenter P' (localizationAt A q)),
      Real.toNNReal (untiltIdealNorm X'.F.X X'.F.π P') ≤ r0 →
      ∀ x ∈ Ideal.span {x : localizationAt A q | (x : K') ∈ pullback X'.F.X X'.F.π (localizationAt A q)},
        untiltRingNorm V P'.ξ (evalOnCenter hCy P' (localizationAt A q) hc' x) ≤ V.v ϖ := by
    intro P' hc' hle x hx
    have hb := seminorm_le_untiltIdealNorm_of_mem_span_pullback hCy X'.F hc' hx
    have h1 : (untiltRingNorm V P'.ξ (evalOnCenter hCy P' (localizationAt A q) hc' x) : ℝ) ≤ untiltIdealNorm X'.F.X X'.F.π P' := by
      rw [← (hCy P'.ξ P'.dist).2.2.2.2.2.1, algebraMap_evalOnCenter hCy P' _ hc' x (hc'.1 x.2), ← seminorm_eq_untiltFieldNorm_eval]; exact hb
    have h2 : (untiltRingNorm V P'.ξ (evalOnCenter hCy P' (localizationAt A q) hc' x) : ℝ) ≤ (r0 : ℝ) :=
      h1.trans ((Real.le_coe_toNNReal _).trans (by exact_mod_cast hle))
    exact (by exact_mod_cast h2 : _root_.Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart.untiltRingNorm V P'.ξ (_root_.Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity.EvaluationOnCenter.evalOnCenter hCy P' (_root_.Desingularization.LogResolution.ExistenceOfResolution.ToricExtension.localizationAt A q) hc' x) ≤ r0).trans hr0ϖ
  refine ⟨ηP, ηQ, fun x h => algebraMap_evalOnCenter hCy P _ hc x h, fun x h => algebraMap_evalOnCenter hCy Q _ hcQ x h, ϖ, hϖ1,
    hbound P hc (le_max_of_le_left (le_max_left _ _)), hbound Q hcQ (le_max_of_le_left (le_max_right _ _)), ?_⟩
  intro a wP wQ hwP hwQ
  have := hagree a
  rw [RingHom.comp_apply, RingHom.comp_apply, ← hwP, ← hwQ, constantCoeffReduction_mk, constantCoeffReduction_mk] at this
  exact Ideal.Quotient.eq.mp this

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity
