import Desingularization.LogResolution.AdditivePolynomials.GeneratorSeriesEvaluation
import Desingularization.LogResolution.AdditivePolynomials.UltrametricSetting
import Desingularization.LogResolution.AdditivePolynomials.UnitBallResidue
import Desingularization.CompleteValuedFields.SupNormEvalTsum
open MvPolynomial

universe u
namespace Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.DeckTransformations Desingularization.LogResolution.AnalyticFrames Desingularization.LogResolution.AnalyticFrames.TwistedTaylor

section
variable {E : Type u} [NormedField E] [IsUltrametricDist E] {σ : Type}

lemma exists_map_eq_of_coeff_mem_range {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (G : MvPolynomial σ S)
    (h : ∀ I, ∃ a, f a = G.coeff I) : ∃ GO, map f GO = G := by
  refine mem_range_map_iff_coeffs_subset.2 fun c hc => ?_
  obtain ⟨m, -, rfl⟩ := mem_coeffs_iff.1 hc
  exact h m

lemma isReduction_map_subtype_iff (GO : MvPolynomial σ (NormedField.valuation (K := E)).valuationSubring)
    (Gb : MvPolynomial σ (Desingularization.NonarchimedeanAnalysis.NormResidueField E)) :
    Desingularization.NonarchimedeanAnalysis.IsReduction ((map (NormedField.valuation (K := E)).valuationSubring.subtype GO : MvPolynomial σ E) :
      MvPowerSeries σ E) Gb ↔ Gb = map (IsLocalRing.residue _) GO := by
  constructor
  · intro h
    ext I
    obtain ⟨a, ha, hb⟩ := h I
    rw [coeff_map, ← hb]
    congr 1
    apply Subtype.ext
    rw [ha, MvPolynomial.coeff_coe, coeff_map]
    rfl
  · rintro rfl I
    exact ⟨GO.coeff I, by rw [MvPolynomial.coeff_coe, coeff_map]; rfl, by rw [coeff_map]⟩

lemma totalDegree_map_of_injective {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Injective f) (G : MvPolynomial σ R) : (map f G).totalDegree = G.totalDegree := by
  simp only [totalDegree, support_map_of_injective _ hf]

lemma totalDegree_map_le {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S) (G : MvPolynomial σ R) :
    (map f G).totalDegree ≤ G.totalDegree := by
  classical
  unfold totalDegree
  exact Finset.sup_mono (support_map_subset f G)
end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n n' j : ℕ} {η : K →ₐ[k] P}

lemma basis_mem_closure_coeffField_union_range {T : UltrametricSetting p η n n' j} (F : OrthonormalFlagFrame T) (a : Fin F.M) :
    F.x a ∈ Subring.closure ((T.K' : Set P) ∪ Set.range η) := by
  rw [F.x_eq]
  exact Subring.sum_mem _ fun l _ => Subring.mul_mem _ (Subring.subset_closure (Or.inl (F.A_mem a l)))
    (Subring.subset_closure (Or.inr ⟨F.h l, rfl⟩))

lemma evalCoeffField_eq_evalMap {T : UltrametricSetting p η n n' j} {M : ℕ} (x : Fin M → P) (G : MvPolynomial (Fin M) T.K') :
    evalCoeffField T.K' x G = evalMap T.K'.subtype x (G : MvPowerSeries (Fin M) T.K') := by
  unfold evalMap evalCoeffField
  have e : MvPowerSeries.map T.K'.subtype (G : MvPowerSeries (Fin M) T.K') =
      ((map T.K'.subtype G : MvPolynomial (Fin M) P) : MvPowerSeries (Fin M) P) := by
    ext I
    rw [MvPowerSeries.coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, coeff_map]
  rw [e, Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration.evalTsum_coe, eval_map]

variable [CompleteSpace P]

theorem span_eq_of_mem_iff_isReduction {T : UltrametricSetting p η n n' j} (F : OrthonormalFlagFrame T) (Ib : Set (MvPolynomial (Fin F.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField T.K')))
    (InF : MvPowerSeries (Fin F.M) T.K' → Prop)
    (hIb : ∀ Gb, Gb ∈ Ib ↔ Gb.totalDegree ≤ F.N ∧ ∃ G : MvPowerSeries (Fin F.M) T.K', CoeffNormLeOne G ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted G ∧
      InF G ∧ Desingularization.NonarchimedeanAnalysis.IsReduction G Gb)
    (hIn : ∀ G, InF G → evalMap T.K'.subtype F.x G = 0)
    (hnorm : ∀ c : MvPowerSeries (Fin F.M) T.K', Desingularization.NonarchimedeanAnalysis.IsRestricted c →
      Desingularization.NonarchimedeanAnalysis.evalTsum F.x (MvPowerSeries.map T.K'.subtype c) = 0 → InF c)
    (I : Ideal (MvPolynomial (Fin F.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField T.K')))
    (hI : ∀ Gb, Gb ∈ I ↔ ∃ G : MvPolynomial (Fin F.M) T.K',
      Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin F.M) T.K') Gb ∧ ‖evalCoeffField T.K' F.x G‖ < 1) :
    Ideal.span Ib = I := by
  have hι : ∀ y : T.K', ‖T.K'.subtype y‖ = ‖y‖ := fun _ => rfl
  have hx : ∀ a, ‖F.x a‖ ≤ 1 := F.x_le
  apply le_antisymm
  · rw [Ideal.span_le]
    intro Gb hGb
    obtain ⟨-, G, -, hR, hF, hRed⟩ := (hIb Gb).1 hGb
    have h0 := hIn G hF
    have hfin := hR (1 / 2) (by norm_num)
    let S := hfin.toFinset
    let G' : MvPolynomial (Fin F.M) T.K' := ∑ I ∈ S, monomial I (MvPowerSeries.coeff I G)
    have hG'c : ∀ I, G'.coeff I = if I ∈ S then MvPowerSeries.coeff I G else 0 := by
      intro I
      simp only [G', coeff_sum, coeff_monomial]
      exact Finset.sum_ite_eq' S I _
    have hsmall : ∀ I, I ∉ S → ‖MvPowerSeries.coeff I G‖ < 1 / 2 := fun I hI' =>
      lt_of_not_ge fun h => hI' (hfin.mem_toFinset.2 h)
    refine (hI Gb).2 ⟨G', fun I => ?_, ?_⟩
    · obtain ⟨a, ha, hb⟩ := hRed I
      rw [MvPolynomial.coeff_coe, hG'c]
      split_ifs with hI'
      · exact ⟨a, ha, hb⟩
      · refine ⟨0, by simp, ?_⟩
        rw [← hb, map_zero]
        symm
        rw [isLocalRing_residue_eq_zero_iff, ha]
        linarith [hsmall I hI']
    · rw [evalCoeffField_eq_evalMap]
      have hr' : Desingularization.NonarchimedeanAnalysis.IsRestricted (G' : MvPowerSeries (Fin F.M) T.K') := Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration.isRestricted_coe _
      have hle : ‖evalMap T.K'.subtype F.x (G - (G' : MvPowerSeries (Fin F.M) T.K'))‖ ≤ 1 / 2 := by
        refine GeneratorSeriesEvaluation.norm_evalMap_le T.K'.subtype hι F.x hx (by norm_num) fun I => ?_
        rw [map_sub, MvPolynomial.coeff_coe, hG'c]
        split_ifs with hI'
        · simp
        · rw [sub_zero]; exact (hsmall I hI').le
      rw [GeneratorSeriesEvaluation.evalMap_sub T.K'.subtype hι F.x hx hR hr', h0, zero_sub, norm_neg] at hle
      linarith
  · intro Gb hGb
    obtain ⟨G, hRed, hlt⟩ := (hI Gb).1 hGb
    set O := (NormedField.valuation (K := T.K')).valuationSubring with hO
    obtain ⟨GO, rfl⟩ : ∃ GO : MvPolynomial (Fin F.M) O, map O.subtype GO = G :=
      exists_map_eq_of_coeff_mem_range O.subtype G fun I => by
        obtain ⟨a, ha, -⟩ := hRed I
        exact ⟨a, ha.trans (MvPolynomial.coeff_coe _ _)⟩
    rw [isReduction_map_subtype_iff] at hRed
    subst hRed
    let f : O →+* P := T.K'.subtype.comp O.subtype
    have hf : Function.Injective f := (Subfield.subtype_injective _).comp Subtype.val_injective
    have hnf : ∀ a : O, ‖f a‖ ≤ 1 := fun a => mem_valuationSubring_iff.1 a.2
    have hev : ∀ Q : MvPolynomial (Fin F.M) O,
        MvPolynomial.eval F.x (map f Q) = evalCoeffField T.K' F.x (map O.subtype Q) := by
      intro Q
      rw [MvPolynomial.eval_map, evalCoeffField, eval₂_map]
    obtain ⟨r, R, H, hRH, hRR, hsub⟩ := F.rel (map f GO)
      (fun I => by rw [coeff_map]; exact ⟨(GO.coeff I).1.2, hnf _⟩)
      (by rw [hev]; exact hlt)
    have hlift : ∀ Q : MvPolynomial (Fin F.M) P, (∀ I, Q.coeff I ∈ T.K' ∧ ‖Q.coeff I‖ ≤ 1) →
        ∃ QO, map f QO = Q := fun Q hQ =>
      exists_map_eq_of_coeff_mem_range f Q fun I => ⟨⟨⟨Q.coeff I, (hQ I).1⟩, mem_valuationSubring_iff.2 (hQ I).2⟩, rfl⟩
    choose RO hRO using fun s => hlift (R s) fun I => ⟨(hRH s I).1, (hRH s I).2.1⟩
    choose HO hHO using fun s => hlift (H s) fun I => ⟨(hRH s I).2.2.1, (hRH s I).2.2.2⟩
    have key : map (IsLocalRing.residue O) GO =
        ∑ s, map (IsLocalRing.residue O) (HO s) * map (IsLocalRing.residue O) (RO s) := by
      rw [← sub_eq_zero]
      have e1 : map (IsLocalRing.residue O) GO -
          ∑ s, map (IsLocalRing.residue O) (HO s) * map (IsLocalRing.residue O) (RO s) =
          map (IsLocalRing.residue O) (GO - ∑ s, HO s * RO s) := by
        simp only [map_sub, map_sum, map_mul]
      have e2 : map f (GO - ∑ s, HO s * RO s) = map f GO - ∑ s, H s * R s := by
        simp only [map_sub, map_sum, map_mul, hRO, hHO]
      rw [e1]
      ext I
      rw [coeff_map, MvPolynomial.coeff_zero_apply, isLocalRing_residue_eq_zero_iff]
      have h3 := hsub I
      rw [← e2, coeff_map] at h3
      exact h3
    rw [key]
    refine Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
    rw [hIb]
    refine ⟨?_, ?_⟩
    · refine (totalDegree_map_le _ _).trans ?_
      have h4 := (hRR s).1
      rwa [← hRO s, totalDegree_map_of_injective f hf] at h4
    · set y := MvPolynomial.eval F.x (R s) with hy
      have hyAA : y ∈ T.adjoinRangeClosure := by
        refine subset_closure ?_
        rw [hy, MvPolynomial.eval_eq]
        exact Subring.sum_mem _ fun I _ => Subring.mul_mem _ (Subring.subset_closure (Or.inl (hRH s I).1))
          (Subring.prod_mem _ fun i _ => Subring.pow_mem _ (basis_mem_closure_coeffField_union_range F i) _)
      obtain ⟨c, hcR, hcK, hcx⟩ := F.aff y hyAA
      have hylt : ‖y‖ < 1 := (hRR s).2
      let cK : MvPowerSeries (Fin F.M) T.K' := fun I => ⟨MvPowerSeries.coeff I c, (hcK I).1⟩
      have hcK1 : ∀ I, ‖MvPowerSeries.coeff I cK‖ < 1 := fun I => ((hcK I).2).trans_lt hylt
      have hcKm : MvPowerSeries.map T.K'.subtype cK = c := by
        ext I; rw [MvPowerSeries.coeff_map]; rfl
      let Rs : MvPolynomial (Fin F.M) T.K' := map O.subtype (RO s)
      have hRs : map T.K'.subtype Rs = R s := by
        rw [← hRO s, map_map]
      have hRsr : Desingularization.NonarchimedeanAnalysis.IsRestricted (Rs : MvPowerSeries (Fin F.M) T.K') := Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration.isRestricted_coe _
      have hcKr : Desingularization.NonarchimedeanAnalysis.IsRestricted cK := by
        intro δ hδ
        exact (hcR δ hδ).subset fun I hI => hI
      refine ⟨(Rs : MvPowerSeries (Fin F.M) T.K') - cK, fun I => ?_, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_sub hRsr hcKr,
        hnorm _ (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_sub hRsr hcKr) ?_, fun I => ?_⟩
      · rw [map_sub, MvPolynomial.coeff_coe, sub_eq_add_neg]
        refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · exact mem_valuationSubring_iff.1 ((RO s).coeff I).2
        · rw [norm_neg]; exact (hcK1 I).le
      · have hRsP : MvPowerSeries.map T.K'.subtype (Rs : MvPowerSeries (Fin F.M) T.K') =
            ((R s : MvPolynomial (Fin F.M) P) : MvPowerSeries (Fin F.M) P) := by
          rw [← hRs]
          ext I
          rw [MvPowerSeries.coeff_map, MvPolynomial.coeff_coe, MvPolynomial.coeff_coe, coeff_map]
          simp only [Rs, coeff_map]
        rw [map_sub, hRsP, hcKm, Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.evalTsum_sub hx (Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration.isRestricted_coe _)
          (by rw [← hcKm]; exact GeneratorSeriesEvaluation.isRestricted_map T.K'.subtype hι hcKr),
          Desingularization.LogResolution.AnalyticFrames.AffinoidGeneration.evalTsum_coe, hcx, sub_self]
      · let b : O := ⟨MvPowerSeries.coeff I cK, mem_valuationSubring_iff.2 (hcK1 I).le⟩
        refine ⟨(RO s).coeff I - b, ?_, ?_⟩
        · rw [map_sub, MvPolynomial.coeff_coe]
          rfl
        · rw [map_sub, coeff_map]
          have hb0 : IsLocalRing.residue O b = 0 := (isLocalRing_residue_eq_zero_iff b).2 (hcK1 I)
          rw [hb0, sub_zero]

theorem exists_span_eq_not_isWound_of_groundFrame {T : UltrametricSetting p η n n' j} (F : OrthonormalFlagFrame T) {κ : Type u} [Field κ] (Fr : WoundFrames.FFiniteGroundFrame p T.K' κ)
    (em : F.M = Fr.m) (I : Ideal (MvPolynomial (Fin F.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField T.K')))
    (hI : ∀ Gb, Gb ∈ I ↔ ∃ G : MvPolynomial (Fin F.M) T.K',
      Desingularization.NonarchimedeanAnalysis.IsReduction (G : MvPowerSeries (Fin F.M) T.K') Gb ∧ ‖evalCoeffField T.K' F.x G‖ < 1)
    (hIb : ∀ Gb, Gb ∈ Fr.Ibar ↔ Gb.totalDegree ≤ F.N ∧ ∃ G : MvPowerSeries (Fin Fr.m) T.K', CoeffNormLeOne G ∧
      Desingularization.NonarchimedeanAnalysis.IsRestricted G ∧ Fr.MemRelationIdealAtYZero G ∧ Desingularization.NonarchimedeanAnalysis.IsReduction G Gb)
    (hIn : ∀ (h : Fr.m = F.M) G, Fr.MemRelationIdealAtYZero G → evalMap T.K'.subtype (fun l => F.x (Fin.cast h l)) G = 0)
    (hnorm : ∀ (h : Fr.m = F.M) (c : MvPowerSeries (Fin Fr.m) T.K'), Desingularization.NonarchimedeanAnalysis.IsRestricted c →
      Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => F.x (Fin.cast h l)) (MvPowerSeries.map T.K'.subtype c) = 0 → Fr.MemRelationIdealAtYZero c)
    (hw : ¬ WoundFrames.IsWound Fr.Ibar) :
    ∃ J : Set (MvPolynomial (Fin F.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField T.K')), Ideal.span J = I ∧ ¬ WoundFrames.IsWound J := by
  revert em hIb hIn hnorm hw
  cases Fr
  intro em
  subst em
  intro hIb hIn hnorm hw
  exact ⟨_, span_eq_of_mem_iff_isReduction F _ _ hIb (hIn rfl) (hnorm rfl) I hI, hw⟩

end

section
variable {k : Type u} [Field k] {K P : Type u} [Field K] [Algebra k K] [NormedField P]
  [IsUltrametricDist P] [Algebra k P] {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P}
  {n n' j : ℕ}

theorem exists_span_eq_not_isWound_of_datum (U : FramedSeriesSetting k p η j) (T : UltrametricSetting p η n n' j) (F : OrthonormalFlagFrame T) (Δ : FrobeniusFiniteFrameDatum F)
    (hF : U.BuiltFrom T F) (hw : ¬ Δ.IsWound) :
    ∃ J : Set (MvPolynomial (Fin U.M) (Desingularization.NonarchimedeanAnalysis.NormResidueField U.K')), Ideal.span J = U.I ∧ ¬ WoundFrames.IsWound J := by
  have : CompleteSpace P := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete U.big.sph
  have : CharP K p := RingHom.charP η.toRingHom η.toRingHom.injective p
  have hIn : ∀ G', Δ.Fr.MemRelationIdealAtYZero G' → evalMap T.K'.subtype (fun l => F.x (Fin.cast Δ.em l)) G' = 0 :=
    fun G' hG' => GeneratorSeriesEvaluation.evalMap_eq_zero_of_memRelationIdealAtYZero F Δ G' hG'
  have hnorm := Δ.normal
  have hIb : ∀ Gb, Gb ∈ Δ.Fr.Ibar ↔ Gb.totalDegree ≤ F.N ∧ ∃ G : MvPowerSeries (Fin Δ.Fr.m) T.K', CoeffNormLeOne G ∧
      Desingularization.NonarchimedeanAnalysis.IsRestricted G ∧ Δ.Fr.MemRelationIdealAtYZero G ∧ Desingularization.NonarchimedeanAnalysis.IsReduction G Gb := fun Gb => by
    rw [← Δ.dg_eq]; exact Δ.Ibar_eq Gb
  obtain ⟨big, P₀, K', N, AA, scal, P₀_k, le₁, le₂, hL, closedN, sph, tens, u, opb, bigN, small,
    const, M, h, A, A_mem, diag, tri, x, x_eq, orth, aff, I, I_eq, OO, O, O_eq, jA, jO,
    tay, tay_c, tay_u, tay_le, compat, orthO, dense⟩ := U
  have eK : K' = T.K' := hF.K'
  have eM : M = F.M := hF.M
  have eh : ∀ a, h a = F.h (Fin.cast eM a) := hF.h
  have eA : ∀ a l, A a l = F.A (Fin.cast eM a) (Fin.cast eM l) := hF.A
  clear hF
  subst eK eM
  have ex : x = F.x := by
    funext a
    rw [x_eq, F.x_eq]
    simp only [eh, eA, Fin.cast_eq_self]
  subst ex
  exact exists_span_eq_not_isWound_of_groundFrame F Δ.Fr Δ.em.symm I I_eq hIb (fun _ G hG => hIn G hG) (fun _ c hc h0 => hnorm c hc h0) hw

end

end Desingularization.LogResolution.AnalyticFrames.WoundSpanEvaluation
