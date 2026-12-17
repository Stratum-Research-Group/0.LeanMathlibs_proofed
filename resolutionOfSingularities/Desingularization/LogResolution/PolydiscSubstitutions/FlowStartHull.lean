import Desingularization.LogResolution.PolydiscSubstitutions.IsometryIntegralCoeffs
import Desingularization.LogResolution.PolydiscSubstitutions.TangentModelOfVisible
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations Desingularization.FiniteGeneration

def groundGeneratorIndex (e0 s i : ℕ) : ℕ := if i < e0 then i else s + (i - e0)

theorem exists_pBasis_anchor_of_fiberSystemCloseToConstant {k K Q : Type u} [Field k] [Field K] [Algebra k K] [NormedField Q] [Algebra k Q] {p : ℕ}
    {v : Valuation K ℝ≥0} {G : GroundField p K v} {n : ℕ} {t : Fin n → K} {s e' j : ℕ}
    (hfr : ValuedPBasisFrame k p v G t s e') (hsj : s ≤ j) (η₂ : K →ₐ[k] Q) (hη₂ : ∀ g, ‖η₂ g‖ = v g)
    {m : ℕ} (Ψ : (⊤ : IntermediateField k K) →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries m Q)
    (hH3 : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberSystemCloseToConstant t j s e' (fun h => η₂ h) (fun h => Ψ ⟨h, IntermediateField.mem_top⟩)) :
    ∃ (κM : Subfield (⊤ : IntermediateField k K)) (e0 e'' : ℕ) (s0 : Fin e0 → κM) (ss : Fin e'' → κM) (ρ : ℝ),
      ρ < 1 ∧ Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss) ∧
      (∀ i, ((s0 i : (⊤ : IntermediateField k K)) : K) ∈ baseSubfield k t j) ∧
      Algebra.EssFiniteType κM (⊤ : IntermediateField k K) ∧
      (∀ c : κM, c ≠ 0 → ‖η₂ ((c : (⊤ : IntermediateField k K)) : K)‖ = 1) ∧
      (∀ b, Desingularization.NonarchimedeanAnalysis.supNorm (Ψ (ss b : (⊤ : IntermediateField k K)) -
        C (η₂ ((ss b : (⊤ : IntermediateField k K)) : K))) ≤ ρ) := by
  classical
  obtain ⟨e0, d0, r, he0, hsd, hlt, hGs, -, -⟩ := hfr.lay
  have hidx : ∀ i : Fin G.e, groundGeneratorIndex e0 s i < n := by
    intro i; have := i.2; unfold groundGeneratorIndex; split_ifs <;> omega
  have hgs : ∀ i : Fin G.e, (G.s i : K) = t ⟨groundGeneratorIndex e0 s i, hidx i⟩ := by
    intro i
    have h1 : (G.s i : K) = seqOfFin t (groundGeneratorIndex e0 s i) := by rw [hGs i]; unfold groundGeneratorIndex; split_ifs <;> rfl
    rw [h1]; unfold seqOfFin; exact dif_pos (hidx i)
  let κM : Subfield (⊤ : IntermediateField k K) := G.kap.comap (algebraMap (⊤ : IntermediateField k K) K)
  let ψ : G.kap ≃+* κM :=
    { toFun := fun c => ⟨⟨(c : K), IntermediateField.mem_top⟩, by show (c : K) ∈ G.kap; exact c.2⟩
      invFun := fun c => ⟨((c : (⊤ : IntermediateField k K)) : K), c.2⟩
      left_inv := fun c => rfl
      right_inv := fun c => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  have hpsi : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (fun i => ψ (G.s i)) := Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_ringEquiv ψ G.pb
  let A := {i : Fin G.e // groundGeneratorIndex e0 s i < j}
  let B := {i : Fin G.e // ¬ groundGeneratorIndex e0 s i < j}
  let σ : Fin (Fintype.card A) ⊕ Fin (Fintype.card B) ≃ Fin G.e :=
    (Equiv.sumCongr (Fintype.equivFin A).symm (Fintype.equivFin B).symm).trans
      (Equiv.sumCompl (fun i : Fin G.e => groundGeneratorIndex e0 s i < j))
  let s0 : Fin (Fintype.card A) → κM := fun a => ψ (G.s ((Fintype.equivFin A).symm a).1)
  let ss : Fin (Fintype.card B) → κM := fun b => ψ (G.s ((Fintype.equivFin B).symm b).1)
  have hpb : Desingularization.LogResolution.ThickLocalUniformization.IsPBasis p (Sum.elim s0 ss) := by
    have := Desingularization.LogResolution.ArtinSchreierFlows.PBasisRingExpChar.isPBasis_comp_equiv σ hpsi
    convert this using 1
    funext x; rcases x with a | b <;> rfl
  obtain ⟨ρ, hρ, hb⟩ := hH3
  refine ⟨κM, _, _, s0, ss, ρ, hρ, hpb, fun a => ?_, ?_, fun c hc => ?_, fun b => ?_⟩
  · have hi : groundGeneratorIndex e0 s ((Fintype.equivFin A).symm a).1 < j := ((Fintype.equivFin A).symm a).2
    show (G.s ((Fintype.equivFin A).symm a).1 : K) ∈ baseSubfield k t j
    rw [hgs]
    exact IntermediateField.subset_adjoin k _ ⟨_, hi, rfl⟩
  · obtain ⟨S, hS⟩ := G.fg
    apply IntermediateField.fg_top_iff.1
    refine ⟨S.image fun x : K => (⟨x, IntermediateField.mem_top⟩ : (⊤ : IntermediateField k K)), ?_⟩
    rw [eq_top_iff]
    intro x _
    let L : Subfield K := (IntermediateField.adjoin κM
      ((S.image fun x : K => (⟨x, IntermediateField.mem_top⟩ : (⊤ : IntermediateField k K))) : Set _)).toSubfield.map
        (algebraMap (⊤ : IntermediateField k K) K)
    have hsub : (G.kap : Set K) ∪ (S : Set K) ⊆ L := by
      rintro y (hy | hy)
      · refine Subfield.mem_map.2 ⟨⟨y, IntermediateField.mem_top⟩, ?_, rfl⟩
        exact IntermediateField.algebraMap_mem _ (⟨⟨y, IntermediateField.mem_top⟩, hy⟩ : κM)
      · refine Subfield.mem_map.2 ⟨⟨y, IntermediateField.mem_top⟩, IntermediateField.subset_adjoin _ _ ?_, rfl⟩
        exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨y, Finset.mem_coe.1 hy, rfl⟩)
    have hL : (x : K) ∈ L := by
      have := Subfield.closure_le.2 hsub
      rw [hS] at this
      exact this (Subfield.mem_top _)
    obtain ⟨x', hx', hxe⟩ := Subfield.mem_map.1 hL
    have : x' = x := Subtype.ext hxe
    rw [← this]; exact hx'
  · have hc' : ((c : (⊤ : IntermediateField k K)) : K) ≠ 0 := fun h => hc (Subtype.ext (Subtype.ext h))
    have h1 := G.triv ((c : (⊤ : IntermediateField k K)) : K) c.2 hc'
    rw [hη₂, h1]; simp
  · show Desingularization.NonarchimedeanAnalysis.supNorm (Ψ ⟨(G.s ((Fintype.equivFin B).symm b).1 : K), IntermediateField.mem_top⟩ -
      C (η₂ (G.s ((Fintype.equivFin B).symm b).1 : K))) ≤ ρ
    generalize (Fintype.equivFin B).symm b = ib
    obtain ⟨i, hi⟩ := ib
    dsimp only
    have hlt' := i.2
    have hge : e0 ≤ (i : ℕ) := by
      by_contra h
      apply hi; unfold groundGeneratorIndex; rw [if_pos (by omega)]; omega
    have hg : groundGeneratorIndex e0 s i = s + ((i : ℕ) - e0) := by unfold groundGeneratorIndex; rw [if_neg (by omega)]
    have hm1 : max j s ≤ groundGeneratorIndex e0 s i := by rw [hg] at hi ⊢; omega
    have hm2 : groundGeneratorIndex e0 s i < s + e' := by rw [hg]; omega
    have := hb ⟨_, hidx i⟩ hm1 hm2
    rw [hgs]; exact this

section
variable {k : Type u} [Field k] {p : ℕ}

theorem exists_hull_at_flowStart [Desingularization.PerfectBaseField k] [Fact p.Prime] [CharP k p]
    (hStartBC : ExistsTaylorChartBaseChange k p) (hIndepReductions : IndependentReductionsOfGoodFiber k p) (hCC : ContractionHigherCoeffNormLt k p) (hHull : DeckTransformations.ExistsHull k p)
    (hFV : FiberSystems.FiberSystemBaseChangeAndVolume k p) (hFH : FiberSystems.FiberSystemHomogeneous k)
    {K P : Type u} [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
    (v : Valuation K ℝ≥0) (G : GroundField p K v) (η : K →ₐ[k] P) (n : ℕ) (t : Fin n → K) (s e' j : ℕ)
    (hj : j + 1 ≤ n) (hη : ∀ g, ‖η g‖ = v g) (hfr : ValuedPBasisFrame k p v G t s e') (hsj : s ≤ j)
    (Y : DescentLevel p η t (j + 1) hj .flat) (hsF : Y.sF = s) (heF : Y.eF = e') (hkap : Y.T.an.kap = G.kap) (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F) (hW : Δ.IsWound)
    (W : LineFlow Y) (Z : FlowStartData W) (y : Fin (n - j) → K) (Ψ : K →ₐ[k] Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) P)
    (hG : IsGoodFiberSystem W y Ψ)
    (hH3 : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberSystemCloseToConstant t j s e' (fun h => Z.E.i (η h)) (fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h))) :
    ∃ (Z' : FlowStartData W) (E' : BigIsometricExtension k Z.E.Q) (e : Z'.E.Q ≃ₐ[k] E'.Q)
      (H : PolydiscHull (E'.i.comp (Z.E.i.comp η)) ⊤ (baseSubfield k t j) (n - j)) (c d : Fin (n - j) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (n - j) Z'.E.Q),
      (∀ x, ‖e x‖ = ‖x‖) ∧ (∀ h, e.symm ((E'.i.comp (Z.E.i.comp η)) h) = (Z'.E.i.comp η) h) ∧
      (∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (c l) ∧ constantCoeff (c l) = 0) ∧ (∀ l, Desingularization.NonarchimedeanAnalysis.Polydisc.HasIntegralCoeffs (d l) ∧ constantCoeff (d l) = 0) ∧
      (∀ l, subst c (d l) = X l) ∧
      ∀ h : K, subst d (map (Z'.E.i : P →+* Z'.E.Q) (Ψ h)) = map (e.symm : E'.Q →+* Z'.E.Q) (H.ex ⟨h, trivial⟩) := by
  have hbig : Desingularization.NonarchimedeanAnalysis.IsLargeValuedField k P := Y.T.big
  have hSm : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η) := Desingularization.LogResolution.AdditivePolynomials.NormResidueFieldCardinal.cardLtResidueField_range Y
  obtain ⟨hy, hF, hI⟩ := hG
  set η₂ : K →ₐ[k] Z.E.Q := Z.E.i.comp η with hη₂d
  have hη₂ : ∀ g, ‖η₂ g‖ = v g := fun g => by simp [η₂, Z.E.iso, hη]
  have hSm₂ : Desingularization.LogResolution.DeckTransformations.CardLtResidueField (Set.range η₂) := cardLtResidueField_range_comp_of_isometry η Z.E.i Z.E.iso hSm
  obtain ⟨Ψ₂, hΨ₂, hF₂⟩ := (hFV K P (n - j) (baseSubfield k t j) y η Ψ hbig hy hF hSm).1 Z.E.Q Z.E.i Z.E.iso
  set φ := (IntermediateField.topEquiv (F := k) (E := K)) with hφ
  have hcompη : η₂.comp ((⊤ : IntermediateField k K).val.comp φ.symm.toAlgHom) = η₂ :=
    AlgHom.ext fun h => by simp [φ]
  have hPoly := FiberSystem.isUniversalPolydisc_of_isFiberSystem hFH η₂ ⊤ (baseSubfield k t j) φ (baseSubfield k t j) y Ψ₂ Z.E.big le_top
    (fun h => Iff.rfl) hy (by rw [hcompη]; exact hF₂) hSm₂
  obtain ⟨z, hz, hzind⟩ := hIndepReductions K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap F Δ hW W Z y Ψ ⟨hy, hF, hI⟩
  have hr : Set.range ⇑(Ψ₂.comp φ.toAlgHom) = Set.range fun h => map (Z.E.i : P →+* Z.E.Q) (Ψ h) := by
    ext f; constructor
    · rintro ⟨h, rfl⟩; exact ⟨h.1, by simp [hΨ₂, φ]⟩
    · rintro ⟨h, rfl⟩; exact ⟨φ.symm h, by simp [hΨ₂, φ]⟩
  have hJP : HasIndependentIntegralSpan (Ψ₂.comp φ.toAlgHom) :=
    ⟨z, fun l => ⟨by rw [hr]; exact mem_span_of_mem_span_subfield _ _ (hz l).1, (hz l).2⟩, hzind⟩
  have hts : ∀ m : Desingularization.NonarchimedeanAnalysis.FinBelow n s, t m.1 ∈ baseSubfield k t j := fun m =>
    IntermediateField.subset_adjoin k _ ⟨m.1, lt_of_lt_of_le m.2 hsj, rfl⟩
  have hStrictContraction : IsStrictContraction η₂ (Ψ₂.comp φ.toAlgHom) := by
    intro h hh I hI
    have := hCC K Z.E.Q v n s t (baseSubfield k t j) η₂ (Fin (n - j)) Ψ₂ hfr.gr hη₂ hts hF₂.ctr (h : K)
      (fun e => hh (Subtype.ext e)) I hI
    exact this
  have hH3' : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FiberSystemCloseToConstant t j s e' (fun h => η₂ h)
      (fun h => (Ψ₂.comp φ.toAlgHom) ⟨h, IntermediateField.mem_top⟩) := by
    obtain ⟨ρ, hρ, hb⟩ := hH3
    refine ⟨ρ, hρ, fun m h1 h2 => ?_⟩
    have e : (Ψ₂.comp φ.toAlgHom) ⟨t m, IntermediateField.mem_top⟩ = map (Z.E.i : P →+* Z.E.Q) (Ψ (t m)) := by
      simp [hΨ₂, φ]
    beta_reduce
    rw [e]; exact hb m h1 h2
  obtain ⟨κM, e0, e'', s0, ss, ρ, hρ, hpb, hs0B, hEFT, htriv, hbd⟩ := exists_pBasis_anchor_of_fiberSystemCloseToConstant hfr hsj η₂ hη₂ _ hH3'
  obtain ⟨E', H, Ψh, hΨh, hOv⟩ := hHull K Z.E.Q v G η₂ hfr.vff hfr.thick hη₂ hSm₂ Z.E.big ⊤ (baseSubfield k t j) 0 (n - j)
    (Ψ₂.comp φ.toAlgHom) (fun g => IntermediateField.mem_top) hPoly hJP hStrictContraction κM e0 e'' s0 ss ρ hρ hpb hs0B hEFT
    htriv hbd
  obtain ⟨Z', e, he, hei, -⟩ := hStartBC K P v G η n t s e' j hj hη hfr hsj Y hsF heF hkap W Z E'
  have hes : ∀ x, ‖e.symm x‖ = ‖x‖ := norm_symm_apply_of_isometry e he
  have hei' : ∀ x, e.symm (E'.i (Z.E.i x)) = Z'.E.i x := fun x => by
    rw [← hei, AlgEquiv.symm_apply_apply]
  have hη' : ∀ h, e.symm ((E'.i.comp (Z.E.i.comp η)) h) = (Z'.E.i.comp η) h := fun h => by
    simp only [AlgHom.comp_apply, hei']
  obtain ⟨c, hcA, hc0, hcH⟩ := hOv
  haveI : CompleteSpace E'.Q := Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.completeSpace_of_sphericallyComplete E'.big.sph
  obtain ⟨d₀, hd₀, hcd₀, hd₀c⟩ := exists_subst_inverse_of_isPolydiscAutomorphism hcA hc0
  have hHex : ∀ h : K, H.ex ⟨h, trivial⟩ =
      subst d₀ (map (E'.i : Z.E.Q →+* E'.Q) (map (Z.E.i : P →+* Z.E.Q) (Ψ h))) := by
    intro h
    rw [← subst_subst_of_subst_eq_X hc0 (fun l => (hd₀ l).2) hd₀c (H.ex ⟨h, trivial⟩), hcH, hΨh]
    simp [hΨ₂, φ]
  refine ⟨Z', E', e, H, fun l => map (e.symm : E'.Q →+* Z'.E.Q) (c l),
    fun l => map (e.symm : E'.Q →+* Z'.E.Q) (d₀ l), he, hη',
    fun l => hasIntegralCoeffs_map_and_constantCoeff_map _ hes ⟨(hcA.1 l).1, hc0 l⟩, fun l => hasIntegralCoeffs_map_and_constantCoeff_map _ hes (hd₀ l), fun l => ?_, fun h => ?_⟩
  · rw [← map_subst (hasSubst_of_constantCoeff_zero hc0), hcd₀, map_X]
  · rw [hHex, map_subst (hasSubst_of_constantCoeff_zero fun l => (hd₀ l).2)]
    congr 1
    ext I
    simp [coeff_map, hei']

end

end Desingularization.LogResolution.ArtinSchreierFlows.IsometricHull
