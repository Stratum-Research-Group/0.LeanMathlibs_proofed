import Desingularization.LogResolution.PolydiscSubstitutions.BaseSubfield
open MvPowerSeries
open scoped NNReal

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y}

omit [NormedField P] [IsUltrametricDist P] [Algebra k P] in
lemma baseSubfield_eq_adjoin {n j : ℕ} {t : Fin n → K} (hjn : j ≤ n) :
    baseSubfield k t j = IntermediateField.adjoin k (Set.range fun i : Fin j => t (Fin.castLE hjn i)) := by
  unfold baseSubfield
  congr 1
  ext x
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact ⟨⟨m, hm⟩, congrArg t (Fin.ext rfl)⟩
  · rintro ⟨m, rfl⟩
    exact ⟨Fin.castLE hjn m, by simp, rfl⟩

theorem exists_isCompatibleSetting_of_valuedPBasisFrame [Fact p.Prime] [CharP k p] (v : Valuation K ℝ≥0) (s : ℕ) (hv : ∀ g, ‖η g‖ = v g)
    {G : GroundField p K v} {e' : ℕ} (hfr : ValuedPBasisFrame k p v G t s e') (hs : s ≤ j) (Z : FlowStartData W) (hprim : Z.IsSeparablyClosedResidue)
    (an : GroundFieldApproximation p (Z.E.i.comp η).toRingHom Z.κ.fieldRange) (hkst : an.kst = Y.T.an.kst)
    (hal : ∀ (c : K) (hc : c ∈ an.kst) (hc' : c ∈ Y.T.an.kst),
      ((an.al ⟨c, hc⟩ : Z.κ.fieldRange) : Z.E.Q) = Z.κ (Y.T.an.al ⟨c, hc'⟩))
    (hs0 : ∀ i, ∃ m : Fin n, (m : ℕ) < j ∧ (an.s0 i : K) = t m)
    (hiso : ∀ g : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) Z.E.Q, Desingularization.NonarchimedeanAnalysis.HasBoundedCoeffs g →
      Desingularization.NonarchimedeanAnalysis.supNorm (subst (baseSeriesAtStart Z) g : MvPowerSeries (Fin n ⊕ Fin 1) Z.E.Q) = Desingularization.NonarchimedeanAnalysis.supNorm g)
    (hsurj : ∀ (E : BigIsometricExtension k Z.E.Q) (z : Fin (j + 1) → E.Q), Desingularization.NonarchimedeanAnalysis.Polydisc.InOpenUnitPolydisc z → ∃ a : Fin n ⊕ Fin 1 → E.Q,
      (∀ m, ‖a m‖ < 1) ∧ ∀ i, Desingularization.NonarchimedeanAnalysis.evalTsum a (map (E.i : Z.E.Q →+* E.Q) (baseSeriesAtStart Z i)) = z i)
    (hact : ∀ (E : BigIsometricExtension k Z.E.Q) (g : E.Q ≃ₐ[k] E.Q), IsIsometryFixing (Set.range fun h => E.i (Z.E.i (η h))) g →
      ∃ (τ : Fin n ⊕ Fin 1 → MvPowerSeries (Fin n ⊕ Fin 1) E.Q) (σ : Fin (j + 1) → Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries (j + 1) E.Q),
        (∀ m, CoeffNormLeOne (τ m) ∧ constantCoeff (τ m) = 0) ∧
        ‖Matrix.det (Matrix.of fun l m => coeff (Finsupp.single m 1) (τ l))‖ = 1 ∧ Desingularization.NonarchimedeanAnalysis.Polydisc.IsPolydiscAutomorphism σ ∧
        (∀ i, constantCoeff (σ i) = 0) ∧
        (∀ (h : K) (x : Z.N), (x : Z.E.Q) = Z.E.i (η h) →
          subst τ (map ((g : E.Q →+* E.Q).comp (E.i : Z.E.Q →+* E.Q)) (Z.taylor x)) =
            map (E.i : Z.E.Q →+* E.Q) (Z.taylor x)) ∧
        (∀ l, subst τ (map ((g : E.Q →+* E.Q).comp (E.i : Z.E.Q →+* E.Q)) (baseSeriesAtStart Z l)) =
          subst (fun l' => map (E.i : Z.E.Q →+* E.Q) (baseSeriesAtStart Z l')) (σ l))) :
    ∃ T, Z.IsCompatibleSetting T := by
  let T : UltrametricSetting p (Z.E.i.comp η) n 1 (j + 1) :=
    { B₀ := baseSubfield k t j
      P₀ := Y.T.P₀.map (Z.E.i : P →+* Z.E.Q)
      K' := Z.κ.fieldRange
      KK := Z.N
      P₀_k := fun c => by
        rw [← Z.E.i.commutes c]
        exact Subfield.mem_map.2 ⟨_, Y.T.P₀_k c, rfl⟩
      P₀_perf := fun x hx => by
        obtain ⟨y, hy, rfl⟩ := Subfield.mem_map.1 hx
        obtain ⟨z, hz, rfl⟩ := Y.T.P₀_perf y hy
        exact ⟨Z.E.i z, Subfield.mem_map.2 ⟨z, hz, rfl⟩, (map_pow _ _ _).symm⟩
      P₀_onto := fun r hr => by
        obtain ⟨x, hx, hn⟩ := Y.T.P₀_onto r hr
        exact ⟨Z.E.i x, Subfield.mem_map.2 ⟨x, hx, rfl⟩, by rw [Z.E.iso, hn]⟩
      le₁ := map_perfectSubfield_le_fieldRange_coeffFieldEmbedding Z
      le₂ := fieldRange_coeffFieldEmbedding_le_ambientField Z
      B₀_le := fun h hh => embedding_mem_fieldRange_of_mem_baseSubfield Z h hh
      L_le := fun h => embedding_mem_ambientField Z h
      sph := sphericallyComplete_fieldRange_coeffFieldEmbedding Z
      closed := Z.Z.closed
      small := Z.small
      u := fun i => Z.κ.rangeRestrictField (Y.T.u i)
      opb := isOrthonormalPBasis_rangeRestrict_baseCoords Z
      ε := Z.ε
      opbK := Z.opbN
      taylor := Z.taylor
      constantCoeff_taylor := Z.constantCoeff_taylor
      taylor_ambientCoords := Z.taylor_ambientCoords
      norm_coeff_taylor_le := Z.norm_coeff_taylor_le
      Φ := (MvPowerSeries.mapAlgHom (σ := Fin n) Z.E.i).comp Y.T.Φ
      vc := isVirtualCoordinates_comp_of_isometry Y.T.vc Z.E.i Z.E.iso
      taylor_map_eq_subst := fun h => taylor_embedding_eq_subst_seriesEmbedding Z h
      st := baseSeriesAtStart Z
      st_eq := fun i => rfl
      st_iso := hiso
      st_surj := hsurj
      act := fun E g hg => by
        obtain ⟨τ, σ, h1, h2, h3, h4, h5, h6⟩ := hact E g hg
        exact ⟨τ, σ, h1, h2, h3, h4, fun h => h5 h ⟨_, embedding_mem_ambientField Z h⟩ rfl, h6⟩
      grB := fun h N hh => exists_sum_baseSubfield_mul_pow_norm_sub_lt Z v s hv hfr hs h N hh
      prim := fun x hx g hg h1 h2 h3 => hprim x
        (sup_le (fieldRange_coeffFieldEmbedding_le_ambientField Z) (fun y hy => by
          obtain ⟨h, rfl⟩ := (AlgHom.mem_fieldRange).1 hy
          exact embedding_mem_ambientField Z h) hx) g hg h1 h2 h3
      l := j
      tb := fun i : Fin j => t (Fin.castLE (by omega) i)
      B0_eq := baseSubfield_eq_adjoin (by omega)
      an := an
      s0_mem := fun i => by
        obtain ⟨m, hm, he⟩ := hs0 i
        exact ⟨⟨m, hm⟩, he.trans (congrArg t (Fin.ext rfl))⟩ }
  refine ⟨T, ?_⟩
  exact { B := rfl, P₀ := rfl, K' := rfl, KK := rfl, u := fun i => rfl, ε := fun a => rfl
          taylor_eq := fun x x' h => congrArg Z.taylor (Subtype.ext h)
          l_eq := rfl
          tb_eq := fun i h₁ h₂ => congrArg t (Fin.ext rfl)
          kst_eq := hkst
          al_eq := hal }

end
end Desingularization.LogResolution.ArtinSchreierFlows.PPowSumApproximation
