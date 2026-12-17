import Desingularization.LogResolution.ContractionFlows.CompositumSubfield
import Desingularization.LogResolution.FFiniteResolution.GroundChange.SmallFrameCoordinates
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.StartAnchor

theorem sphericallyComplete_top {E : Type u} [NormedField E] (h : Desingularization.AbsorbingWords.SphericallyComplete E) :
    Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E) := by
  intro S hS hP
  obtain ⟨c, hc⟩ := h ((fun a : (⊤ : Subfield E) × ℝ => ((a.1 : E), a.2)) '' S) (hS.image _) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨w, hw1, hw2⟩ := hP a ha b hb
    exact ⟨(w : E), by simpa [Metric.mem_closedBall, Subtype.dist_eq] using hw1,
      by simpa [Metric.mem_closedBall, Subtype.dist_eq] using hw2⟩)
  refine ⟨⟨c, Subfield.mem_top c⟩, ?_⟩
  simp only [Set.mem_iInter] at hc ⊢
  intro a ha
  have := hc ((a.1 : E), a.2) ⟨a, ha, rfl⟩
  simpa [Metric.mem_closedBall, Subtype.dist_eq] using this

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

def IsStartAnchor (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F) (alc : Y.T.an.kst →+* Z.Kb) : Prop :=
  (∀ c, alc c ∈ coeffFieldAdjoinClosure Z ∧ ‖alc c‖ ≤ 1) ∧ (∀ i, alc (Δ.Fr.s0 i) = embeddingHom Z (Δ.Fr.al (Δ.Fr.s0 i))) ∧
    ∃ r : ℝ, r < 1 ∧ ∀ c, ‖alc c - embeddingHom Z (Δ.Fr.al c)‖ ≤ r

lemma embeddingHom_tGeneratorCoeff_mem_coeffFieldAdjoinClosure (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F) (i : Fin Δ.Fr.nt) :
    embeddingHom Z (Δ.Fr.a (Δ.Fr.tIdx i) ⟨0, Δ.Fr.m_pos⟩) ∈ coeffFieldAdjoinClosure Z := by
  classical
  obtain ⟨a0, ha0, hh0⟩ := F.one
  set r' := Fin.cast Δ.M1_eq (Δ.Fr.tIdx i) with hr'
  have hsum : η (F.h1 r') = F.a r' a0 := by
    rw [F.a_eq r', Finset.sum_eq_single a0]
    · rw [hh0, map_one, mul_one]
    · intro l _ hl
      have hl' : ((Fin.cast Δ.em.symm l : Fin Δ.Fr.m) : ℕ) ≠ 0 := by
        intro h0; apply hl; apply Fin.ext; simp only [Fin.val_cast] at h0; rw [h0, ha0]
      have := Δ.a_eq (Δ.Fr.tIdx i) (Fin.cast Δ.em.symm l)
      rw [Δ.Fr.t_row i _ hl', Fin.cast_cast, Fin.cast_eq_self] at this
      rw [← this]; simp
    · intro h; exact absurd (Finset.mem_univ a0) h
  have hval : ((Δ.Fr.a (Δ.Fr.tIdx i) ⟨0, Δ.Fr.m_pos⟩ : Y.T.K') : P) = η (Y.T.tb (Fin.cast Δ.nt_eq i)) := by
    rw [Δ.a_eq, ← Δ.t_idx i, ← hr', hsum]
    congr 1; apply Fin.ext; simp [ha0]
  set i' := Fin.cast Δ.nt_eq i with hi'
  have hB : Y.T.tb i' ∈ baseSubfield k t (j + 1) := by
    rw [Y.tb_eq i']
    exact mem_baseSubfield_of_lt _ (by simpa using (Fin.cast Y.l_eq i').2)
  have e : Δ.Fr.a (Δ.Fr.tIdx i) ⟨0, Δ.Fr.m_pos⟩ = ⟨η (Y.T.tb i'), eta_mem_coeffField_of_mem_baseSubfield hB⟩ := Subtype.ext hval
  rw [e]; exact embeddingHom_mem_coeffFieldAdjoinClosure_of_mem_baseSubfield Z hB

theorem exists_isUnit_det_near_embedding_isAlgebraic [Fact p.Prime] [CharP k p] (hT3 : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.ExistsEtaleExtensionContainingFrame.{u} p)
    (hON : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.PreservesResidueOrthonormalityIntoComplete.{u} p) (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F) (hw : Δ.IsWound)
    (hRel : Desingularization.LogResolution.FFiniteRings.GroundFieldChange.GroundFrameCorrespondence.RelationConclusion p Δ.Fr)
    (ze : Fin Δ.Fr.e'' → Fin Δ.Fr.m → Y.T.K') (hze : ∀ b l, ‖ze b l‖ ≤ Δ.Fr.ρ)
    (hrow : ∀ b, Sum.elim (fun l => (Pi.single l 1 : Fin Δ.Fr.m → Y.T.K')) (fun r => Δ.Fr.a r) (Δ.Fr.ssIdx b) -
      Δ.Fr.al (Δ.Fr.ss b) • (Pi.single ⟨0, Δ.Fr.m_pos⟩ 1 : Fin Δ.Fr.m → Y.T.K') = Matrix.vecMul (ze b) Δ.Fr.M)
    (alc : Y.T.an.kst →+* Z.Kb) (halc : IsStartAnchor Z F Δ alc) :
    ∃ M' : Matrix (Fin Δ.Fr.m) (Fin Δ.Fr.m) Z.Kb, IsUnit M'.det ∧
      WoundFrames.IsFrameDistLE M' (Δ.Fr.M.map (embeddingHom Z)) 1 ∧ ∀ a l, IsAlgebraic (compositumClosure Z) ((M' a l : Z.Kb) : Z.E.Q) := by
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CharP Y.T.K' p := Y.T.K'.subtype.charP Subtype.val_injective p
  haveI : CompleteSpace Z.E.Q := Desingularization.LogResolution.FiberSystems.TranslationComposition.completeSpace_of_sphericallyComplete Z.E.big.sph
  haveI : CompleteSpace Z.Kb := Z.Kb_closed.completeSpace_coe
  haveI : CompleteSpace Y.T.K' := Desingularization.LogResolution.FiberSystems.TranslationComposition.completeSpace_of_sphericallyComplete Y.T.sph
  let F' : WoundFrames.FFiniteGroundFrame p Y.T.K' Y.T.an.kst := { Δ.Fr with j := j + 1, u := Y.T.u, opb := Y.T.opb }
  let φ : Y.T.K' →+* coeffFieldImage Z :=
    { toFun := fun x => ⟨kappaHom Z x, kappaHom_mem_coeffFieldImage Z x⟩
      map_one' := Subtype.ext (map_one _)
      map_mul' := fun x y => Subtype.ext (map_mul _ x y)
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun x y => Subtype.ext (map_add _ x y) }
  have hφs : Function.Surjective φ := by
    rintro ⟨y, x, rfl⟩; exact ⟨x, rfl⟩
  have hφn : ∀ x, ‖φ x‖ = ‖x‖ := fun x => norm_kappaHom Z x
  have hsph : Desingularization.AbsorbingWords.SphericallyComplete (coeffFieldImage Z) := by
    refine sphericallyComplete_of_surjective_isometry φ hφs (fun x y => ?_) Y.T.sph
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, hφn]
  have hP : ∀ x ∈ F'.P, embeddingHom Z x ∈ coeffFieldImage Z := fun x hx => by
    rw [embeddingHom_eq_kappaHom_of_mem_perfectSubfield Z x ((Δ.P_eq x).1 hx)]; exact kappaHom_mem_coeffFieldImage Z x
  have hopb1 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (fun a => φ (Y.T.u a)) := isOrthonormalPBasis_map_of_isometry φ hφs hφn Y.T.u Y.T.opb
  have hopb2 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => ((φ (Y.T.u a) : coeffFieldImage Z) : Z.Kb)) fun _ : Fin 1 => startCoordinate Z) := by
    have : Sum.elim (fun a => ((φ (Y.T.u a) : coeffFieldImage Z) : Z.Kb)) (fun _ : Fin 1 => startCoordinate Z) = Z.us := by
      funext x; rcases x with a | a
      · exact Subtype.ext (Z.us_eq.1 a).symm
      · rw [Fin.fin_one_eq_zero a]; rfl
    rw [this]; exact Z.opb_s
  have hopb3 : Desingularization.NonarchimedeanAnalysis.IsOrthonormalPBasis p (Sum.elim (fun a => embeddingHom Z (F'.u a)) fun _ : Fin 1 => startCoordinate Z) := by
    have : Sum.elim (fun a => embeddingHom Z (F'.u a)) (fun _ : Fin 1 => startCoordinate Z) = Z.ue := by
      funext x; rcases x with a | a
      · exact Subtype.ext (Z.ue_eq.1 a).symm
      · exact Subtype.ext (by rw [Sum.elim_inr, coe_startCoordinate, Z.ue_eq.2])
    rw [this]; exact Z.opb_e
  have hON' : ∀ (H : Type u) [NormedField H] [IsUltrametricDist H] [CompleteSpace H] (T' : Y.T.K' →+* H),
      (∀ y, ‖T' y‖ = ‖y‖) → F'.PreservesResidueOrthonormality T' := fun H _ _ _ T' hT' =>
    hON Y.T.K' Y.T.an.kst F' (sphericallyComplete_top Y.T.sph) H T' hT'
  obtain ⟨halc1, halc2, halc3⟩ := halc
  obtain ⟨θ, g, K1, hK1, hgm, -, hgθ, -, -, M', hMFrame, hMW⟩ :=
    hT3 Y.T.K' Z.Kb Y.T.an.kst F' (embeddingHom Z) (coeffFieldImage Z) (coeffFieldAdjoinClosure Z) (j + 1) 1 1 (fun a => φ (Y.T.u a)) (fun _ => startCoordinate Z)
      (fun _ => startCoordinate Z) alc ze Δ.Ibar_eq hw hON' hRel hze hrow (norm_embeddingHom Z) hsph hP hopb1 hopb2 hopb3 rfl
      (fun i => embeddingHom_tGeneratorCoeff_mem_coeffFieldAdjoinClosure Z F Δ i) halc1 halc2 halc3
  refine ⟨M', isUnit_det_of_lowerTriangular M' (fun a => ?_) hMFrame.2.1, hMW, ?_⟩
  · rw [hMFrame.1 a]; exact (map_ne_zero _).2 (Δ.Fr.diag a).2
  have hKc := coe_mem_compositumClosure_of_mem_coeffFieldAdjoinClosure Z
  let ψc : coeffFieldAdjoinClosure Z →+* compositumClosure Z :=
    { toFun := fun z => ⟨((z : Z.Kb) : Z.E.Q), hKc z z.2⟩
      map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl, map_add' := fun _ _ => rfl }
  have hθa : IsAlgebraic (compositumClosure Z) ((θ : Z.Kb) : Z.E.Q) := by
    refine ⟨g.map ψc, (hgm.map ψc).ne_zero, ?_⟩
    have hc : (algebraMap (compositumClosure Z) Z.E.Q).comp ψc = Z.Kb.subtype.comp (algebraMap (coeffFieldAdjoinClosure Z) Z.Kb) :=
      RingHom.ext fun _ => rfl
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hc,
      show ((θ : Z.Kb) : Z.E.Q) = Z.Kb.subtype θ from rfl, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, hgθ, map_zero]
  let S := (algebraicClosure (compositumClosure Z) Z.E.Q).toSubfield
  have hS : ∀ w ∈ compositumClosure Z, w ∈ S := fun w hw =>
    mem_algebraicClosure_iff.2 (isAlgebraic_algebraMap (⟨w, hw⟩ : compositumClosure Z))
  have hK1S : coeffFieldAdjoinClosure Z ⊔ Subfield.closure {θ} ≤ S.comap Z.Kb.subtype := by
    refine sup_le (fun w hw => Subfield.mem_comap.2 (hS _ (hKc w hw))) ?_
    rw [Subfield.closure_le, Set.singleton_subset_iff]
    exact Subfield.mem_comap.2 (mem_algebraicClosure_iff.2 hθa)
  intro a l
  have := hMFrame.2.2 a l
  rw [hK1] at this
  exact mem_algebraicClosure_iff.1 (Subfield.mem_comap.1 (hK1S this))

end

variable (k : Type u) [Field k] (p : ℕ)

def StartAnchorExists : Prop := ForallFlatLevel k p fun {_ _ _ _ _ _ _ _ _ _ _ _} _ Y => ∀ (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) (Δ : FrobeniusFiniteFrameDatum F), Δ.IsWound →
  ∀ (W : LineFlow Y) (Z : FlowStartData W), ∃ alc : Y.T.an.kst →+* Z.Kb, IsStartAnchor Z F Δ alc

end Desingularization.LogResolution.ArtinSchreierFlows.StartAnchor
