import Desingularization.LogResolution.ContractionFlows.CoefficientFieldEmbedding
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.FiberSystems Desingularization.LogResolution.DeckTransformations MvPowerSeries Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition

universe u
namespace Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p n j : ℕ} {η : K →ₐ[k] P} {t : Fin n → K} {hj : j + 1 ≤ n}
  {Y : DescentLevel p η t (j + 1) hj .flat} {W : LineFlow Y} (Z : FlowStartData W)

lemma embedding_mem_coeffSubfield (x : Y.T.K') : Z.E.i x ∈ Z.Kb := by
  have hc := Z.Z.cst ⟨Z.E.i x, embedding_mem_imageAmbientField Z (Y.T.le₂ x.2)⟩
    ⟨PowerSeries.C ⟨Z.E.i x, embedding_mem_imageAmbientField Z (Y.T.le₂ x.2)⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ rfl
  have h2 := Z.Kb_mem ⟨PowerSeries.C ⟨Z.E.i x, embedding_mem_imageAmbientField Z (Y.T.le₂ x.2)⟩, Desingularization.NonarchimedeanAnalysis.PolydiscSeriesComposition.hasBoundedCoeffs_C _⟩ (fun m => by
    rcases m with _ | m
    · exact ⟨x, by simp⟩
    · exact ⟨0, by simp [PowerSeries.coeff_C]⟩)
  rw [hc] at h2; exact h2

noncomputable def embeddingHom : Y.T.K' →+* Z.Kb where
  toFun x := ⟨Z.E.i x, embedding_mem_coeffSubfield Z x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

noncomputable def kappaHom : Y.T.K' →+* Z.Kb where
  toFun x := ⟨Z.κ x, coeffFieldEmbedding_mem_coeffSubfield Z x⟩
  map_one' := Subtype.ext (by simp)
  map_mul' x y := Subtype.ext (by simp)
  map_zero' := Subtype.ext (by simp)
  map_add' x y := Subtype.ext (by simp)

@[simp] lemma coe_embeddingHom (x : Y.T.K') : ((embeddingHom Z x : Z.Kb) : Z.E.Q) = Z.E.i x := rfl
@[simp] lemma coe_kappaHom (x : Y.T.K') : ((kappaHom Z x : Z.Kb) : Z.E.Q) = Z.κ x := rfl

lemma norm_embeddingHom (x : Y.T.K') : ‖embeddingHom Z x‖ = ‖x‖ := Z.E.iso _
lemma norm_kappaHom (x : Y.T.K') : ‖kappaHom Z x‖ = ‖x‖ := Z.κ_iso x

noncomputable def startCoordinate : Z.Kb := Z.us (.inr 0)
lemma coe_startCoordinate : ((startCoordinate Z : Z.Kb) : Z.E.Q) = Z.b₀ := Z.us_eq.2 0

noncomputable def coeffFieldImage : Subfield Z.Kb := (kappaHom Z).fieldRange
noncomputable def coeffFieldAdjoinClosure : Subfield Z.Kb :=
  (coeffFieldImage Z ⊔ Subfield.closure (Set.range fun _ : Fin 1 => startCoordinate Z)).topologicalClosure

lemma kappaHom_mem_coeffFieldImage (x : Y.T.K') : kappaHom Z x ∈ coeffFieldImage Z := ⟨x, rfl⟩
lemma coeffFieldImage_le_coeffFieldAdjoinClosure : coeffFieldImage Z ≤ coeffFieldAdjoinClosure Z := le_sup_left.trans (Subfield.le_topologicalClosure _)
lemma startCoordinate_mem_coeffFieldAdjoinClosure : startCoordinate Z ∈ coeffFieldAdjoinClosure Z :=
  Subfield.le_topologicalClosure _ (le_sup_right (a := coeffFieldImage Z) (Subfield.subset_closure ⟨0, rfl⟩))

lemma embeddingHom_eq_kappaHom_of_mem_perfectSubfield (x : Y.T.K') (hx : (x : P) ∈ Y.T.P₀) : embeddingHom Z x = kappaHom Z x :=
  Subtype.ext (by simp [coeffFieldEmbedding_eq_embedding_of_mem_perfectSubfield Z x hx])

lemma mem_baseSubfield_of_lt (m : Fin n) (hm : (m : ℕ) < j + 1) : t m ∈ baseSubfield k t (j + 1) :=
  IntermediateField.subset_adjoin _ _ ⟨m, hm, rfl⟩

lemma eta_mem_coeffField_of_mem_baseSubfield {h : K} (hh : h ∈ baseSubfield k t (j + 1)) : η h ∈ Y.T.K' :=
  Y.T.B₀_le h (Y.B₀_eq ▸ hh)

def comapIntermediateField (A : Subfield P) (hk : ∀ c : k, algebraMap k P c ∈ A) : IntermediateField k K :=
  { A.comap (η : K →+* P) with
    algebraMap_mem' := fun c => by
      show η (algebraMap k K c) ∈ A
      rw [AlgHom.commutes]; exact hk c }

lemma embeddingHom_mem_coeffFieldAdjoinClosure_of_mem_baseSubfield {h : K} (hh : h ∈ baseSubfield k t (j + 1)) : embeddingHom Z ⟨η h, eta_mem_coeffField_of_mem_baseSubfield hh⟩ ∈ coeffFieldAdjoinClosure Z := by
  let A : Subfield P := ((coeffFieldAdjoinClosure Z).comap (embeddingHom Z)).map Y.T.K'.subtype
  have hA : ∀ x : Y.T.K', embeddingHom Z x ∈ coeffFieldAdjoinClosure Z → (x : P) ∈ A := fun x hx => ⟨x, hx, rfl⟩
  have hk : ∀ c : k, algebraMap k P c ∈ A := fun c => by
    have hP := Y.T.P₀_k c
    have := hA ⟨_, Y.T.le₁ hP⟩ (by rw [embeddingHom_eq_kappaHom_of_mem_perfectSubfield Z _ hP]; exact coeffFieldImage_le_coeffFieldAdjoinClosure Z (kappaHom_mem_coeffFieldImage Z _))
    exact this
  have hle : baseSubfield k t (j + 1) ≤ comapIntermediateField (η := η) A hk := by
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨m, hm, rfl⟩
    have hmK : η (t m) ∈ Y.T.K' := eta_mem_coeffField_of_mem_baseSubfield (mem_baseSubfield_of_lt m hm)
    show η (t m) ∈ A
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hlt | heq
    · refine hA ⟨η (t m), hmK⟩ ?_
      have hB : t m ∈ baseSubfield k t j := IntermediateField.subset_adjoin _ _ ⟨m, hlt, rfl⟩
      have hfix := W.apply_eq_C_of_base ⟨η (t m), hmK⟩ (t m) hB rfl
      have : embeddingHom Z ⟨η (t m), hmK⟩ = kappaHom Z ⟨η (t m), hmK⟩ :=
        Subtype.ext (by simp [coeffFieldEmbedding_eq_embedding_of_flowHom_eq_C Z _ hfix])
      rw [this]; exact coeffFieldImage_le_coeffFieldAdjoinClosure Z (kappaHom_mem_coeffFieldImage Z _)
    · have hms : m = Fin.castLE hj (Fin.last j) := Fin.ext (by simp [heq])
      refine hA ⟨η (t m), hmK⟩ ?_
      have hlP : ((W.lam : Y.T.K') : P) ∈ Y.T.P₀ := W.lam_mem.1
      have e : embeddingHom Z ⟨η (t m), hmK⟩ = kappaHom Z ⟨η (t m), hmK⟩ + kappaHom Z W.lam * startCoordinate Z := by
        apply Subtype.ext
        have := coeffFieldEmbedding_lastCoord Z ⟨η (t m), hmK⟩ (by simp [lastCoord, hms])
        simp only [coe_embeddingHom, Subfield.coe_add, Subfield.coe_mul, coe_kappaHom, coe_startCoordinate]
        rw [this, coeffFieldEmbedding_eq_embedding_of_mem_perfectSubfield Z _ hlP]; ring
      rw [e]
      exact (coeffFieldAdjoinClosure Z).add_mem (coeffFieldImage_le_coeffFieldAdjoinClosure Z (kappaHom_mem_coeffFieldImage Z _))
        ((coeffFieldAdjoinClosure Z).mul_mem (coeffFieldImage_le_coeffFieldAdjoinClosure Z (kappaHom_mem_coeffFieldImage Z _)) (startCoordinate_mem_coeffFieldAdjoinClosure Z))
  obtain ⟨x, hx, hxe⟩ := hle hh
  have : x = ⟨η h, eta_mem_coeffField_of_mem_baseSubfield hh⟩ := Subtype.ext hxe
  rw [← this]; exact hx

noncomputable def groundImageSubring : Subring Z.E.Q := ((Z.E.i : P →+* Z.E.Q).comp (η : K →+* P)).range
noncomputable def compositumSubfield : Subfield Z.E.Q := Z.κ.fieldRange ⊔ Subfield.closure (groundImageSubring Z : Set Z.E.Q)
noncomputable def compositumClosure : Subfield Z.E.Q := (compositumSubfield Z).topologicalClosure

lemma coeffFieldEmbedding_mem_compositumSubfield (x : Y.T.K') : Z.κ x ∈ compositumSubfield Z := le_sup_left (a := Z.κ.fieldRange) ⟨x, rfl⟩
lemma embedding_eta_mem_compositumSubfield (h : K) : Z.E.i (η h) ∈ compositumSubfield Z :=
  le_sup_right (a := Z.κ.fieldRange) (Subfield.subset_closure ⟨h, rfl⟩)

lemma eta_lastCoord_mem_coeffField : η (lastCoord t hj) ∈ Y.T.K' := eta_mem_coeffField_of_mem_baseSubfield (mem_baseSubfield_of_lt _ (by simp))

lemma coeffFieldEmbedding_slope_ne_zero : Z.κ W.lam ≠ 0 := by
  rw [coeffFieldEmbedding_eq_embedding_of_mem_perfectSubfield Z _ W.lam_mem.1]
  exact (map_ne_zero Z.E.i).2 fun h => W.lam_mem.2 (Subtype.ext h)

lemma variableImage_eq : (Z.b₀ : Z.E.Q) = (Z.E.i (η (lastCoord t hj)) - Z.κ ⟨η (lastCoord t hj), eta_lastCoord_mem_coeffField⟩) / Z.κ W.lam := by
  have e := coeffFieldEmbedding_lastCoord Z ⟨η (lastCoord t hj), eta_lastCoord_mem_coeffField⟩ rfl
  rw [← coeffFieldEmbedding_eq_embedding_of_mem_perfectSubfield Z W.lam W.lam_mem.1] at e
  rw [eq_div_iff (coeffFieldEmbedding_slope_ne_zero Z)]
  linear_combination e

lemma variableImage_mem_compositumSubfield : (Z.b₀ : Z.E.Q) ∈ compositumSubfield Z := by
  rw [variableImage_eq Z]
  exact (compositumSubfield Z).div_mem ((compositumSubfield Z).sub_mem (embedding_eta_mem_compositumSubfield Z _) (coeffFieldEmbedding_mem_compositumSubfield Z _)) (coeffFieldEmbedding_mem_compositumSubfield Z _)

lemma coe_mem_compositumClosure_of_mem_coeffFieldAdjoinClosure : ∀ z ∈ coeffFieldAdjoinClosure Z, ((z : Z.Kb) : Z.E.Q) ∈ compositumClosure Z := by
  have hcl : IsClosed (((compositumClosure Z).comap Z.Kb.subtype : Subfield Z.Kb) : Set Z.Kb) :=
    (Subfield.isClosed_topologicalClosure _).preimage continuous_subtype_val
  have hle : coeffFieldImage Z ⊔ Subfield.closure (Set.range fun _ : Fin 1 => startCoordinate Z) ≤ (compositumClosure Z).comap Z.Kb.subtype := by
    refine sup_le ?_ (Subfield.closure_le.2 ?_)
    · rintro _ ⟨x, rfl⟩
      exact Subfield.le_topologicalClosure _ (coeffFieldEmbedding_mem_compositumSubfield Z x)
    · rintro _ ⟨_, rfl⟩
      show ((startCoordinate Z : Z.Kb) : Z.E.Q) ∈ compositumClosure Z
      rw [coe_startCoordinate]; exact Subfield.le_topologicalClosure _ (variableImage_mem_compositumSubfield Z)
  intro z hz
  exact Subfield.topologicalClosure_minimal _ hle hcl hz

end

end Desingularization.LogResolution.ArtinSchreierFlows.DoubleTaylorSubstitution
