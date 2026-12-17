import Desingularization.LogResolution.OrthonormalFrames.CompTaylorHom
open MvPowerSeries Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Polynomial

universe u
namespace Desingularization.LogResolution.DeckTransformations.BinomialShiftMatrix

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind}
  (Y : DescentLevel p η t j hj κ) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

lemma map_mem_of_mem_baseField (Z : Subfield P) (hk : ∀ c : k, algebraMap k P c ∈ Z)
    (ht : ∀ m : Fin j, η (t (Fin.castLE hj m)) ∈ Z) : ∀ h ∈ Y.T.B₀, η h ∈ Z := by
  let E₀ : IntermediateField k P := Z.toIntermediateField hk
  have hle : baseSubfield k t j ≤ E₀.comap η := by
    rw [baseSubfield, IntermediateField.adjoin_le_iff]
    rintro _ ⟨m, hm, rfl⟩
    have hm' : Fin.castLE hj ⟨m, hm⟩ = m := Fin.ext rfl
    show η (t m) ∈ Z
    rw [← hm']
    exact ht _
  intro h hh
  rw [Y.B₀_eq] at hh
  exact hle hh

noncomputable def generatingSet (β : Fin j → G.O) : Set G.E :=
  Set.range (fun c : k => G.ψ (algebraMap P G.O (algebraMap k P c))) ∪ Set.range fun m => G.ψ (β m)

lemma compTaylorHom_mem_closure_generatingSet (h4 : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → Y.tay' x = MvPowerSeries.C (x : P))
    (h6 : ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m)
    (β : Fin j → G.O) (hβ : ∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Y.β' m) (h : K) (hh : h ∈ Y.T.B₀) :
    compTaylorHom Y G ⟨η h, Y.T.B₀_le h hh⟩ ∈ Subfield.closure (generatingSet G (k := k) β) := by
  let Z : Subfield P := ((Subfield.closure (generatingSet G (k := k) β)).comap (compTaylorHom Y G)).map Y.T.K'.subtype
  have hZ : ∀ x : P, x ∈ Z ↔
      ∃ hx : x ∈ Y.T.K', compTaylorHom Y G ⟨x, hx⟩ ∈ Subfield.closure (generatingSet G (k := k) β) := by
    intro x
    rw [Subfield.mem_map]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.2, hy⟩
    · rintro ⟨hx, h⟩
      exact ⟨⟨x, hx⟩, h, rfl⟩
  have key := map_mem_of_mem_baseField Y Z (fun c => by
      have hc0 := Y.T.P₀_k c
      rw [hZ]
      refine ⟨Y.T.le₁ hc0, ?_⟩
      rw [compTaylorHom_of_mem_perfectSubfield Y G h4 _ hc0]
      exact Subfield.subset_closure (Or.inl ⟨c, rfl⟩))
    (fun m => by
      have hx : η (t (Fin.castLE hj m)) ∈ Y.T.K' := Y.T.B₀_le _ (by
        rw [Y.B₀_eq]
        exact IntermediateField.subset_adjoin _ _ ⟨_, m.2, rfl⟩)
      rw [hZ]
      refine ⟨hx, ?_⟩
      rw [compTaylorHom_eq_embedding_of_eq_map_generator Y G h6 β hβ m ⟨_, hx⟩ rfl]
      exact Subfield.subset_closure (Or.inr ⟨m, rfl⟩)) h hh
  obtain ⟨_, h'⟩ := (hZ _).1 key
  exact h'

def baseFieldToCoeffField : Y.T.B₀ →+* Y.T.K' :=
  ((η : K →+* P).comp Y.T.B₀.val.toRingHom).codRestrict Y.T.K' fun h => Y.T.B₀_le h h.2

lemma exists_monic_separable_eval_compTaylorHom_eq_zero (h4 : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → Y.tay' x = MvPowerSeries.C (x : P))
    (h6 : ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m)
    (β : Fin j → G.O) (hβ : ∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Y.β' m) (x : Y.T.K')
    (hf : ∃ f : Polynomial K, f.Monic ∧ (∀ i, f.coeff i ∈ Y.T.B₀) ∧ f.Separable ∧
      f.eval₂ (η : K →+* P) x = 0) :
    ∃ g : Polynomial G.E, g.Monic ∧ (∀ i, g.coeff i ∈ Subfield.closure (generatingSet G (k := k) β)) ∧
      g.eval (compTaylorHom Y G x) = 0 ∧ g.Separable := by
  obtain ⟨f, hmon, hco, hsep, hev⟩ := hf
  have hl : f ∈ Polynomial.lifts (algebraMap Y.T.B₀ K) :=
    (Polynomial.lifts_iff_coeff_lifts f).2 fun i => ⟨⟨_, hco i⟩, rfl⟩
  obtain ⟨f₀, hf₀, -, hm₀⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl hmon
  have hs₀ : f₀.Separable := by
    rw [← Polynomial.separable_map (algebraMap Y.T.B₀ K), hf₀]
    exact hsep
  refine ⟨f₀.map ((compTaylorHom Y G).comp (baseFieldToCoeffField Y)), hm₀.map _, fun i => ?_, ?_, hs₀.map⟩
  · rw [Polynomial.coeff_map, RingHom.comp_apply]
    exact compTaylorHom_mem_closure_generatingSet Y G h4 h6 β hβ _ (f₀.coeff i).2
  · rw [Polynomial.eval_map, ← Polynomial.hom_eval₂]
    have h0 : f₀.eval₂ (baseFieldToCoeffField Y) x = 0 := by
      apply Subtype.ext
      have e := Polynomial.hom_eval₂ f₀ (baseFieldToCoeffField Y) Y.T.K'.subtype x
      simp only [Subfield.coe_subtype] at e
      rw [e]
      rw [Subfield.coe_zero, ← hev, ← hf₀, Polynomial.eval₂_map]
      rfl
    rw [h0, map_zero]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P]
  [Algebra k P] {p : ℕ} {η : K →ₐ[k] P} {n j : ℕ} {t : Fin n → K} {hj : j ≤ n} {κ : QuotientKind}
  (Y : DescentLevel p η t j hj κ) (G : Desingularization.NonarchimedeanAnalysis.Polydisc.GaussField p j P)

noncomputable def flagMatrixImage (F : OrthonormalFlagFrame Y.T.toUltrametricSetting) : Matrix (Fin F.M) (Fin F.M) G.E :=
  Matrix.of fun a l => compTaylorHom Y G ⟨F.A a l, F.A_mem a l⟩

noncomputable def imageAppend {r₁ r₂ : ℕ} (b₁ : Fin r₁ → Y.T.K') (b₂ : Fin r₂ → Y.T.K') : Fin (r₁ + r₂) → G.E :=
  Fin.append (fun s => compTaylorHom Y G (b₁ s)) (fun s => compTaylorHom Y G (b₂ s))

theorem isSeparableTriangularFrame_flagMatrixImage (h4 : ∀ x : Y.T.K', (x : P) ∈ Y.T.P₀ → Y.tay' x = MvPowerSeries.C (x : P))
    (h6 : ∀ m (x : Y.T.K'), (x : P) = η (t (Fin.castLE hj m)) → Y.tay' x = Y.β' m)
    (β : Fin j → G.O) (hβ : ∀ m, (β m : Desingularization.NonarchimedeanAnalysis.Polydisc.PolydiscSeries j P) = Y.β' m) (F : OrthonormalFlagFrame Y.T.toUltrametricSetting)
    {r₁ r₂ : ℕ} (b₁ : Fin r₁ → Y.T.K') (b₂ : Fin r₂ → Y.T.K')
    (hs₁ : ∀ s, ∃ f : Polynomial K, f.Monic ∧ (∀ i, f.coeff i ∈ Y.T.B₀) ∧ f.Separable ∧
      f.eval₂ (η : K →+* P) (b₁ s) = 0)
    (hs₂ : ∀ s, ∃ f : Polynomial K, f.Monic ∧ (∀ i, f.coeff i ∈ Y.T.B₀) ∧ f.Separable ∧
      f.eval₂ (η : K →+* P) (b₂ s) = 0) :
    Desingularization.NonarchimedeanAnalysis.Polydisc.IsSeparableTriangularFrame G β k (flagMatrixImage Y G F) (imageAppend Y G b₁ b₂) := by
  refine ⟨fun a l hal => ?_, fun a => ?_, fun s => ?_⟩
  · simp only [flagMatrixImage, Matrix.of_apply]
    have e : (⟨F.A a l, F.A_mem a l⟩ : Y.T.K') = 0 := Subtype.ext (F.tri a l hal)
    rw [e, map_zero]
  · refine ⟨F.A a a, (F.diag a).2, ?_⟩
    simp only [flagMatrixImage, Matrix.of_apply]
    exact compTaylorHom_of_mem_perfectSubfield Y G h4 _ (F.diag a).1
  · refine Fin.addCases (fun s => ?_) (fun s => ?_) s
    · simp only [imageAppend, Fin.append_left]
      exact exists_monic_separable_eval_compTaylorHom_eq_zero Y G h4 h6 β hβ _ (hs₁ s)
    · simp only [imageAppend, Fin.append_right]
      exact exists_monic_separable_eval_compTaylorHom_eq_zero Y G h4 h6 β hβ _ (hs₂ s)

end
end Desingularization.LogResolution.DeckTransformations.BinomialShiftMatrix
