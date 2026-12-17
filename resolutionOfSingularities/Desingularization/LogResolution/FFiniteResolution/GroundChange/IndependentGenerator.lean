import Desingularization.LogResolution.FFiniteResolution.GroundChange.EnlargedMatrix
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [Field κ] [CompleteSpace Pf]

lemma isPIndependentOverClosure_enlarge {F : FrobeniusFiniteFrame p E κ} {m' M1' : ℕ} {M' : Matrix (Fin m') (Fin m') E} {a' : Matrix (Fin M1') (Fin m') E}
    {e : Fin F.m ↪ Fin m'} {e1 : Fin F.M1 ↪ Fin M1'} {hm' : 0 < m'}
    {diag : ∀ i, M' i i ∈ F.P ∧ M' i i ≠ 0} {tri : ∀ i l, i < l → M' i l = 0}
    {M00 : M' ⟨0, hm'⟩ ⟨0, hm'⟩ = 1}
    {t_row : ∀ i (l : Fin m'), (l : ℕ) ≠ 0 → a' (e1 (F.tIdx i)) l = 0}
    {s0_t : ∀ i, ∃ i', F.al (F.s0 i) = a' (e1 (F.tIdx i')) ⟨0, hm'⟩}
    {hh : ∀ i, frameLinearForms M' a' (Sum.map e e1 i) = rename (e.sumMap e1) (frameLinearForms F.M F.a i)}
    {gnew : MvPolynomial (Fin m' ⊕ Fin M1') κ}
    {hpb : ∀ P : MvPolynomial (Fin m' ⊕ Fin M1') κ, ∃ Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ,
      P - MvPolynomial.rename (Sum.map e e1) Q ∈ Ideal.span (Set.range (enlargedRelations F e e1 gnew))}
    {ι : E →+* Pf} {x : Fin F.m → Pf}
    {x' : Fin (enlarge F M' a' e e1 hm' diag tri M00 t_row s0_t hh gnew hpb).m → Pf}
    {ψ : Fin m' ⊕ Fin M1' → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ}
    (h : FrameEnlargement F ι x (enlarge F M' a' e e1 hm' diag tri M00 t_row s0_t hh gnew hpb) x' e e1 ψ)
    (hι : ∀ y, ‖ι y‖ ≤ ‖y‖) (hx : ∀ l, ‖x l‖ ≤ 1) (hind : IsPIndependentOverClosure p F ι x) :
    IsPIndependentOverClosure p (enlarge F M' a' e e1 hm' diag tri M00 t_row s0_t hh gnew hpb) ι x' := by
  intro c hc hsum I J
  have hxi : ∀ b, evalFrame ι x (restrictYZero (F.extraPBasisSeries b)) =
      evalFrame ι x' (restrictYZero ((enlarge F M' a' e e1 hm' diag tri M00 t_row s0_t hh gnew hpb).extraPBasisSeries b)) := by
    intro b
    have h1 := (isRestricted_and_evalFrame_restrictYZero_eq (enlarge F M' a' e e1 hm' diag tri M00 t_row s0_t hh gnew hpb) ι x' hι h.fv.2.1
      (MvPolynomial.rename (Sum.map e e1) (F.Tpol b))).2
    have h2 := (isRestricted_and_evalFrame_restrictYZero_eq F ι x hι hx (F.Tpol b)).2
    have h4 := evalPolynomialAtGenerators_eq_aeval_of_frameEnlargement h hι hx (MvPolynomial.rename (Sum.map e e1) (F.Tpol b))
    have h5 := aeval_rename_of_frameEnlargement h (F.Tpol b)
    exact h2.trans (h1.trans (h4.trans (congrArg (evalPolynomialAtGenerators F ι x) h5))).symm
  refine hind c (fun I J => h.aacl (hc I J)) ?_ I J
  rw [← hsum]
  exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by simp only [hxi]; rfl

lemma map_mem_closedSubring {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (z : E) : ι z ∈ closedSubring ι x := by
  rw [mem_closedSubring_iff]; exact subset_closure (Subring.subset_closure (Or.inl ⟨z, rfl⟩))

lemma apply_mem_closedSubring {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (l : Fin m) : x l ∈ closedSubring ι x := by
  rw [mem_closedSubring_iff]; exact subset_closure (Subring.subset_closure (Or.inr ⟨l, rfl⟩))

lemma sum_map_mul_mem_closedSubring {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (β : Fin m → E) : ∑ l, ι (β l) * x l ∈ closedSubring ι x :=
  Subring.sum_mem _ fun l _ => Subring.mul_mem _ (map_mem_closedSubring ι x _) (apply_mem_closedSubring ι x l)

end

section
variable {p : ℕ} {E κ : Type u} [NormedField E] [IsUltrametricDist E] [Field κ]

lemma enlargedMatrix_inv (F : FrobeniusFiniteFrame p E κ) (β : Fin F.m → E) {c : E} (hc0 : c ≠ 0) : (enlargedMatrix F.M β c)⁻¹ = enlargedMatrixInv F.M⁻¹ β c :=
  Matrix.inv_eq_right_inv (enlargedMatrix_mul_enlargedMatrixInv (WeightedRelationIdeal.matrix_mul_inv (F := F)) β hc0)

lemma enlargedMatrix_diag_mem_perfectSubfield_and_ne_zero (F : FrobeniusFiniteFrame p E κ) (β : Fin F.m → E) {c : E} (hc0 : c ≠ 0) (hcP : c ∈ F.P) :
    ∀ i, enlargedMatrix F.M β c i i ∈ F.P ∧ enlargedMatrix F.M β c i i ≠ 0 := by
  intro i
  refine Fin.lastCases ?_ (fun i0 => ?_) i
  · rw [enlargedMatrix_last_last]; exact ⟨F.P.inv_mem hcP, inv_ne_zero hc0⟩
  · rw [enlargedMatrix_castSucc_castSucc]; exact F.diag i0

lemma enlargedMatrix_eq_zero_of_lt (F : FrobeniusFiniteFrame p E κ) (β : Fin F.m → E) (c : E) : ∀ i l, i < l → enlargedMatrix F.M β c i l = 0 := by
  intro i l
  refine Fin.lastCases ?_ (fun i0 => ?_) i <;> refine Fin.lastCases ?_ (fun l0 => ?_) l
  · intro h; exact absurd h (lt_irrefl _)
  · intro h; exact absurd h (not_lt.2 (Fin.castSucc_lt_last l0).le)
  · intro _; rw [enlargedMatrix_castSucc_last]
  · intro h; rw [enlargedMatrix_castSucc_castSucc]; exact F.tri i0 l0 (Fin.castSucc_lt_castSucc_iff.1 h)

lemma mk_zero_eq_castSucc_mk_zero (F : FrobeniusFiniteFrame p E κ) : (⟨0, Nat.succ_pos F.m⟩ : Fin (F.m + 1)) = Fin.castSucc ⟨0, F.m_pos⟩ := Fin.ext rfl

lemma enlargedMatrix_zero_zero (F : FrobeniusFiniteFrame p E κ) (β : Fin F.m → E) (c : E) :
    enlargedMatrix F.M β c ⟨0, Nat.succ_pos _⟩ ⟨0, Nat.succ_pos _⟩ = 1 := by
  rw [mk_zero_eq_castSucc_mk_zero, enlargedMatrix_castSucc_castSucc]; exact F.M00

lemma relCoeffAddZeroColumn_constRowIndex_eq_zero (F : FrobeniusFiniteFrame p E κ) : ∀ i (l : Fin (F.m + 1)), (l : ℕ) ≠ 0 →
    relCoeffAddZeroColumn F.a ((Function.Embedding.refl (Fin F.M1)) (F.tIdx i)) l = 0 := by
  intro i l
  refine Fin.lastCases ?_ (fun l0 => ?_) l
  · intro _; rw [relCoeffAddZeroColumn_last]
  · intro h; rw [relCoeffAddZeroColumn_castSucc]; exact F.t_row i l0 (by simpa using h)

lemma exists_approxHom_constPBasis_eq_relCoeffAddZeroColumn (F : FrobeniusFiniteFrame p E κ) : ∀ i, ∃ i', F.al (F.s0 i) =
    relCoeffAddZeroColumn F.a ((Function.Embedding.refl (Fin F.M1)) (F.tIdx i')) ⟨0, Nat.succ_pos _⟩ := by
  intro i
  obtain ⟨i', hi'⟩ := F.s0_t i
  exact ⟨i', by rw [mk_zero_eq_castSucc_mk_zero, relCoeffAddZeroColumn_castSucc]; exact hi'⟩

noncomputable def independentRelation (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    MvPolynomial (Fin (F.m + 1) ⊕ Fin F.M1) κ :=
  MvPolynomial.X (Sum.inl (Fin.last F.m)) -
    MvPolynomial.rename (Sum.map (Fin.castSuccEmb : Fin F.m ↪ Fin (F.m + 1)) (Function.Embedding.refl (Fin F.M1))) g

noncomputable def independentSubst (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    Fin (F.m + 1) ⊕ Fin F.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ :=
  Sum.elim (Fin.lastCases g (fun l => MvPolynomial.X (Sum.inl l))) (fun r => MvPolynomial.X (Sum.inr r))

lemma independentSubst_inl_last (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) : independentSubst F g (Sum.inl (Fin.last F.m)) = g := by
  simp [independentSubst]

lemma independentSubst_inl_castSucc (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) (l0 : Fin F.m) :
    independentSubst F g (Sum.inl (Fin.castSucc l0)) = MvPolynomial.X (Sum.inl l0) := by simp [independentSubst]

lemma independentSubst_inr (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) (r : Fin F.M1) :
    independentSubst F g (Sum.inr r) = MvPolynomial.X (Sum.inr r) := by simp [independentSubst]

lemma independentSubst_sumMap (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) (i : Fin F.m ⊕ Fin F.M1) :
    independentSubst F g (Sum.map (Fin.castSuccEmb : Fin F.m ↪ Fin (F.m + 1)) (Function.Embedding.refl (Fin F.M1)) i) =
      MvPolynomial.X i := by
  rcases i with l | r
  · exact independentSubst_inl_castSucc F g l
  · exact independentSubst_inr F g r

lemma X_sub_rename_independentSubst_mem_span (F : FrobeniusFiniteFrame p E κ) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) (i : Fin (F.m + 1) ⊕ Fin F.M1) :
    MvPolynomial.X i - MvPolynomial.rename (Sum.map (Fin.castSuccEmb : Fin F.m ↪ Fin (F.m + 1))
      (Function.Embedding.refl (Fin F.M1))) (independentSubst F g i) ∈
      Ideal.span (Set.range (enlargedRelations F Fin.castSuccEmb (Function.Embedding.refl (Fin F.M1)) (independentRelation F g))) := by
  rcases i with j | r
  · refine Fin.lastCases ?_ (fun l0 => ?_) j
    · rw [independentSubst_inl_last]
      exact Ideal.subset_span ⟨Fin.last _, enlargedRelations_last F _ _ _⟩
    · rw [independentSubst_inl_castSucc, MvPolynomial.rename_X]
      convert Ideal.zero_mem _ using 1; exact sub_eq_zero.2 rfl
  · rw [independentSubst_inr, MvPolynomial.rename_X]
    convert Ideal.zero_mem _ using 1; exact sub_eq_zero.2 rfl

noncomputable def addIndependentGenerator (F : FrobeniusFiniteFrame p E κ) (β : Fin F.m → E) (c : E) (hc0 : c ≠ 0) (hcP : c ∈ F.P)
    (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) : FrobeniusFiniteFrame p E κ :=
  enlarge F (enlargedMatrix F.M β c) (relCoeffAddZeroColumn F.a) Fin.castSuccEmb (Function.Embedding.refl _) (Nat.succ_pos _) (enlargedMatrix_diag_mem_perfectSubfield_and_ne_zero F β hc0 hcP)
    (enlargedMatrix_eq_zero_of_lt F β c) (enlargedMatrix_zero_zero F β c) (relCoeffAddZeroColumn_constRowIndex_eq_zero F) (exists_approxHom_constPBasis_eq_relCoeffAddZeroColumn F) (frameLinearForms_enlargedMatrix_sumMap F.M F.a β c (enlargedMatrix_inv F β hc0)) (independentRelation F g)
    (fun P => ⟨MvPolynomial.aeval (independentSubst F g) P, sub_rename_aeval_mem _ _ _ (X_sub_rename_independentSubst_mem_span F g) P⟩)

end

section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [Field κ] [CompleteSpace Pf]

theorem exists_frameEnlargement_isPIndependentOverClosure (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) (x : Fin F.m → Pf)
    (hfv : IsFrameValues p F ι x) (hind : IsPIndependentOverClosure p F ι x) (g : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ)
    (β : Fin F.m → E)
    (hβ : ∀ γ : Fin F.m → E, ‖evalPolynomialAtGenerators F ι x g - ∑ l, ι (β l) * x l‖ ≤ ‖evalPolynomialAtGenerators F ι x g - ∑ l, ι (γ l) * x l‖)
    (hd : evalPolynomialAtGenerators F ι x g - ∑ l, ι (β l) * x l ≠ 0) :
    ∃ (F' : FrobeniusFiniteFrame p E κ) (x' : Fin F'.m → Pf) (e : Fin F.m ↪ Fin F'.m) (e1 : Fin F.M1 ↪ Fin F'.M1)
      (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.m ⊕ Fin F.M1) κ),
      FrameEnlargement F ι x F' x' e e1 ψ ∧ IsPIndependentOverClosure p F' ι x' ∧ ∃ i, ψ i = g := by
  classical
  have hι' : ∀ y, ‖ι y‖ ≤ ‖y‖ := fun y => (hι y).le
  obtain ⟨hx0, hx1, hon⟩ := hfv
  obtain ⟨c, hcP, hcn⟩ := F.onto ‖evalPolynomialAtGenerators F ι x g - ∑ l, ι (β l) * x l‖ (norm_nonneg _)
  have hc0 : c ≠ 0 := by rintro rfl; rw [norm_zero] at hcn; exact hd (norm_eq_zero.1 hcn.symm)
  have hinv := enlargedMatrix_inv F β hc0
  have hh := frameLinearForms_enlargedMatrix_sumMap F.M F.a β c hinv
  have hψ' : independentSubst F g ∘ Sum.map (Fin.castSuccEmb : Fin F.m ↪ Fin (F.m + 1)) (Function.Embedding.refl (Fin F.M1)) =
      MvPolynomial.X := funext (independentSubst_sumMap F g)
  let xn : Pf := (evalPolynomialAtGenerators F ι x g - ∑ l, ι (β l) * x l) * ι c⁻¹
  let x' : Fin (F.m + 1) → Pf := Fin.lastCases xn x
  have hxn : ‖xn‖ = 1 := by
    have hcpos : 0 < ‖c‖ := norm_pos_iff.2 hc0
    simp only [xn]
    rw [norm_mul, hι, norm_inv, ← hcn]; field_simp
  have hx'0 : x' ⟨0, Nat.succ_pos _⟩ = 1 := by simp only [x']; rw [mk_zero_eq_castSucc_mk_zero, Fin.lastCases_castSucc]; exact hx0
  have hx'1 : ∀ l, ‖x' l‖ ≤ 1 := by
    intro l
    refine Fin.lastCases ?_ (fun l0 => ?_) l
    · simp only [x', Fin.lastCases_last]; rw [hxn]
    · simp only [x', Fin.lastCases_castSucc]; exact hx1 l0
  have hxe : ∀ l, x' (Fin.castSuccEmb l) = x l := fun l => Fin.lastCases_castSucc (motive := fun _ => Pf) l
  have hfv' : IsFrameValues p (addIndependentGenerator F β c hc0 hcP g) ι x' :=
    ⟨hx'0, hx'1, fun b l => norm_le_norm_sum_lastCases ι hι x hon (evalPolynomialAtGenerators F ι x g) β hβ c hc0 hcn b l⟩
  have hval : ∀ i : Fin (F.m + 1) ⊕ Fin F.M1, generatorValue (addIndependentGenerator F β c hc0 hcP g) ι x' i = evalPolynomialAtGenerators F ι x (independentSubst F g i) := by
    intro i
    rcases i with j | r
    · induction j using Fin.lastCases with
      | last =>
        rw [independentSubst_inl_last]
        change evalFrame ι x' (restrictYZero (frameLinearForms (enlargedMatrix F.M β c) (relCoeffAddZeroColumn F.a) (Sum.inl (Fin.last F.m)))) = _
        rw [evalFrame_restrictYZero_frameLinearForms_inl (enlargedMatrix F.M β c) (relCoeffAddZeroColumn F.a) ι x' (Nat.succ_pos _) hι' hx'1 hx'0, hinv, Fin.sum_univ_castSucc]
        simp only [enlargedMatrixInv_last_castSucc, enlargedMatrixInv_last_last, x', Fin.lastCases_castSucc, Fin.lastCases_last, xn]
        have hu : ι c * ι c⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ hc0, map_one]
        linear_combination (evalPolynomialAtGenerators F ι x g - ∑ l, ι (β l) * x l) * hu
      | cast l0 =>
        rw [independentSubst_inl_castSucc, evalPolynomialAtGenerators_X]
        exact generatorValue_sumMap (F' := addIndependentGenerator F β c hc0 hcP g) hh hxe (Sum.inl l0)
    · rw [independentSubst_inr, evalPolynomialAtGenerators_X]
      exact generatorValue_sumMap (F' := addIndependentGenerator F β c hc0 hcP g) hh hxe (Sum.inr r)
  have hExt : FrameEnlargement F ι x (addIndependentGenerator F β c hc0 hcP g) x' Fin.castSuccEmb (Function.Embedding.refl _) (independentSubst F g) := {
    xe := hxe
    fv := hfv'
    aacl := closureAdjoinRange_subset_of_forall_mem ι x x' fun l => by
      refine Fin.lastCases ?_ (fun l0 => ?_) l
      · simp only [x', Fin.lastCases_last, xn]
        rw [← mem_closedSubring_iff]
        exact Subring.mul_mem _ (Subring.sub_mem _ ((mem_closedSubring_iff ι x _).2 (evalPolynomialAtGenerators_mem_closureAdjoinRange F ι x g)) (sum_map_mul_mem_closedSubring ι x β))
          (map_mem_closedSubring ι x _)
      · simp only [x', Fin.lastCases_castSucc]
        rw [← mem_closedSubring_iff]; exact apply_mem_closedSubring ι x l0
    eP := rfl
    eρ := rfl
    eal := rfl
    ej := ⟨rfl, fun _ => rfl⟩
    es0 := ⟨rfl, fun _ => rfl⟩
    ess := ⟨rfl, fun _ => rfl, fun _ => rfl⟩
    ent := ⟨rfl, fun _ => rfl⟩
    ezero := Fin.ext rfl
    eM := fun l l' => enlargedMatrix_castSucc_castSucc F.M β c l l'
    eM0 := fun l l'' hl => by
      change enlargedMatrix F.M β c (Fin.castSucc l) l'' = 0
      induction l'' using Fin.lastCases with
      | last => exact enlargedMatrix_castSucc_last F.M β c l
      | cast k => exact absurd ⟨k, rfl⟩ hl
    ea := fun r l => relCoeffAddZeroColumn_castSucc F.a r l
    ea0 := fun r l'' hl => by
      change relCoeffAddZeroColumn F.a r l'' = 0
      induction l'' using Fin.lastCases with
      | last => exact relCoeffAddZeroColumn_last F.a r
      | cast k => exact absurd ⟨k, rfl⟩ hl
    eτ := ⟨rfl, fun _ => rfl⟩
    ψX := independentSubst_sumMap F g
    ideal := aeval_mem_span_iff_mem_span _ (independentSubst F g) F.f (enlargedRelations F Fin.castSuccEmb (Function.Embedding.refl _) (independentRelation F g))
      (fun i => Ideal.subset_span ⟨Fin.castSucc i, enlargedRelations_castSucc F _ _ _ i⟩)
      (fun k => by
        induction k using Fin.lastCases with
        | last =>
          rw [enlargedRelations_last, independentRelation, map_sub, MvPolynomial.aeval_X, independentSubst_inl_last, MvPolynomial.aeval_rename, hψ',
            MvPolynomial.aeval_X_left_apply, sub_self]
          exact Ideal.zero_mem _
        | cast i =>
          rw [enlargedRelations_castSucc, MvPolynomial.aeval_rename, hψ', MvPolynomial.aeval_X_left_apply]
          exact Ideal.subset_span ⟨i, rfl⟩)
      (X_sub_rename_independentSubst_mem_span F g)
    ealT := fun _ => rfl
    ehXY := hh
    val := hval }
  exact ⟨addIndependentGenerator F β c hc0 hcP g, x', _, _, _, hExt, isPIndependentOverClosure_enlarge hExt hι' hx1 hind, ⟨Sum.inl (Fin.last _), independentSubst_inl_last F g⟩⟩

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
