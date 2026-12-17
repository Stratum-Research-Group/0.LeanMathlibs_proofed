import Desingularization.MathlibCompat.PolynomialCoefficients
import Desingularization.LogResolution.OrthonormalFrames.GroundFrameFlagMatrix
import Desingularization.LogResolution.OrthonormalFrames.OrthonormalFrame
import Desingularization.LogResolution.OrthonormalFrames.UnitBallPBasis
open scoped NNReal
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.DeckTransformations.EnlargedFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames

section
variable {E : Type u} [NormedField E] {m M1 : ℕ}

lemma coeff_setYZero (f : MvPowerSeries (Fin m ⊕ Fin M1) E) (I : Fin m →₀ ℕ) :
    coeff I (setYZero f) = coeff (Finsupp.mapDomain Sum.inl I) f := rfl

lemma setYZero_add (f g : MvPowerSeries (Fin m ⊕ Fin M1) E) : setYZero (f + g) = setYZero f + setYZero g := by
  ext I; simp only [coeff_setYZero, map_add]

lemma setYZero_zero : setYZero (0 : MvPowerSeries (Fin m ⊕ Fin M1) E) = 0 := by
  ext I; simp only [coeff_setYZero, map_zero]

lemma setYZero_sum {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries (Fin m ⊕ Fin M1) E) :
    setYZero (∑ i ∈ s, f i) = ∑ i ∈ s, setYZero (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, setYZero_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, setYZero_add, ih]

lemma setYZero_C_mul (c : E) (f : MvPowerSeries (Fin m ⊕ Fin M1) E) : setYZero (C c * f) = C c * setYZero f := by
  ext I
  rw [coeff_setYZero, coeff_C_mul, coeff_C_mul, coeff_setYZero]

omit [NormedField E] in
lemma mapDomain_inl_injective :
    Function.Injective (fun I : Fin m →₀ ℕ => (Finsupp.mapDomain Sum.inl I : Fin m ⊕ Fin M1 →₀ ℕ)) :=
  Finsupp.mapDomain_injective Sum.inl_injective

lemma setYZero_X_inl (l : Fin m) : setYZero (X (Sum.inl l) : MvPowerSeries (Fin m ⊕ Fin M1) E) = X l := by
  ext I
  rw [coeff_setYZero, coeff_X, coeff_X]
  congr 1
  apply propext
  constructor
  · intro h
    apply mapDomain_inl_injective (M1 := M1)
    show Finsupp.mapDomain Sum.inl I = Finsupp.mapDomain Sum.inl (Finsupp.single l 1)
    rw [h, Finsupp.mapDomain_single]
  · intro h; rw [h, Finsupp.mapDomain_single]

lemma setYZero_X_inr (r : Fin M1) : setYZero (X (Sum.inr r) : MvPowerSeries (Fin m ⊕ Fin M1) E) = 0 := by
  ext I
  rw [coeff_setYZero, coeff_X, map_zero, if_neg]
  intro h
  have : (Finsupp.mapDomain Sum.inl I : Fin m ⊕ Fin M1 →₀ ℕ) (Sum.inr r) = 1 := by rw [h]; simp
  rw [Finsupp.mapDomain_notin_range] at this
  · exact zero_ne_one this
  · rintro ⟨a, ha⟩; exact Sum.inl_ne_inr ha

lemma setYZero_one : setYZero (1 : MvPowerSeries (Fin m ⊕ Fin M1) E) = 1 := by
  ext I
  rw [coeff_setYZero, coeff_one, coeff_one]
  congr 1
  apply propext
  constructor
  · intro h
    exact mapDomain_inl_injective (M1 := M1)
      (show Finsupp.mapDomain Sum.inl I = Finsupp.mapDomain Sum.inl 0 by rw [h, Finsupp.mapDomain_zero])
  · intro h; rw [h, Finsupp.mapDomain_zero]

lemma setYZero_frameCoordXY (l : Fin m) : setYZero (frameCoordXY l : MvPowerSeries (Fin m ⊕ Fin M1) E) = frameCoord l := by
  unfold frameCoordXY frameCoord
  split_ifs
  · exact setYZero_one
  · exact setYZero_X_inl l

end

section
variable {E Pf : Type u} [NormedField E] [NormedField Pf] {m M1 : ℕ}

lemma evalTsum_map_coe (ι : E →+* Pf) (a : Fin m → Pf) (q : MvPolynomial (Fin m) E) :
    Desingularization.NonarchimedeanAnalysis.evalTsum a (MvPowerSeries.map ι (q : MvPowerSeries (Fin m) E)) = MvPolynomial.eval₂ ι a q := by
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  rw [tsum_eq_sum (s := q.support) (fun I hI => by
    rw [coeff_map, MvPolynomial.coeff_coe, MvPolynomial.notMem_support_iff.1 hI, map_zero, zero_mul])]
  rw [MvPolynomial.eval₂_eq]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [coeff_map, MvPolynomial.coeff_coe]; rfl

lemma sum_C_mul_frameCoord_eq_coe (c : Fin m → E) :
    (∑ l', C (c l') * (frameCoord l' : MvPowerSeries (Fin m) E)) =
      MvPolynomial.coeToMvPowerSeries.ringHom
        (∑ l', MvPolynomial.C (c l') * (if (l' : ℕ) = 0 then 1 else MvPolynomial.X l') : MvPolynomial (Fin m) E) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [map_mul]
  unfold frameCoord
  split_ifs <;> simp [MvPolynomial.coeToMvPowerSeries.ringHom_apply]

lemma evalTsum_map_sum_C_mul_frameCoord (ι : E →+* Pf) (x : Fin m → Pf) (hm : 0 < m) (hx0 : x ⟨0, hm⟩ = 1) (c : Fin m → E) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι (∑ l', C (c l') * (frameCoord l' : MvPowerSeries (Fin m) E))) = ∑ l', ι (c l') * x l' := by
  rw [sum_C_mul_frameCoord_eq_coe, MvPolynomial.coeToMvPowerSeries.ringHom_apply, evalTsum_map_coe, MvPolynomial.eval₂_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C]
  congr 1
  split_ifs with h
  · have : l' = ⟨0, hm⟩ := Fin.ext h
    rw [this, hx0, MvPolynomial.eval₂_one]
  · rw [MvPolynomial.eval₂_X]

lemma evalTsum_setYZero_generatorSeries_inl (ι : E →+* Pf) (x : Fin m → Pf) (hm : 0 < m) (hx0 : x ⟨0, hm⟩ = 1)
    (M : Matrix (Fin m) (Fin m) E) (a : Matrix (Fin M1) (Fin m) E) (l : Fin m) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι (setYZero (generatorSeries M a (Sum.inl l)))) = ∑ l', ι (M⁻¹ l l') * x l' := by
  have : setYZero (generatorSeries M a (Sum.inl l)) = ∑ l', C (M⁻¹ l l') * (frameCoord l' : MvPowerSeries (Fin m) E) := by
    simp only [generatorSeries, Sum.elim_inl, setYZero_sum, setYZero_C_mul, setYZero_frameCoordXY]
  rw [this, evalTsum_map_sum_C_mul_frameCoord ι x hm hx0]

lemma evalTsum_setYZero_generatorSeries_inr (ι : E →+* Pf) (x : Fin m → Pf) (hm : 0 < m) (hx0 : x ⟨0, hm⟩ = 1)
    (M : Matrix (Fin m) (Fin m) E) (a : Matrix (Fin M1) (Fin m) E) (r : Fin M1) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x (MvPowerSeries.map ι (setYZero (generatorSeries M a (Sum.inr r)))) =
      ∑ l, ι (a r l) * ∑ l', ι (M⁻¹ l l') * x l' := by
  have : setYZero (generatorSeries M a (Sum.inr r)) =
      ∑ l', C ((Matrix.vecMul (a r) M⁻¹) l') * (frameCoord l' : MvPowerSeries (Fin m) E) := by
    simp only [generatorSeries, Sum.elim_inr, setYZero_add, setYZero_X_inr, zero_add, setYZero_sum, setYZero_C_mul, setYZero_frameCoordXY,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l' _ => ?_
    simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.sum_mul, mul_assoc]
  rw [this, evalTsum_map_sum_C_mul_frameCoord ι x hm hx0]
  simp only [Matrix.vecMul, dotProduct, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

end
end Desingularization.LogResolution.DeckTransformations.EnlargedFrame

namespace Desingularization.LogResolution.DeckTransformations.EnlargedFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.DeckTransformations.FlagMatrix Desingularization.LogResolution.DeckTransformations.OrthonormalFrames

section
variable {P : Type u} [NormedField P] {a b : ℕ}

noncomputable def reindexSeries (e : Fin a ↪ Fin b) (c : MvPowerSeries (Fin a) P) : MvPowerSeries (Fin b) P := by
  classical
  exact fun J => if h : ∃ I : Fin a →₀ ℕ, Finsupp.mapDomain e I = J then c h.choose else 0

omit [NormedField P] in
lemma mapDomain_embedding_injective (e : Fin a ↪ Fin b) :
    Function.Injective (fun I : Fin a →₀ ℕ => (Finsupp.mapDomain e I : Fin b →₀ ℕ)) :=
  Finsupp.mapDomain_injective e.injective

lemma coeff_reindexSeries_mapDomain (e : Fin a ↪ Fin b) (c : MvPowerSeries (Fin a) P) (I : Fin a →₀ ℕ) :
    coeff (Finsupp.mapDomain e I) (reindexSeries e c) = coeff I c := by
  classical
  have hex : ∃ I' : Fin a →₀ ℕ, Finsupp.mapDomain e I' = Finsupp.mapDomain e I := ⟨I, rfl⟩
  show (if h : ∃ I' : Fin a →₀ ℕ, Finsupp.mapDomain e I' = Finsupp.mapDomain e I then c h.choose else 0) = c I
  rw [dif_pos hex]
  exact congrArg c (mapDomain_embedding_injective e hex.choose_spec)

lemma coeff_reindexSeries_of_not_mem_range (e : Fin a ↪ Fin b) (c : MvPowerSeries (Fin a) P) (J : Fin b →₀ ℕ)
    (hJ : J ∉ Set.range (fun I : Fin a →₀ ℕ => (Finsupp.mapDomain e I : Fin b →₀ ℕ))) :
    coeff J (reindexSeries e c) = 0 := by
  classical
  show (if h : ∃ I : Fin a →₀ ℕ, Finsupp.mapDomain e I = J then c h.choose else 0) = 0
  rw [dif_neg]
  rintro ⟨I, hI⟩; exact hJ ⟨I, hI⟩

lemma evalTsum_reindexSeries (e : Fin a ↪ Fin b) (x' : Fin b → P) (c : MvPowerSeries (Fin a) P) :
    Desingularization.NonarchimedeanAnalysis.evalTsum x' (reindexSeries e c) = Desingularization.NonarchimedeanAnalysis.evalTsum (fun l => x' (e l)) c := by
  unfold Desingularization.NonarchimedeanAnalysis.evalTsum
  set g : (Fin b →₀ ℕ) → P := fun J => coeff J (reindexSeries e c) * J.prod fun m k => x' m ^ k with hg
  have hsupp : Function.support g ⊆ Set.range (fun I : Fin a →₀ ℕ => (Finsupp.mapDomain e I : Fin b →₀ ℕ)) := by
    intro J hJ
    by_contra hn
    apply hJ
    simp only [hg, coeff_reindexSeries_of_not_mem_range e c J hn, zero_mul]
  rw [← (mapDomain_embedding_injective e).tsum_eq hsupp]
  refine tsum_congr fun I => ?_
  simp only [hg, coeff_reindexSeries_mapDomain]
  congr 1
  rw [Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]

lemma isRestricted_reindexSeries (e : Fin a ↪ Fin b) {c : MvPowerSeries (Fin a) P} (hc : Desingularization.NonarchimedeanAnalysis.IsRestricted c) :
    Desingularization.NonarchimedeanAnalysis.IsRestricted (reindexSeries e c) := by
  intro ε hε
  refine ((hc ε hε).image (fun I : Fin a →₀ ℕ => (Finsupp.mapDomain e I : Fin b →₀ ℕ))).subset ?_
  intro J hJ
  by_cases hr : J ∈ Set.range (fun I : Fin a →₀ ℕ => (Finsupp.mapDomain e I : Fin b →₀ ℕ))
  · obtain ⟨I, rfl⟩ := hr
    refine ⟨I, ?_, rfl⟩
    simp only [Set.mem_setOf_eq] at hJ ⊢
    rwa [coeff_reindexSeries_mapDomain] at hJ
  · simp only [Set.mem_setOf_eq, coeff_reindexSeries_of_not_mem_range e c J hr, norm_zero] at hJ
    exact absurd hJ (not_le.mpr hε)

lemma coeff_reindexSeries_mem_and_norm_le (e : Fin a ↪ Fin b) {c : MvPowerSeries (Fin a) P} (S : Subfield P) (r : ℝ) (hr : 0 ≤ r)
    (hc : ∀ I, coeff I c ∈ S ∧ ‖coeff I c‖ ≤ r) (J : Fin b →₀ ℕ) :
    coeff J (reindexSeries e c) ∈ S ∧ ‖coeff J (reindexSeries e c)‖ ≤ r := by
  by_cases hJ : J ∈ Set.range (fun I : Fin a →₀ ℕ => (Finsupp.mapDomain e I : Fin b →₀ ℕ))
  · obtain ⟨I, rfl⟩ := hJ; rw [coeff_reindexSeries_mapDomain]; exact hc I
  · rw [coeff_reindexSeries_of_not_mem_range e c J hJ, norm_zero]; exact ⟨S.zero_mem, hr⟩

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} {T : UltrametricSetting p η n n' j} (F : OrthonormalFlagFrame T)
  {F' : WoundFrames.FFiniteGroundFrame p T.K' T.an.kst} (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.M ⊕ Fin F.M1) T.an.kst)

noncomputable def enlargedGenerators (i : Fin F'.m ⊕ Fin F'.M1) : K := evalGenerators F (ψ i)

lemma enlargedGenerators_sumMap {e : Fin F.M ↪ Fin F'.m} {e1 : Fin F.M1 ↪ Fin F'.M1}
    (hψ : ∀ i, ψ (Sum.map e e1 i) = MvPolynomial.X i) (i : Fin F.M ⊕ Fin F.M1) :
    enlargedGenerators F ψ (Sum.map e e1 i) = Sum.elim F.h F.h1 i := by
  rw [enlargedGenerators, hψ]; rcases i with l | r <;> simp [evalGenerators]

lemma det_frameMatrix_ne_zero (G : WoundFrames.FFiniteGroundFrame p T.K' T.an.kst) : G.M.det ≠ 0 := by
  rw [Matrix.det_of_lowerTriangular G.M (fun i l h => G.tri i l h)]
  exact Finset.prod_ne_zero_iff.mpr fun a _ => (G.diag a).2

lemma frameMatrix_mul_inv_apply (G : WoundFrames.FFiniteGroundFrame p T.K' T.an.kst) (a l' : Fin G.m) :
    ∑ l, (G.M a l : P) * ((G.M⁻¹ l l' : T.K') : P) = if a = l' then 1 else 0 := by
  have h := congrArg (fun z : T.K' => (z : P))
    (congrFun (congrFun (Matrix.mul_nonsing_inv G.M (isUnit_iff_ne_zero.mpr (det_frameMatrix_ne_zero G))) a) l')
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  have h2 : ((∑ l, G.M a l * G.M⁻¹ l l' : T.K') : P) = ∑ l, (G.M a l : P) * ((G.M⁻¹ l l' : T.K') : P) := by
    rw [← T.K'.subtype_apply, map_sum]; simp
  rw [← h2, h]
  split_ifs <;> simp

lemma eq_sum_frameMatrix_mul_enlargedGenerators (x' : Fin F'.m → P) (hx0 : x' ⟨0, F'.m_pos⟩ = 1)
    (hval : ∀ i, evalMap T.K'.subtype x' (setYZero (generatorSeries F'.M F'.a i)) = η (enlargedGenerators F ψ i)) (a : Fin F'.m) :
    x' a = ∑ l, (F'.M a l : P) * η (enlargedGenerators F ψ (Sum.inl l)) := by
  have hv : ∀ l, η (enlargedGenerators F ψ (Sum.inl l)) = ∑ l', ((F'.M⁻¹ l l' : T.K') : P) * x' l' := fun l => by
    rw [← hval (Sum.inl l), evalMap, evalTsum_setYZero_generatorSeries_inl _ x' F'.m_pos hx0]; rfl
  simp only [hv, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, frameMatrix_mul_inv_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]

lemma enlargedGenerators_inr_eq_sum_dependentCoeff (x' : Fin F'.m → P) (hx0 : x' ⟨0, F'.m_pos⟩ = 1)
    (hval : ∀ i, evalMap T.K'.subtype x' (setYZero (generatorSeries F'.M F'.a i)) = η (enlargedGenerators F ψ i)) (r : Fin F'.M1) :
    η (enlargedGenerators F ψ (Sum.inr r)) = ∑ l, (F'.a r l : P) * η (enlargedGenerators F ψ (Sum.inl l)) := by
  have hv : ∀ l, η (enlargedGenerators F ψ (Sum.inl l)) = ∑ l', ((F'.M⁻¹ l l' : T.K') : P) * x' l' := fun l => by
    rw [← hval (Sum.inl l), evalMap, evalTsum_setYZero_generatorSeries_inl _ x' F'.m_pos hx0]; rfl
  rw [← hval (Sum.inr r), evalMap, evalTsum_setYZero_generatorSeries_inr _ x' F'.m_pos hx0]
  simp only [hv]; rfl

lemma closure_enlargedGenerators_eq_generatedRing {e : Fin F.M ↪ Fin F'.m} {e1 : Fin F.M1 ↪ Fin F'.M1}
    (hψ : ∀ i, ψ (Sum.map e e1 i) = MvPolynomial.X i) :
    Subring.closure ((T.an.kst : Set K) ∪ Set.range (fun l => enlargedGenerators F ψ (Sum.inl l)) ∪
      Set.range (fun r => enlargedGenerators F ψ (Sum.inr r))) = F.Aring := by
  apply le_antisymm
  · rw [Subring.closure_le]
    rintro g ((hg | ⟨l, rfl⟩) | ⟨r, rfl⟩)
    · rw [F.Aring_eq]; exact Subring.subset_closure (Or.inl (Or.inl hg))
    · exact evalGenerators_mem_generatedRing F _
    · exact evalGenerators_mem_generatedRing F _
  · rw [F.Aring_eq, Subring.closure_le]
    rintro g ((hg | ⟨l, rfl⟩) | ⟨r, rfl⟩)
    · exact Subring.subset_closure (Or.inl (Or.inl hg))
    · have := enlargedGenerators_sumMap F ψ hψ (Sum.inl l)
      simp only [Sum.map_inl, Sum.elim_inl] at this
      rw [← this]
      exact Subring.subset_closure (Or.inl (Or.inr ⟨e l, rfl⟩))
    · have := enlargedGenerators_sumMap F ψ hψ (Sum.inr r)
      simp only [Sum.map_inr, Sum.elim_inr] at this
      rw [← this]
      exact Subring.subset_closure (Or.inr ⟨e1 r, rfl⟩)

lemma eval₂_enlargedGenerators_eq_evalGenerators_aeval (Q : MvPolynomial (Fin F'.m ⊕ Fin F'.M1) T.an.kst) :
    MvPolynomial.eval₂ T.an.kst.subtype (Sum.elim (fun l => enlargedGenerators F ψ (Sum.inl l)) (fun r => enlargedGenerators F ψ (Sum.inr r))) Q =
      evalGenerators F (MvPolynomial.aeval ψ Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [evalGenerators]
  | add f g hf hg => rw [MvPolynomial.eval₂_add, hf, hg, map_add, map_add]
  | mul_X f i hf =>
    rw [MvPolynomial.eval₂_mul, hf, MvPolynomial.eval₂_X, map_mul, map_mul, MvPolynomial.aeval_X]
    rcases i with l | r <;> rfl

end
end Desingularization.LogResolution.DeckTransformations.EnlargedFrame

namespace Desingularization.LogResolution.DeckTransformations.EnlargedFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.DeckTransformations.FlagMatrix Desingularization.LogResolution.DeckTransformations.OrthonormalFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ} {T : UltrametricSetting p η n n' j} (F : OrthonormalFlagFrame T)

lemma evalMap_setYZero_generatorSeries_fFiniteGroundFrame (i : Fin F.M ⊕ Fin F.M1) :
    evalMap T.K'.subtype F.x (setYZero (generatorSeries (fFiniteGroundFrame F).M (fFiniteGroundFrame F).a i)) = η (Sum.elim F.h F.h1 i) := by
  have hl : ∀ l, ∑ l', ((((flagMatrixCoeffField F)⁻¹ l l' : T.K')) : P) * F.x l' = η (F.h l) := fun l => by
    have := congrFun (map_generators_eq_invFlagMatrix_mulVec F) l
    rw [this]; rfl
  rcases i with l | r
  · show Desingularization.NonarchimedeanAnalysis.evalTsum F.x (MvPowerSeries.map T.K'.subtype (setYZero (generatorSeries (flagMatrixCoeffField F) (coeffFieldRelationCoeff F) (Sum.inl l)))) = _
    rw [evalTsum_setYZero_generatorSeries_inl _ F.x (numGenerators_pos F) (basis_zero F)]
    exact hl l
  · show Desingularization.NonarchimedeanAnalysis.evalTsum F.x (MvPowerSeries.map T.K'.subtype (setYZero (generatorSeries (flagMatrixCoeffField F) (coeffFieldRelationCoeff F) (Sum.inr r)))) = _
    rw [evalTsum_setYZero_generatorSeries_inr _ F.x (numGenerators_pos F) (basis_zero F)]
    change ∑ l, (F.a r l) * ∑ l', ((((flagMatrixCoeffField F)⁻¹ l l' : T.K')) : P) * F.x l' = η (F.h1 r)
    simp only [hl]
    exact (F.a_eq r).symm

lemma evalMap_setYZero_generatorSeries_eq_enlargedGenerators (hTay : ∀ c : T.an.kst, evalMap T.K'.subtype F.x (setYZero ((fFiniteGroundFrame F).alT c)) = η (c : K))
    {F' : WoundFrames.FFiniteGroundFrame p T.K' T.an.kst} (x' : Fin F'.m → P)
    (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.M ⊕ Fin F.M1) T.an.kst)
    (hlast : ∀ i, evalMap T.K'.subtype x' (setYZero (generatorSeries F'.M F'.a i)) =
        ∑ s ∈ (ψ i).support, evalMap T.K'.subtype F.x (setYZero ((fFiniteGroundFrame F).alT (MvPolynomial.coeff s (ψ i)))) *
          s.prod fun j n => evalMap T.K'.subtype F.x (setYZero (generatorSeries (fFiniteGroundFrame F).M (fFiniteGroundFrame F).a j)) ^ n)
    (i : Fin F'.m ⊕ Fin F'.M1) : evalMap T.K'.subtype x' (setYZero (generatorSeries F'.M F'.a i)) = η (enlargedGenerators F ψ i) := by
  rw [hlast i, enlargedGenerators, evalGenerators, MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_eq, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hTay, map_mul, map_prod]
  congr 1
  unfold Finsupp.prod
  refine Finset.prod_congr rfl fun jj _ => ?_
  dsimp only
  rw [evalMap_setYZero_generatorSeries_fFiniteGroundFrame F jj, map_pow]

end

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p : ℕ} {η : K →ₐ[k] P} {n n' j : ℕ} {T : UltrametricSetting p η n n' j} (F : OrthonormalFlagFrame T)
  (F' : WoundFrames.FFiniteGroundFrame p T.K' T.an.kst) (x' : Fin F'.m → P) (e : Fin F.M ↪ Fin F'.m) (e1 : Fin F.M1 ↪ Fin F'.M1)
  (ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.M ⊕ Fin F.M1) T.an.kst)

structure EnlargedFrameHyp : Prop where
  hx'e : ∀ l, x' (e l) = F.x l
  fv : IsOrthonormalFrame p F' T.K'.subtype x'
  hPeq : ∀ z : T.K', z ∈ F'.P → (z : P) ∈ T.P₀
  he0 : e ⟨0, numGenerators_pos F⟩ = ⟨0, F'.m_pos⟩
  hψ : ∀ i, ψ (Sum.map e e1 i) = MvPolynomial.X i
  hker : ∀ Q, MvPolynomial.aeval ψ Q ∈ Ideal.span (Set.range F.f) ↔ Q ∈ Ideal.span (Set.range F'.f)
  hval : ∀ i, evalMap T.K'.subtype x' (setYZero (generatorSeries F'.M F'.a i)) = η (enlargedGenerators F ψ i)

variable {F F' x' e e1 ψ}

lemma EnlargedFrameHyp.sumElim_enlargedGenerators (H : EnlargedFrameHyp F F' x' e e1 ψ) (z : Fin F'.m ⊕ Fin F'.M1) :
    Sum.elim (fun l => enlargedGenerators F ψ (Sum.inl l)) (fun r => enlargedGenerators F ψ (Sum.inr r)) z = enlargedGenerators F ψ z := by
  rcases z with l | r <;> rfl

noncomputable def enlargedFrame (H : EnlargedFrameHyp F F' x' e e1 ψ) : OrthonormalFlagFrame T where
  M := F'.m
  h := fun l => enlargedGenerators F ψ (Sum.inl l)
  A := F'.M.map T.K'.subtype
  A_mem := fun a l => (F'.M a l).2
  diag := fun a => ⟨H.hPeq _ (F'.diag a).1, fun h0 => (F'.diag a).2 (Subtype.ext h0)⟩
  tri := fun a l h => congrArg Subtype.val (F'.tri a l h)
  one := ⟨⟨0, F'.m_pos⟩, rfl, by
    rw [← H.he0]
    have := enlargedGenerators_sumMap F ψ H.hψ (Sum.inl ⟨0, numGenerators_pos F⟩)
    simp only [Sum.map_inl, Sum.elim_inl] at this
    rw [this, generators_zero]⟩
  x := x'
  x_eq := eq_sum_frameMatrix_mul_enlargedGenerators F ψ x' H.fv.1 H.hval
  x_le := H.fv.2.1
  orth := fun c hc a => H.fv.2.2 (fun b => ⟨c b, hc b⟩) a
  aff := fun y hy => by
    obtain ⟨c, hcR, hcK, hcx⟩ := F.aff y hy
    refine ⟨reindexSeries e c, isRestricted_reindexSeries e hcR, coeff_reindexSeries_mem_and_norm_le e T.K' ‖y‖ (norm_nonneg _) hcK, ?_⟩
    rw [evalTsum_reindexSeries]
    have : (fun l => x' (e l)) = F.x := funext H.hx'e
    rw [this]; exact hcx
  gen := trivial
  N := (Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring.exists_degree_bound_of_norm_eval_lt_one T.K' x').choose
  rel := (Desingularization.LogResolution.DeckTransformations.ClosedGeneratedSubring.exists_degree_bound_of_norm_eval_lt_one T.K' x').choose_spec
  M1 := F'.M1
  h1 := fun r => enlargedGenerators F ψ (Sum.inr r)
  a := F'.a.map T.K'.subtype
  a_mem := fun r l => (F'.a r l).2
  a_eq := enlargedGenerators_inr_eq_sum_dependentCoeff F ψ x' H.fv.1 H.hval
  tb_mem := fun i => ⟨e1 (tGeneratorIndex F i), by
    have := enlargedGenerators_sumMap F ψ H.hψ (Sum.inr (tGeneratorIndex F i))
    simp only [Sum.map_inr, Sum.elim_inr] at this
    rw [this, dependentGenerators_tGeneratorIndex]⟩
  ss_mem := fun b => by
    have hs := sum_elim_varPBasisIndex F b
    rcases hI : varPBasisIndex F b with l | r
    · left
      refine ⟨e l, ?_⟩
      have := enlargedGenerators_sumMap F ψ H.hψ (Sum.inl l)
      rw [hI] at hs
      simp only [Sum.map_inl, Sum.elim_inl] at this hs
      rw [this, hs]
    · right
      refine ⟨e1 r, ?_⟩
      have := enlargedGenerators_sumMap F ψ H.hψ (Sum.inr r)
      rw [hI] at hs
      simp only [Sum.map_inr, Sum.elim_inr] at this hs
      rw [this, hs]
  Aring := F.Aring
  Aring_eq := (closure_enlargedGenerators_eq_generatedRing F ψ H.hψ).symm
  frac := F.frac
  ypb := F.ypb
  nf := F'.nf
  f := F'.f
  f_ker := fun Q => by
    have h1 : MvPolynomial.eval₂ T.an.kst.subtype
        (Sum.elim (fun l => enlargedGenerators F ψ (Sum.inl l)) (fun r => enlargedGenerators F ψ (Sum.inr r))) Q = evalGenerators F (MvPolynomial.aeval ψ Q) :=
      eval₂_enlargedGenerators_eq_evalGenerators_aeval F ψ Q
    rw [h1]
    exact (evalGenerators_eq_zero_iff F _).trans (H.hker Q)
  A00 := fun a ha => by
    have : a = ⟨0, F'.m_pos⟩ := Fin.ext ha
    subst this
    exact congrArg Subtype.val F'.M00

lemma enlargedFrame_generators (H : EnlargedFrameHyp F F' x' e e1 ψ) (l : Fin F.M) : (enlargedFrame H).h (e l) = F.h l := by
  have := enlargedGenerators_sumMap F ψ H.hψ (Sum.inl l)
  simp only [Sum.map_inl, Sum.elim_inl] at this
  exact this

end
end Desingularization.LogResolution.DeckTransformations.EnlargedFrame

namespace Desingularization.LogResolution.DeckTransformations.EnlargedFrame
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.AlgClosedValuedFields.WoundFrames Desingularization.LogResolution.DeckTransformations.FlagMatrix Desingularization.LogResolution.DeckTransformations.OrthonormalFrames

section
variable {k K P : Type u} [Field k] [Field K] [Algebra k K] [NormedField P] [IsUltrametricDist P] [Algebra k P]
  {p : ℕ} [Fact p.Prime] [CharP P p] {η : K →ₐ[k] P} {n n' j : ℕ} {T : UltrametricSetting p η n n' j} {F : OrthonormalFlagFrame T}
  {F' : WoundFrames.FFiniteGroundFrame p T.K' T.an.kst} {x' : Fin F'.m → P} {e : Fin F.M ↪ Fin F'.m} {e1 : Fin F.M1 ↪ Fin F'.M1}
  {ψ : Fin F'.m ⊕ Fin F'.M1 → MvPolynomial (Fin F.M ⊕ Fin F.M1) T.an.kst}

variable (F F' x' e e1) in
structure FrameDatumCompatibility : Prop where
  hiff : ∀ G : MvPowerSeries (Fin F'.m) T.K', Desingularization.NonarchimedeanAnalysis.IsRestricted G → (evalMap T.K'.subtype x' G = 0 ↔ F'.MemRelationIdealAtYZero G)
  hP : F'.P = (fFiniteGroundFrame F).P
  hρ : F'.ρ = (fFiniteGroundFrame F).ρ
  hal : F'.al = (fFiniteGroundFrame F).al
  hj : ∃ hj : F'.j = (fFiniteGroundFrame F).j, ∀ s, F'.u (Fin.cast hj.symm s) = (fFiniteGroundFrame F).u s
  h0 : ∃ h0 : F'.e0 = (fFiniteGroundFrame F).e0, ∀ i, F'.s0 (Fin.cast h0.symm i) = (fFiniteGroundFrame F).s0 i
  h1 : ∃ h1 : F'.e'' = (fFiniteGroundFrame F).e'', (∀ b, F'.ss (Fin.cast h1.symm b) = (fFiniteGroundFrame F).ss b) ∧
    ∀ b, F'.ssIdx (Fin.cast h1.symm b) = Sum.map e e1 ((fFiniteGroundFrame F).ssIdx b)
  hnt : ∃ hnt : F'.nt = (fFiniteGroundFrame F).nt, ∀ i, F'.tIdx (Fin.cast hnt.symm i) = e1 ((fFiniteGroundFrame F).tIdx i)
  hτ : F'.mτ = (fFiniteGroundFrame F).mτ
  hmt : T.l + (fFiniteGroundFrame F).mτ = n

noncomputable def enlargedGroundFrame (H : EnlargedFrameHyp F F' x' e e1 ψ) : WoundFrames.FFiniteGroundFrame p T.K' T.an.kst :=
  { F' with
    dg := (enlargedFrame H).N
    Ibar := {Gb | Gb.totalDegree ≤ (enlargedFrame H).N ∧ ∃ G : MvPowerSeries (Fin F'.m) T.K', CoeffNormLeOne G ∧ Desingularization.NonarchimedeanAnalysis.IsRestricted G ∧
      F'.MemRelationIdealAtYZero G ∧ Desingularization.NonarchimedeanAnalysis.IsReduction G Gb} }

noncomputable def enlargedFrameDatum (H : EnlargedFrameHyp F F' x' e e1 ψ) (D : FrameDatumCompatibility F F' x' e e1) : FrobeniusFiniteFrameDatum (enlargedFrame H) where
  Fr := enlargedGroundFrame H
  em := rfl
  ej := D.hj.fst
  P_eq := fun z => by
    show z ∈ F'.P ↔ _
    rw [D.hP]; exact Iff.rfl
  u_eq := fun i => by
    obtain ⟨hj, hu⟩ := D.hj
    have h2 := hu (Fin.cast hj i)
    have h3 : Fin.cast hj.symm (Fin.cast hj i) = i := Fin.ext rfl
    rw [h3] at h2
    exact h2
  M_eq := fun a l => rfl
  Ibar_eq := fun _ => Iff.rfl
  e0_eq := D.h0.fst
  e''_eq := D.h1.fst
  s0_eq := D.h0.snd
  ss_eq := D.h1.snd.1
  al_eq := fun c => by
    show F'.al c = _
    rw [D.hal]; rfl
  M1_eq := rfl
  a_eq := fun r l => rfl
  nf_eq := rfl
  f_eq := fun i => by
    have : (Sum.map (Fin.cast (rfl : F'.m = F'.m)) (Fin.cast (rfl : F'.M1 = F'.M1)) :
        Fin F'.m ⊕ Fin F'.M1 → Fin F'.m ⊕ Fin F'.M1) = id := by
      funext z; rcases z with z | z <;> rfl
    show F'.f i = MvPolynomial.rename (Sum.map (Fin.cast rfl) (Fin.cast rfl)) (F'.f (Fin.cast rfl i))
    rw [this, MvPolynomial.rename_id]; rfl
  dg_eq := rfl
  rho_eq := D.hρ
  nt_eq := D.hnt.fst
  t_idx := fun i => by
    obtain ⟨hnt, ht⟩ := D.hnt
    have h2 := ht (Fin.cast hnt i)
    have h3 : Fin.cast hnt.symm (Fin.cast hnt i) = i := Fin.ext rfl
    rw [h3] at h2
    show enlargedGenerators F ψ (Sum.inr (F'.tIdx i)) = _
    rw [h2]
    have := enlargedGenerators_sumMap F ψ H.hψ (Sum.inr (tGeneratorIndex F (Fin.cast hnt i)))
    simp only [Sum.map_inr, Sum.elim_inr] at this
    rw [show (fFiniteGroundFrame F).tIdx (Fin.cast hnt i) = tGeneratorIndex F (Fin.cast hnt i) from rfl, this, dependentGenerators_tGeneratorIndex]
    rfl
  ss_idx := fun b => by
    obtain ⟨h1, -, hsI⟩ := D.h1
    have h2 := hsI (Fin.cast h1 b)
    have h3 : Fin.cast h1.symm (Fin.cast h1 b) = b := Fin.ext rfl
    rw [h3] at h2
    have hmap : (Sum.map (Fin.cast (rfl : F'.m = F'.m)) (Fin.cast (rfl : F'.M1 = F'.M1)) :
        Fin F'.m ⊕ Fin F'.M1 → Fin F'.m ⊕ Fin F'.M1) = id := by
      funext z; rcases z with z | z <;> rfl
    show Sum.elim (fun l => enlargedGenerators F ψ (Sum.inl l)) (fun r => enlargedGenerators F ψ (Sum.inr r))
      (Sum.map (Fin.cast rfl) (Fin.cast rfl) (F'.ssIdx b)) = _
    rw [hmap, id, h2, H.sumElim_enlargedGenerators]
    exact (enlargedGenerators_sumMap F ψ H.hψ _).trans (sum_elim_varPBasisIndex F _)
  normal := fun c hc h0 => (D.hiff c hc).1 h0
  mt_eq := by
    show T.l + F'.mτ = n
    rw [D.hτ]; exact D.hmt

end
end Desingularization.LogResolution.DeckTransformations.EnlargedFrame

namespace Desingularization.LogResolution.DeckTransformations
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AlgClosedValuedFields.LinearCompactness Desingularization.NonarchimedeanAnalysis.Polydisc Desingularization.LogResolution.DeckTransformations.FlagMatrix Desingularization.LogResolution.DeckTransformations.OrthonormalFrames

theorem frameEnlargesToDatum_of_frameValuesProperties {k : Type u} [Field k] {p : ℕ} [Fact p.Prime] [CharP k p] (hV : FrameValuesProperties.{u} k p)
    (hN : ExistsNormalFrameExtension.{u} p) (κ : QuotientKind) : FrameEnlargesToDatum k p κ := by
  intro K P _ _ _ _ _ v G η n t s e' j hj hiso hFr hsj Y hsF heF hkap F
  haveI : CharP P p := charP_of_injective_algebraMap (algebraMap k P).injective p
  haveI : CharP K p := charP_of_injective_algebraMap (algebraMap k K).injective p
  obtain ⟨hFV, hInd, hF0, hAFF, hSph, hTay⟩ := hV K P η n 0 j (n - j) Y.T F
  haveI := charP_coeffField (T := Y.T.toUltrametricSetting) (p := p)
  haveI := completeSpace_coeffField (T := Y.T.toUltrametricSetting)
  haveI : CompleteSpace P := Desingularization.AbsorbingWords.GaussPointIsometries.completeSpace_of_sphericallyComplete Y.T.big.sph
  obtain ⟨F', x', e, e1, ψ, hx'e, hFV', -, -, hiff, hP, hρ, hal, hj', h0', h1', hnt', he0, -, -, -, -, hτ, hψ, hker,
    hlast⟩ := hN Y.T.K' P Y.T.an.kst (fFiniteGroundFrame F) Y.T.K'.subtype F.x hSph (fun _ => rfl) hFV hInd hF0 hAFF
  have H : EnlargedFrame.EnlargedFrameHyp F F' x' e e1 ψ :=
    { hx'e := hx'e
      fv := hFV'
      hPeq := fun z hz => by rw [hP] at hz; exact hz
      he0 := he0
      hψ := hψ
      hker := hker
      hval := EnlargedFrame.evalMap_setYZero_generatorSeries_eq_enlargedGenerators F hTay x' ψ hlast }
  have D : EnlargedFrame.FrameDatumCompatibility F F' x' e e1 :=
    { hiff := hiff
      hP := hP
      hρ := hρ
      hal := hal
      hj := hj'
      h0 := h0'
      h1 := h1'
      hnt := hnt'
      hτ := hτ.fst
      hmt := FlagMatrix.numBaseGenerators_add_ringPBasisCard F }
  exact ⟨EnlargedFrame.enlargedFrame H, ⟨e, EnlargedFrame.enlargedFrame_generators H⟩, ⟨EnlargedFrame.enlargedFrameDatum H D⟩⟩

end Desingularization.LogResolution.DeckTransformations
