import Desingularization.LogResolution.FFiniteResolution.GroundChange.EnlargedRelations
open MvPowerSeries

universe u
namespace Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
open Desingularization.LogResolution.AlgClosedValuedFields Desingularization.NonarchimedeanAnalysis Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction Desingularization.LogResolution.DeckTransformations.PBasisPowerSpan

section
variable {E Pf : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]

lemma sum_map_sub_mul {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (γ γ' : Fin m → E) :
    ∑ l, ι ((γ - γ') l) * x l = ∑ l, ι (γ l) * x l - ∑ l, ι (γ' l) * x l := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Pi.sub_apply, map_sub, sub_mul]

lemma norm_sum_map_mul_le {m : ℕ} (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) (x : Fin m → Pf) (hx1 : ∀ l, ‖x l‖ ≤ 1)
    (b : Fin m → E) {r : ℝ} (hr : 0 ≤ r) (hb : ∀ l, ‖b l‖ ≤ r) : ‖∑ l, ι (b l) * x l‖ ≤ r :=
  IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hr fun l _ => by
    rw [norm_mul, hι]
    calc ‖b l‖ * ‖x l‖ ≤ r * 1 := mul_le_mul (hb l) (hx1 l) (norm_nonneg _) hr
      _ = r := mul_one r

theorem exists_best_approximation {m : ℕ} (ι : E →+* Pf) (hι : ∀ y, ‖ι y‖ = ‖y‖) (x : Fin m → Pf) (hx1 : ∀ l, ‖x l‖ ≤ 1)
    (hon : ∀ b : Fin m → E, ∀ l, ‖b l‖ ≤ ‖∑ l', ι (b l') * x l'‖)
    (hsc : Desingularization.AbsorbingWords.SphericallyComplete (⊤ : Subfield E)) (y : Pf) :
    ∃ β : Fin m → E, ∀ γ : Fin m → E, ‖y - ∑ l, ι (β l) * x l‖ ≤ ‖y - ∑ l, ι (γ l) * x l‖ := by
  set r : (Fin m → E) → ℝ := fun γ => ‖y - ∑ l, ι (γ l) * x l‖ with hr
  have key : ∀ γ γ' l, ‖γ l - γ' l‖ ≤ max (r γ) (r γ') := by
    intro γ γ' l
    have h1 := hon (γ - γ') l
    rw [sum_map_sub_mul] at h1
    have : ∑ l, ι (γ l) * x l - ∑ l, ι (γ' l) * x l =
        (y - ∑ l, ι (γ' l) * x l) - (y - ∑ l, ι (γ l) * x l) := by ring
    rw [this] at h1
    refine h1.trans ?_
    rw [sub_eq_add_neg]
    refine (IsUltrametricDist.norm_add_le_max _ _).trans ?_
    rw [norm_neg]
    exact (max_comm _ _).le
  have hpt : ∀ l, ∃ z : (⊤ : Subfield E), ∀ γ : Fin m → E, ‖(z : E) - γ l‖ ≤ r γ := by
    intro l
    obtain ⟨z, hz⟩ := hsc (Set.range fun γ : Fin m → E => ((⟨γ l, trivial⟩ : (⊤ : Subfield E)), r γ))
      ⟨_, ⟨0, rfl⟩⟩ (by
        rintro _ ⟨γ, rfl⟩ _ ⟨γ', rfl⟩
        rcases le_total (r γ) (r γ') with h | h
        · refine ⟨⟨γ l, trivial⟩, ?_, ?_⟩
          · rw [Metric.mem_closedBall, dist_self]; exact norm_nonneg _
          · rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm]
            exact (key γ γ' l).trans (max_le h le_rfl)
        · refine ⟨⟨γ' l, trivial⟩, ?_, ?_⟩
          · rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm, ← norm_neg, neg_sub]
            exact (key γ γ' l).trans (max_le le_rfl h)
          · rw [Metric.mem_closedBall, dist_self]; exact norm_nonneg _)
    refine ⟨z, fun γ => ?_⟩
    have := Set.mem_iInter₂.1 hz _ ⟨γ, rfl⟩
    rw [Metric.mem_closedBall, Subtype.dist_eq, dist_eq_norm] at this
    exact this
  choose z hz using hpt
  refine ⟨fun l => (z l : E), fun γ => ?_⟩
  have h2 : ‖∑ l, ι ((γ - fun l => (z l : E)) l) * x l‖ ≤ r γ :=
    norm_sum_map_mul_le ι hι x hx1 _ (norm_nonneg _) fun l => by
      rw [Pi.sub_apply, ← norm_neg, neg_sub]; exact hz l γ
  rw [sum_map_sub_mul] at h2
  have : y - ∑ l, ι (z l : E) * x l =
      (y - ∑ l, ι (γ l) * x l) + (∑ l, ι (γ l) * x l - ∑ l, ι (z l : E) * x l) := by ring
  rw [this]
  exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl h2)

end

section
variable {E Pf : Type u} [NormedField E] [NormedField Pf]

noncomputable def closedSubring {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) : Subring Pf :=
  (Subring.closure (Set.range ι ∪ Set.range x)).topologicalClosure

lemma mem_closedSubring_iff {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (z : Pf) : z ∈ closedSubring ι x ↔ z ∈ closureAdjoinRange ι x := by
  unfold closedSubring closureAdjoinRange
  exact Iff.rfl

lemma closureAdjoinRange_subset_of_forall_mem {m m' : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (x' : Fin m' → Pf) (h : ∀ l, x' l ∈ closureAdjoinRange ι x) :
    closureAdjoinRange ι x' ⊆ closureAdjoinRange ι x := by
  have hcl : IsClosed (closureAdjoinRange ι x) := isClosed_closure
  refine closure_minimal ?_ hcl
  intro z hz
  rw [← mem_closedSubring_iff]
  refine (Subring.closure_le.2 ?_) hz
  rintro _ (⟨c, rfl⟩ | ⟨l, rfl⟩)
  · rw [SetLike.mem_coe, mem_closedSubring_iff]
    exact subset_closure (Subring.subset_closure (Or.inl ⟨c, rfl⟩))
  · rw [SetLike.mem_coe, mem_closedSubring_iff]; exact h l

end

section
variable {p : ℕ} {E Pf κ : Type u} [NormedField E] [IsUltrametricDist E] [NormedField Pf] [IsUltrametricDist Pf]
  [Field κ]

lemma evalPolynomialAtGenerators_mem_closureAdjoinRange (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (Q : MvPolynomial (Fin F.m ⊕ Fin F.M1) κ) :
    evalPolynomialAtGenerators F ι x Q ∈ closureAdjoinRange ι x := by
  rw [← mem_closedSubring_iff]
  refine Subring.sum_mem _ fun s _ => Subring.mul_mem _ ?_ ?_
  · rw [mem_closedSubring_iff]; exact evalFrame_mem_closureAdjoinRange ι x _
  · unfold Finsupp.prod
    exact Subring.prod_mem _ fun j _ => Subring.pow_mem _ (by rw [mem_closedSubring_iff]; exact evalFrame_mem_closureAdjoinRange ι x _) _

lemma evalPolynomialAtGenerators_X (F : FrobeniusFiniteFrame p E κ) (ι : E →+* Pf) (x : Fin F.m → Pf) (j : Fin F.m ⊕ Fin F.M1) :
    evalPolynomialAtGenerators F ι x (MvPolynomial.X j) = generatorValue F ι x j := by
  classical
  unfold evalPolynomialAtGenerators coeffValue
  rw [MvPolynomial.support_X, Finset.sum_singleton, MvPolynomial.coeff_X', if_pos rfl, map_one, restrictYZero_eq_setYZeroRingHom,
    map_one, evalFrame_one, one_mul, Finsupp.prod_single_index (by simp), pow_one]

lemma generatorValue_sumMap {F F' : FrobeniusFiniteFrame p E κ} {ι : E →+* Pf} {x : Fin F.m → Pf} {x' : Fin F'.m → Pf}
    {e : Fin F.m ↪ Fin F'.m} {e1 : Fin F.M1 ↪ Fin F'.M1}
    (hh : ∀ i, frameLinearForms F'.M F'.a (Sum.map e e1 i) = rename (e.sumMap e1) (frameLinearForms F.M F.a i))
    (hx : ∀ l, x' (e l) = x l) (i : Fin F.m ⊕ Fin F.M1) : generatorValue F' ι x' (Sum.map e e1 i) = generatorValue F ι x i := by
  unfold generatorValue
  rw [hh, restrictYZero_rename, evalFrame_rename ι e x x' hx]

lemma evalFrame_frameCoord {m : ℕ} (ι : E →+* Pf) (x : Fin m → Pf) (hm : 0 < m) (hx0 : x ⟨0, hm⟩ = 1) (l : Fin m) :
    evalFrame ι x (frameCoord l) = x l := by
  unfold frameCoord
  split_ifs with h
  · have : l = ⟨0, hm⟩ := Fin.ext h
    rw [this, hx0, evalFrame_one]
  · exact evalFrame_X ι x l

variable [CompleteSpace Pf]

lemma evalFrame_restrictYZero_frameLinearForms_inl {m M1 : ℕ} (M : Matrix (Fin m) (Fin m) E) (a : Matrix (Fin M1) (Fin m) E) (ι : E →+* Pf)
    (x : Fin m → Pf) (hm : 0 < m) (hι : ∀ y, ‖ι y‖ ≤ ‖y‖)
    (hx : ∀ l, ‖x l‖ ≤ 1) (hx0 : x ⟨0, hm⟩ = 1) (l : Fin m) :
    evalFrame ι x (restrictYZero (frameLinearForms M a (Sum.inl l))) = ∑ l', ι (M⁻¹ l l') * x l' := by
  rw [restrictYZero_eq_setYZeroRingHom]
  simp only [frameLinearForms, Sum.elim_inl, map_sum, map_mul, setYZeroRingHom_C, setYZeroRingHom_frameCoordInl]
  rw [evalFrame_sum hι hx _ _ fun l' _ => isRestricted_mul (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l')]
  refine Finset.sum_congr rfl fun l' _ => ?_
  rw [evalFrame_mul hι hx (Desingularization.LogResolution.AnalyticFrames.CoefficientLiftOfAction.isRestricted_C _) (isRestricted_frameCoord l'), evalFrame_C, evalFrame_frameCoord ι x hm hx0]

end

end Desingularization.LogResolution.FFiniteRings.GroundFieldChange.AnchorMovingBasis.FrameEnlargementMatrix
