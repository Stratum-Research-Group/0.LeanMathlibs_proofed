import Desingularization.LogResolution.ResolutionOverIntegers.CohenRings.MoveLifts.TorsorAlgebras.TiltChartProductExtension
universe u

namespace Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase.CoordinateWeights

open Desingularization.LogResolution.ExistenceOfResolution.ToricExtension  Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartDistance Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TorusQuotientLogRegularity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.TiltCorrespondence Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.MixedChartAdditivity.TiltChartAtlas
open Desingularization.LogResolution.ExistenceOfResolution.UntiltLogChart (PerfectCompleteValuation)
open Desingularization.LogResolution.ExistenceOfResolution.TiltPolydisc (torusWeight extendWeight)

theorem coord_not_mem_completionIdeal {n p : ℕ} {S : Type u} [CommRing S] (hp : p.Prime) (C : Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart p n S) (hne : C.completionIdeal ≠ ⊤)
    {l : Fin n} (hl : l ∉ C.xs) : C.coord l ∉ C.completionIdeal := by
  intro h
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 h
  let δ := C.partialDerivation hp l
  have hδ : ∀ i, δ (C.coord i) = if i = l then 1 else 0 := fun i => C.partialDerivation_coord hp l i
  have hx : δ C.monomial = 0 := by
    refine Finset.prod_induction _ (fun x => δ x = 0) (fun x y hx hy => by rw [Derivation.leibniz, hx, hy]; simp)
      (by simp) fun i _ => ?_
    by_cases hi : i = l
    · rw [hi, C.α_zero l hl]; simp
    · rw [Derivation.leibniz_pow, hδ, if_neg hi]; simp
  have h1 := congrArg δ hab
  rw [hδ, if_pos rfl, map_add, Derivation.leibniz, Derivation.leibniz, hx, Derivation.map_natCast] at h1
  exact hne ((Ideal.eq_top_iff_one _).2 (Ideal.mem_span_pair.2 ⟨δ a, δ b, by
    rw [← h1]; simp only [smul_eq_mul, Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.StrictLogChart.monomial]; ring⟩))

theorem degree_mem_of_mem_iSup {ι B : Type*} [CommRing B] [DecidableEq ι] [AddMonoid ι] (ℬ : ι → AddSubgroup B) [GradedRing ℬ]
    {x : B} (hx : x ≠ 0) {g : ι} (hg : x ∈ ℬ g) {W : Set ι} (hW : x ∈ ⨆ w ∈ W, ℬ w) : g ∈ W := by
  by_contra hn
  have key : ∀ y ∈ ⨆ w ∈ W, ℬ w, GradedRing.proj ℬ g y = 0 := fun y hy => by
    refine (iSup₂_le fun w hw z hz => ?_ : (⨆ w ∈ W, ℬ w) ≤ (GradedRing.proj ℬ g).ker) hy
    exact DirectSum.decompose_of_mem_ne ℬ hz (fun h => hn (h ▸ hw))
  exact hx ((DirectSum.decompose_of_mem_same ℬ hg).symm.trans (key x hW))

variable {p : ℕ} [Fact p.Prime] {O : Type u} [CommRing O] [CharP O p] [PerfectRing O p]
variable {Vp : PerfectCompleteValuation p O} {Λ kb : Type u} [CommRing Λ] [Field kb] {red : Λ →+* kb} {mt : ℕ} {t : Fin mt → Λ}
    {KV : Type u} [Field KV] [Algebra Λ KV] {j : ℕ} {FV : EquivariantBoundaryVariety Λ KV j}
    {TD : TiltProductData Vp Λ kb red KV t j FV} {ek : IsSurjectiveReductionWithKernel p red t}

theorem componentLabel_eq_inl_iff (CD : TiltChart TD ek) (b : Fin TD.r) (m : Fin CD.zc.n) (hm : m ∈ CD.P.J) :
    (∃ h : m ∈ CD.P.J, CD.P.componentLabel b = Sum.inl ⟨m, h⟩) ↔ b = (CD.P.μ.symm ⟨m, hm⟩).1 := by
  constructor
  · rintro ⟨h, hl⟩
    by_cases hb : b ∈ CD.P.I
    · have e1 : CD.P.componentLabel b = Sum.inl (CD.P.μ ⟨b, hb⟩) := by
        simp [ProductDoubleChartOverData.componentLabel, Equiv.sumCompl_symm_apply_of_pos hb]
      rw [e1, Sum.inl.injEq] at hl
      have : (⟨b, hb⟩ : {i // i ∈ CD.P.I}) = CD.P.μ.symm ⟨m, hm⟩ := by
        rw [Equiv.eq_symm_apply]; exact hl
      exact congrArg Subtype.val this
    · have e1 : ∃ z, CD.P.componentLabel b = Sum.inr z := by
        simp [ProductDoubleChartOverData.componentLabel, Equiv.sumCompl_symm_apply_of_neg hb]
      obtain ⟨z, hz⟩ := e1
      rw [hz] at hl; cases hl
  · intro hb
    have hi : b ∈ CD.P.I := hb ▸ (CD.P.μ.symm ⟨m, hm⟩).2
    refine ⟨hm, ?_⟩
    have e1 : CD.P.componentLabel b = Sum.inl (CD.P.μ ⟨b, hi⟩) := by
      simp [ProductDoubleChartOverData.componentLabel, Equiv.sumCompl_symm_apply_of_pos hi]
    rw [e1, Sum.inl.injEq]
    have : (⟨b, hi⟩ : {i // i ∈ CD.P.I}) = CD.P.μ.symm ⟨m, hm⟩ := Subtype.ext hb
    rw [this, Equiv.apply_symm_apply]

theorem not_mem_logCoords_of_coordEquiv_ne_inl (CD : TiltChart TD ek) {l : Fin CD.D.n} (hl : ∀ i, CD.P.σ l ≠ Sum.inl i) : l ∉ CD.D.C.xs := by
  classical
  obtain ⟨-, ⟨e, hxs, -⟩, -⟩ := ChartCoordinates.tie_of_mem_charts CD.mem
  have hs : Finset.univ.image (fun i => CD.P.σ.symm (Sum.inl i)) = CD.D.C.xs := by
    refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
      exact (CD.P.hσX _ i (by simp)).2
    · rw [hxs, Finset.card_map]
      exact (Finset.card_image_of_injective _ (CD.P.σ.symm.injective.comp Sum.inl_injective)).ge
  intro h
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 (hs ▸ h)
  exact hl i (by simp)

theorem tiltCoords_weight_mem_of_lift (CD : TiltChart TD ek) {l : Fin CD.D.n} (hl : l ∉ CD.D.C.xs) {g : Fin (j + TD.r) → ℤ}
    (hg : (CD.xbD l : TD.Kb) ∈ TD.T.Fb.G.pc g) (W : Set (Fin (j + TD.r) → ℤ)) (y : CD.D.R)
    (hy : CD.D.ι y = Ideal.Quotient.mk _ (CD.D.C.coord l))
    (hW : y ∈ AddSubgroup.closure {z : CD.D.R | ∃ w ∈ W, (z : TD.Kh) ∈ TD.T.F.G.pc w}) : g ∈ W := by
  classical
  letI := CD.D.instCommRingChartRing
  obtain ⟨-, -, 𝒢, h1, h2⟩ := CD.grD
  letI := 𝒢.graded 1
  have hF : Ideal.span {CD.D.C.definingEquation p} ≤ CD.D.C.completionIdeal ^ 1 := by
    rw [pow_one, Ideal.span_le, Set.singleton_subset_iff]
    exact sub_mem (Ideal.subset_span (by simp)) (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  have hP : Ideal.span {(p : CD.D.S)} ≤ CD.D.C.completionIdeal ^ 1 := by
    rw [pow_one]; exact Ideal.span_mono (by simp)
  refine degree_mem_of_mem_iSup (fun l => (𝒢.𝒜 l).map (Ideal.Quotient.mk (CD.D.C.completionIdeal ^ 1)).toAddMonoidHom)
    (x := Ideal.Quotient.mk (CD.D.C.completionIdeal ^ 1) (CD.D.C.coord l)) ?_ ?_ ?_
  · rw [Ne, Ideal.Quotient.eq_zero_iff_mem, pow_one]
    exact coord_not_mem_completionIdeal Fact.out _ (ChartCoordinates.span_p_monomial_ne_top CD) hl
  · obtain ⟨s, hs, e⟩ := h2.1 g _ hg
    rw [CD.hxbD] at e
    exact ⟨s, hs, Ideal.Quotient.eq.2 (hP (Ideal.Quotient.eq.1 e))⟩
  · have e : Ideal.Quotient.mk (CD.D.C.completionIdeal ^ 1) (CD.D.C.coord l) = Ideal.Quotient.factor hF (CD.D.ι y) := by rw [hy]; rfl
    rw [e]
    clear e hy
    induction hW using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨w, hw, hz⟩ := hz
      obtain ⟨s, hs, e⟩ := h1.1 w z hz
      exact AddSubgroup.mem_iSup_of_mem w (AddSubgroup.mem_iSup_of_mem hw ⟨s, hs, by rw [← e]; rfl⟩)
    | zero => rw [map_zero, map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add, map_add]; exact add_mem ha hb
    | neg a _ ha => rw [map_neg, map_neg]; exact neg_mem ha

theorem radiusCoord_exists_weight (CD : TiltChart TD ek) (m : Fin CD.zc.n) :
    ∃ g : Fin (j + TD.r) → ℤ, CD.radiusCoord m ∈ TD.T.Fb.G.pc g ∧
      ∀ b : Fin TD.r, g (Fin.natAdd j b) = if (∃ h : m ∈ CD.P.J, CD.P.componentLabel b = Sum.inl ⟨m, h⟩) then 1 else 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hRadiusCoordWeight, -⟩ := TD.clauses
  obtain ⟨g, hg⟩ := CD.hxbW (CD.radiusCoordIndex m)
  refine ⟨g, hg, fun b => ?_⟩
  by_cases hm : m ∈ CD.P.J
  · have hi : (CD.P.μ.symm ⟨m, hm⟩).1 ∈ CD.P.I := (CD.P.μ.symm ⟨m, hm⟩).2
    have hσ : CD.P.σ (CD.radiusCoordIndex m) = Sum.inr (Sum.inr (Sum.inl ⟨(CD.P.μ.symm ⟨m, hm⟩).1, hi⟩)) := by
      simp [TiltChart.radiusCoordIndex, hm]
    obtain ⟨-, -, l', -, hlam⟩ := CD.P.hlam _ hi
    have hw := tiltCoords_weight_mem_of_lift CD (not_mem_logCoords_of_coordEquiv_ne_inl CD fun i => by rw [hσ]; simp) hg {_} _ (CD.P.hσlam _ _ hσ)
      (AddSubgroup.subset_closure ⟨_, rfl, hlam⟩)
    rw [Set.mem_singleton_iff.1 hw]
    have key := componentLabel_eq_inl_iff CD b m hm
    simp only [torusWeight, extendWeight, Pi.sub_apply, Fin.val_natAdd]
    by_cases hb : b = (CD.P.μ.symm ⟨m, hm⟩).1
    · rw [if_pos (key.2 hb), hb]; simp
    · rw [if_neg (fun h => hb (key.1 h))]
      have hb' : (b : ℕ) ≠ ((CD.P.μ.symm ⟨m, hm⟩).1 : ℕ) := fun h => hb (Fin.ext h)
      simp [hb']
  · have hσ : CD.P.σ (CD.radiusCoordIndex m) = Sum.inr (Sum.inl ⟨m, hm⟩) := by
      simp [TiltChart.radiusCoordIndex, hm]
    have hcl : ∀ x ∈ ⨆ l, FV.G.pc l ⊓ Subalgebra.toSubmodule CD.zc.A, ∃ hx : x ∈ CD.zc.A,
        (⟨TD.ι x, ChartCoordinates.embedding_mem_affineRing CD ⟨x, hx⟩⟩ : CD.D.R) ∈ AddSubgroup.closure
          {z : CD.D.R | ∃ w ∈ Set.range (extendWeight j TD.r), (z : TD.Kh) ∈ TD.T.F.G.pc w} := fun x hx => by
      refine Submodule.iSup_induction (motive := fun x => ∃ hx : x ∈ CD.zc.A,
        (⟨TD.ι x, ChartCoordinates.embedding_mem_affineRing CD ⟨x, hx⟩⟩ : CD.D.R) ∈ AddSubgroup.closure
          {z : CD.D.R | ∃ w ∈ Set.range (extendWeight j TD.r), (z : TD.Kh) ∈ TD.T.F.G.pc w}) _ hx ?_ ?_ ?_
      · exact fun l x hx => ⟨hx.2, AddSubgroup.subset_closure ⟨_, ⟨l, rfl⟩, hRadiusCoordWeight l x hx.1⟩⟩
      · exact ⟨zero_mem _, by
          rw [show (⟨TD.ι 0, _⟩ : CD.D.R) = 0 from Subtype.ext (map_zero _)]; exact zero_mem _⟩
      · rintro x y ⟨hx, a⟩ ⟨hy, b⟩
        exact ⟨add_mem hx hy, by
          rw [show (⟨TD.ι (x + y), _⟩ : CD.D.R) = ⟨TD.ι x, ChartCoordinates.embedding_mem_affineRing CD ⟨x, hx⟩⟩ + ⟨TD.ι y, ChartCoordinates.embedding_mem_affineRing CD ⟨y, hy⟩⟩
            from Subtype.ext (map_add _ _ _)]; exact add_mem a b⟩
    obtain ⟨hx, hc⟩ := hcl _ (CD.gradedStrictChart.1 (CD.zc.xA m).2)
    have hy : CD.D.ι ⟨TD.ι (CD.zc.xA m : CD.zc.A), ChartCoordinates.embedding_mem_affineRing CD (CD.zc.xA m)⟩ =
        Ideal.Quotient.mk _ (CD.D.C.coord (CD.radiusCoordIndex m)) := by
      rw [CD.P.hΦ (CD.zc.xA m) _ (CD.zc.C.coord m) rfl (CD.zc.hx m), CD.P.hσy _ _ hσ]
    obtain ⟨l', hl'⟩ := tiltCoords_weight_mem_of_lift CD (not_mem_logCoords_of_coordEquiv_ne_inl CD fun i => by rw [hσ]; simp) hg (Set.range (extendWeight j TD.r)) _ hy hc
    subst hl'
    rw [if_neg fun ⟨h, _⟩ => hm h]
    simp [extendWeight]

end Desingularization.LogResolution.ExistenceOfResolution.CohenRingPBasis.ChartFractions.DictionaryWithoutBase.CoordinateWeights
