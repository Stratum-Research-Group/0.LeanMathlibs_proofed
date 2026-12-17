import LargeCharacteristic.Stage.GeneralStepPoints
import LargeCharacteristic.Stage.GradedLocal
import LargeCharacteristic.Stage.GradedSubalgebraIdeals

noncomputable section

namespace LargeCharacteristic

variable {R : Type*} [CommRing R] {r : ℕ}

private def nextPointPlus_initHom : (Fin (r + 1) → ℤ) →+ (Fin r → ℤ) where
  toFun := Fin.init
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] private theorem nextPointPlus_initHom_apply (v : Fin (r + 1) → ℤ) :
    nextPointPlus_initHom v = Fin.init v :=
  rfl

namespace AffineStage.StageFiltration

variable {st : AffineStage R r}

private theorem nextPointPlus_mapDomain_mem (D : st.StageFiltration) (y : D.plus) :
    AddMonoidAlgebra.mapDomainAlgHom R R nextPointPlus_initHom (y : Laurent R (r + 1)) ∈
      st.algebra := by
  classical
  intro l
  change (AddMonoidAlgebra.mapDomain nextPointPlus_initHom (y : Laurent R (r + 1))).coeff l ∈ st.J l
  rw [AddMonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain, Finsupp.sum_apply]
  refine Ideal.sum_mem _ fun v _ => ?_
  dsimp only
  rw [Finsupp.single_apply]
  split_ifs with h
  · have hv : (y : Laurent R (r + 1)).coeff v ∈ D.plusIdeal v := y.2 v
    have hl : Fin.init v = l := h
    rw [← hl]
    exact (Ideal.mem_inf.1 hv).1
  · exact Ideal.zero_mem _

private def nextPointPlus_setT (D : st.StageFiltration) : D.plus →ₐ[R] st.algebra :=
  ((AddMonoidAlgebra.mapDomainAlgHom R R nextPointPlus_initHom).comp D.plus.val).codRestrict
    st.algebra (fun y => nextPointPlus_mapDomain_mem D y)

private theorem nextPointPlus_coe_setT (D : st.StageFiltration) (y : D.plus) :
    ((nextPointPlus_setT D y : st.algebra) : Laurent R r) =
      AddMonoidAlgebra.mapDomain nextPointPlus_initHom (y : Laurent R (r + 1)) :=
  rfl

private theorem nextPointPlus_setT_includeBase (D : st.StageFiltration) (x : st.algebra) :
    nextPointPlus_setT D (D.includeBase x) = x := by
  apply Subtype.ext
  rw [nextPointPlus_coe_setT]
  change AddMonoidAlgebra.mapDomain nextPointPlus_initHom
    (AddMonoidAlgebra.mapDomain baseDegree (x : Laurent R r)) = (x : Laurent R r)
  rw [← AddMonoidAlgebra.coeff_inj, AddMonoidAlgebra.coeff_mapDomain,
    AddMonoidAlgebra.coeff_mapDomain, ← Finsupp.mapDomain_comp]
  have hc : (⇑(nextPointPlus_initHom (r := r)) ∘ ⇑(baseDegree (r := r))) = id := by
    funext l
    simp [baseDegree]
  rw [hc, Finsupp.mapDomain_id]

theorem nextPointPlus_exists_next_point (D : st.StageFiltration) {M j : ℕ} (hM : 1 ≤ M)
    (hl : D.Link M j hM) (q₀ : Ideal st.algebra) (hq₀ : st.IsPoint q₀) (hFF : ¬ D.FF 1 ≤ q₀) :
    ∃ q' : Ideal (D.next M j hM).algebra, (D.next M j hM).IsPoint q' := by
  classical
have := hq₀.1
  let P : Ideal D.plus := q₀.comap (nextPointPlus_setT D)
  have : P.IsPrime := Ideal.comap_isPrime _ _
  have hS : IsGradedSubalgebra D.plus := (D.plusStage 1 0 le_rfl).algebra_isGraded
  obtain ⟨hQp, hQh, -⟩ := homogeneousCore_isPrime hS P
  obtain ⟨h, hh, hhq⟩ := Set.not_subset.1 hFF
  obtain ⟨l, hlq⟩ : ∃ l, (⟨Laurent.component (h : Laurent R r) l,
      st.algebra_isGraded h h.2 l⟩ : st.algebra) ∉ q₀ := by
    by_contra hcon
    push Not at hcon
    apply hhq
    rw [gradedSub_eq_sum_component st.algebra_isGraded h]
    exact Ideal.sum_mem _ fun l _ => hcon l
  have hcF : (⟨Laurent.component (h : Laurent R r) l, st.algebra_isGraded h h.2 l⟩ : st.algebra) ∈
      D.FF 1 :=
    D.FF_homogeneous 1 h hh l _
  have haP : (h : Laurent R r).coeff l ∈ D.plusIdeal (Fin.snoc l (-1)) := by
    refine Ideal.mem_inf.2 ⟨?_, Submodule.mem_comap.2 (Submodule.mem_map.2
      ⟨⟨Laurent.component (h : Laurent R r) l, st.algebra_isGraded h h.2 l⟩, ?_, ?_⟩)⟩
    · rw [Fin.init_snoc]
      exact h.2 l
    · simpa using hcF
    · simp [Laurent.component, Laurent.monomial, Fin.init_snoc]
  let y : D.plus := ⟨Laurent.monomial (Fin.snoc l (-1)) ((h : Laurent R r).coeff l),
    (D.plusStage 1 0 le_rfl).monomial_mem_algebra haP⟩
  have hyP : y ∉ P := by
    intro hy
    apply hlq
    have hy' : nextPointPlus_setT D y =
        ⟨Laurent.component (h : Laurent R r) l, st.algebra_isGraded h h.2 l⟩ := by
      apply Subtype.ext
      rw [nextPointPlus_coe_setT]
      simp [y, Laurent.monomial, Laurent.component, AddMonoidAlgebra.mapDomain_single]
    rw [← hy']
    exact hy
  have hle : (homogeneousCore P).comap D.includeBase ≤ q₀ := by
    intro x hx
    have h' : nextPointPlus_setT D (D.includeBase x) ∈ q₀ :=
      homogeneousCore_le P (Ideal.mem_comap.1 hx)
    rwa [nextPointPlus_setT_includeBase] at h'
  have hgood : IsGoodPrime (D.plusStage M j hM).lam (homogeneousCore P) :=
    (hl.2 (homogeneousCore P) hQp).2 ⟨degreeSet_antitone hle hq₀.2.2, y, Fin.snoc l (-1),
      Laurent.monomial_isHomogeneousOfDegree _ _, by simp,
      fun hy => hyP (homogeneousCore_le P hy)⟩
  have hpt : (D.plusStage M j hM).IsPoint (homogeneousCore P) := ⟨hQp, hQh, hgood⟩
  have := hQp
  have : ((homogeneousCore P).comap (D.toPlus M j hM)).IsPrime := Ideal.comap_isPrime _ _
  exact ⟨_, (D.isPoint_next_iff hM hl _ (homogeneousCore P) rfl).2 hpt⟩

end AffineStage.StageFiltration

end LargeCharacteristic

end
