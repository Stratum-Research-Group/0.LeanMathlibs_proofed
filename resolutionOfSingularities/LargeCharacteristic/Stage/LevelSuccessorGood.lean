import LargeCharacteristic.Stage.GeneralStepPoints
import LargeCharacteristic.Stage.PhaseOneDefs

noncomputable section

namespace LargeCharacteristic

namespace AffineStage

namespace StageFiltration

variable {R : Type*} [CommRing R] {r : ℕ} {st : AffineStage R r} (D : st.StageFiltration)

theorem levelSuccessorGood_degreeMap_snoc (hnu : D.nu = 1) (l : Fin r → ℤ) (c : ℤ) :
    D.degreeMap (Fin.snoc l c) = Fin.snoc l (c - ∑ i, (D.eps i : ℤ) * l i) := by
  simp [degreeMap, hnu]

theorem levelSuccessorGood_degreeMap_bijective (hnu : D.nu = 1) :
    Function.Bijective D.degreeMap := by
  constructor
  · intro v w h
    rw [← Fin.snoc_init_self v, ← Fin.snoc_init_self w, D.levelSuccessorGood_degreeMap_snoc hnu,
      D.levelSuccessorGood_degreeMap_snoc hnu] at h
    have h1 := congrArg Fin.init h
    have h2 := congrArg (fun u => u (Fin.last r)) h
    simp only [Fin.init_snoc, Fin.snoc_last] at h1 h2
    rw [h1] at h2
    rw [← Fin.snoc_init_self v, ← Fin.snoc_init_self w, h1]
    congr 1
    linarith
  · intro u
    refine ⟨Fin.snoc (Fin.init u) (u (Fin.last r) + ∑ i, (D.eps i : ℤ) * Fin.init u i), ?_⟩
    rw [D.levelSuccessorGood_degreeMap_snoc hnu, add_sub_cancel_right, Fin.snoc_init_self]

theorem levelSuccessorGood_coeff_toPlus {M j : ℕ} (hM : 1 ≤ M) (hnu : D.nu = 1)
    (x : (D.next M j hM).algebra) (w : Fin (r + 1) → ℤ) :
    ((D.toPlus M j hM x : D.plus) : Laurent R (r + 1)).coeff (D.degreeMap w) =
      (x : Laurent R (r + 1)).coeff w := by
  classical
  show (AddMonoidAlgebra.mapDomain D.degreeMap (x : Laurent R (r + 1))).coeff (D.degreeMap w) = _
  rw [AddMonoidAlgebra.coeff_mapDomain,
    Finsupp.mapDomain_apply_of_injective (D.levelSuccessorGood_degreeMap_bijective hnu).1]

theorem levelSuccessorGood_isHomogeneous_toPlus_iff {M j : ℕ} (hM : 1 ≤ M) (hnu : D.nu = 1)
    (x : (D.next M j hM).algebra) (w : Fin (r + 1) → ℤ) :
    ((D.toPlus M j hM x : D.plus) : Laurent R (r + 1)).IsHomogeneousOfDegree (D.degreeMap w) ↔
      (x : Laurent R (r + 1)).IsHomogeneousOfDegree w := by
  have hb := D.levelSuccessorGood_degreeMap_bijective hnu
  constructor
  · intro h u hu
    rw [← D.levelSuccessorGood_coeff_toPlus hM hnu]
    exact h _ (fun h' => hu (hb.1 h'))
  · intro h u' hu'
    obtain ⟨u, rfl⟩ := hb.2 u'
    rw [D.levelSuccessorGood_coeff_toPlus hM hnu]
    exact h _ (fun h' => hu' (h' ▸ rfl))

theorem levelSuccessorGood_next {e : Fin r → ℕ} (hnu : D.nu = 1) (he : D.eps = e) {M j : ℕ}
    (hM : 1 ≤ M) (hl : D.Link M j hM) : IsLevelSuccessorGood st e (D.next M j hM) := by
  classical
  subst he
  have hb := D.levelSuccessorGood_degreeMap_bijective hnu
  have hψb : Function.Bijective (D.toPlus M j hM) := (D.toPlus_injective M j hM).2 hnu
  let eqv := AlgEquiv.ofBijective (D.toPlus M j hM) hψb
  have hsymm : ∀ x, eqv.symm (D.toPlus M j hM x) = x := fun x =>
    (AlgEquiv.symm_apply_eq _).2 (AlgEquiv.ofBijective_apply _ _ _).symm
  have happ : ∀ y, D.toPlus M j hM (eqv.symm y) = y := fun y =>
    (AlgEquiv.ofBijective_apply _ _ _).symm.trans (eqv.apply_symm_apply y)
  intro Q' hQ'
  let Q : Ideal D.plus := Q'.comap eqv.symm
  have hQp : Q.IsPrime := Ideal.comap_isPrime _ _
  have hψQ : ∀ x, D.toPlus M j hM x ∈ Q ↔ x ∈ Q' := fun x => by
    rw [Ideal.mem_comap, hsymm]
  have hdeg : ∀ v, v ∈ degreeSet Q' ↔ D.degreeMap v ∈ degreeSet Q := by
    intro v
    constructor
    · rintro ⟨x, hx, hxQ⟩
      exact ⟨D.toPlus M j hM x, (D.levelSuccessorGood_isHomogeneous_toPlus_iff hM hnu x v).2 hx,
        fun h => hxQ ((hψQ x).1 h)⟩
    · rintro ⟨y, hy, hyQ⟩
      refine ⟨eqv.symm y, (D.levelSuccessorGood_isHomogeneous_toPlus_iff hM hnu _ v).1
        (by rw [happ]; exact hy), fun h => hyQ ?_⟩
      rw [← happ y]
      exact (hψQ _).2 h
  have hlam : D.degreeMap (D.next M j hM).lam = (D.plusStage M j hM).lam := by
    show D.degreeMap (Fin.snoc _ _) = Fin.snoc _ _
    rw [D.levelSuccessorGood_degreeMap_snoc hnu]
    have hnM : ((D.nu * M : ℕ) : ℤ) = M := by rw [hnu, one_mul]
    rw [hnM]
    congr 1
    simp only [Pi.smul_apply, smul_eq_mul]
    have hs : ∑ i, (D.eps i : ℤ) * ((M : ℤ) * st.lam i) =
        (M : ℤ) * ∑ i, (D.eps i : ℤ) * st.lam i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hs]
    ring
  set s : ℤ := ∑ i, (D.eps i : ℤ) * st.lam i with hs
  have hsnoc0 : D.degreeMap (Fin.snoc st.lam s) = Fin.snoc st.lam 0 := by
    rw [D.levelSuccessorGood_degreeMap_snoc hnu, sub_self]
  have hincl : ∀ (b : R) (hb : Laurent.monomial st.lam b ∈ st.algebra),
      ((D.includeBase ⟨_, hb⟩ : D.plus) : Laurent R (r + 1)).coeff =
        Finsupp.single (D.degreeMap (Fin.snoc st.lam s)) b := by
    intro b hb
    show (AddMonoidAlgebra.mapDomain baseDegree (Laurent.monomial st.lam b)).coeff = _
    rw [AddMonoidAlgebra.coeff_mapDomain, Laurent.monomial, AddMonoidAlgebra.coeff_single,
      Finsupp.mapDomain_single, hsnoc0]
    rfl
  show (D.next M j hM).lam ∈ degreeSet Q' ↔ _
  rw [hdeg, hlam]
  refine (hl.2 Q hQp).trans (and_congr ?_ ?_)
  · constructor
    · rintro ⟨x, hx, hxQ⟩
      have hxm : (x : Laurent R r) = Laurent.monomial st.lam ((x : Laurent R r).coeff st.lam) :=
        eq_monomial_of_isHomogeneousOfDegree hx
      set a := (x : Laurent R r).coeff st.lam
      have hxe : x = ⟨_, hxm ▸ x.2⟩ := Subtype.ext hxm
      let z := eqv.symm (D.includeBase x)
      have hψz : D.toPlus M j hM z = D.includeBase x := happ _
      have hz : (z : Laurent R (r + 1)) = Laurent.monomial (Fin.snoc st.lam s) a := by
        refine AddMonoidAlgebra.ext (Finsupp.ext fun w => ?_)
        rw [← D.levelSuccessorGood_coeff_toPlus hM hnu, hψz, hxe, hincl,
          Finsupp.single_apply_left hb.1]
        rfl
      refine ⟨a, hz ▸ z.2, ?_⟩
      have hzeq : (⟨_, hz ▸ z.2⟩ : (D.next M j hM).algebra) = z := Subtype.ext hz.symm
      rw [hzeq]
      intro hzQ
      apply hxQ
      rw [Ideal.mem_comap, ← hψz]
      exact (hψQ z).2 hzQ
    · rintro ⟨a, hmem, hnot⟩
      have ha : a ∈ st.J st.lam := by
        have h1 : (Laurent.monomial (Fin.snoc st.lam s) a).coeff (Fin.snoc st.lam s) ∈
            D.plusIdeal (D.degreeMap (Fin.snoc st.lam s)) := hmem _
        have h2 : (Laurent.monomial (Fin.snoc st.lam s) a : Laurent R (r + 1)).coeff
            (Fin.snoc st.lam s) = a := by
          simp [Laurent.monomial, AddMonoidAlgebra.coeff_single]
        rw [h2, hsnoc0] at h1
        have h3 := (Ideal.mem_inf.1 h1).1
        rwa [Fin.init_snoc] at h3
      refine ⟨⟨_, st.monomial_mem_algebra ha⟩, Laurent.monomial_isHomogeneousOfDegree _ _, ?_⟩
      intro hQ
      apply hnot
      rw [← hψQ]
      rw [Ideal.mem_comap] at hQ
      convert hQ using 1
      apply Subtype.ext
      refine AddMonoidAlgebra.ext (Finsupp.ext fun u' => ?_)
      obtain ⟨w, rfl⟩ := hb.2 u'
      rw [D.levelSuccessorGood_coeff_toPlus hM hnu, hincl, Finsupp.single_apply_left hb.1]
      rfl
  · constructor
    · rintro ⟨y, v, hy, hv, hyQ⟩
      have hw : D.degreeMap (Fin.snoc (Fin.init v) (v (Fin.last r) +
          ∑ i, (D.eps i : ℤ) * Fin.init v i)) = v := by
        rw [D.levelSuccessorGood_degreeMap_snoc hnu, add_sub_cancel_right, Fin.snoc_init_self]
      refine ⟨Fin.init v, v (Fin.last r) + ∑ i, (D.eps i : ℤ) * Fin.init v i, eqv.symm y,
        (D.levelSuccessorGood_isHomogeneous_toPlus_iff hM hnu _ _).1 (by rw [happ, hw]; exact hy),
        by linarith, fun h => hyQ ?_⟩
      rw [← happ y]
      exact (hψQ _).2 h
    · rintro ⟨l, c, x, hx, hc, hxQ⟩
      refine ⟨D.toPlus M j hM x, D.degreeMap (Fin.snoc l c),
        (D.levelSuccessorGood_isHomogeneous_toPlus_iff hM hnu x _).2 hx, ?_,
        fun h => hxQ ((hψQ x).1 h)⟩
      rw [D.levelSuccessorGood_degreeMap_snoc hnu, Fin.snoc_last]
      linarith

end StageFiltration

end AffineStage

end LargeCharacteristic

end
