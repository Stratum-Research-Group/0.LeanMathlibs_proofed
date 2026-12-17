import Foliation.Curves.LocalToGlobal.HenselisationOfPolynomialsOverValuationRing

universe u

open Polynomial IsLocalRing

namespace Foliation.Curves.LocalToGlobal

open Local.Derivations

variable {k Ω E : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω] [Field E]
  [Algebra k E]

namespace StrictHenselianSetting

variable {S : StrictHenselianSetting k Ω E}

theorem aeval_omega_mem_adjoin {D : Subalgebra k E} {M : Fin S.dim → ℝ} (p : MvPolynomial (Fin S.dim) D) :
    MvPolynomial.aeval (S.scaledParam M) p ∈ Algebra.adjoin k ((D : Set E) ∪ Set.range (S.scaledParam M)) := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.aeval_C]; exact Algebra.subset_adjoin (Or.inl a.2)
  | add p q hp hq => rw [_root_.map_add]; exact Subalgebra.add_mem _ hp hq
  | mul_X p i hp =>
    rw [_root_.map_mul, MvPolynomial.aeval_X]
    exact Subalgebra.mul_mem _ hp (Algebra.subset_adjoin (Or.inr ⟨i, rfl⟩))

theorem exists_aeval_omega_eq_of_mem_adjoin {D : Subalgebra k E} {M : Fin S.dim → ℝ} {x : E}
    (hx : x ∈ Algebra.adjoin k ((D : Set E) ∪ Set.range (S.scaledParam M))) :
    ∃ p : MvPolynomial (Fin S.dim) D, MvPolynomial.aeval (S.scaledParam M) p = x := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    rcases h with h | ⟨i, rfl⟩
    · exact ⟨MvPolynomial.C ⟨x, h⟩, by rw [MvPolynomial.aeval_C]; rfl⟩
    · exact ⟨MvPolynomial.X i, MvPolynomial.aeval_X _ _⟩
  | algebraMap r =>
    exact ⟨MvPolynomial.C (algebraMap k D r), by rw [MvPolynomial.aeval_C]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p + q, _root_.map_add _ _ _⟩
  | mul x y _ _ hx hy =>
    obtain ⟨p, rfl⟩ := hx; obtain ⟨q, rfl⟩ := hy; exact ⟨p * q, _root_.map_mul _ _ _⟩

theorem algebraicIndependent_omega_of_subset_liftFieldAlgClosure (hS : S.IsStandard) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) {D : Subalgebra k E} (hD : (D : Set E) ⊆ S.liftFieldAlgClosure) :
    AlgebraicIndependent D (S.scaledParam M) := by
  let ι : D →+* FTaField hS :=
    { toFun := fun a => ⟨a, hD a.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  letI : Algebra D (FTaField hS) := ι.toAlgebra
  haveI : IsScalarTower D (FTaField hS) E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hinj : Function.Injective (algebraMap D (FTaField hS)) := fun a b h =>
    Subtype.ext (congrArg (fun z : FTaField hS => (z : E)) h)
  exact (algebraicIndependent_omega_FTaField hS hReg hM).restrictScalars hinj

theorem adjoin_omega_isIntegrallyClosed (hS : S.IsStandard) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) {D : Subalgebra k E} (hD : (D : Set E) ⊆ S.liftFieldAlgClosure) (hIC : IsIntegrallyClosed D) :
    IsIntegrallyClosed (Algebra.adjoin k ((D : Set E) ∪ Set.range (S.scaledParam M))) := by
  have hind : Function.Injective (MvPolynomial.aeval (S.scaledParam M) : MvPolynomial (Fin S.dim) D →ₐ[D] E) :=
    algebraicIndependent_omega_of_subset_liftFieldAlgClosure hS hReg hM hD
  let Φ : MvPolynomial (Fin S.dim) D →+* Algebra.adjoin k ((D : Set E) ∪ Set.range (S.scaledParam M)) :=
    { toFun := fun p => ⟨MvPolynomial.aeval (S.scaledParam M) p, aeval_omega_mem_adjoin p⟩
      map_one' := Subtype.ext (by simp only [_root_.map_one, Subalgebra.coe_one])
      map_mul' := fun _ _ => Subtype.ext (by simp only [_root_.map_mul, Subalgebra.coe_mul])
      map_zero' := Subtype.ext (by simp only [_root_.map_zero, ZeroMemClass.coe_zero])
      map_add' := fun _ _ => Subtype.ext (by simp only [_root_.map_add, Subalgebra.coe_add]) }
  have hbij : Function.Bijective Φ := by
    refine ⟨fun p q h => hind (congrArg
      (fun z : Algebra.adjoin k ((D : Set E) ∪ Set.range (S.scaledParam M)) => (z : E)) h), fun y => ?_⟩
    obtain ⟨p, hp⟩ := exists_aeval_omega_eq_of_mem_adjoin y.2
    exact ⟨p, Subtype.ext hp⟩
  haveI := @mvPolynomial_isIntegrallyClosed D _ _ hIC S.dim
  exact IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective Φ hbij)

theorem localizationAtPw_adjoin_omega_isIntegrallyClosed (hS : S.IsStandard) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) {D : Subalgebra k E} (hD : (D : Set E) ⊆ S.liftFieldAlgClosure) (hIC : IsIntegrallyClosed D)
    (hDO : (D : Set E) ∪ Set.range (S.scaledParam M) ⊆ S.valuationRingPreimage) :
    IsIntegrallyClosed (localizationAtPw hS (Algebra.adjoin k ((D : Set E) ∪ Set.range (S.scaledParam M))) (adjoin_le_Oc hS hDO)) := by
  have hIC' := adjoin_omega_isIntegrallyClosed hS hReg hM hD hIC
  have hB0' := adjoin_le_Oc hS hDO
  have hle : notPwSubmonoid hS hB0' ≤ nonZeroDivisors (Algebra.adjoin k ((D : Set E) ∪ Set.range (S.scaledParam M))) := by
    intro b hb
    apply mem_nonZeroDivisors_of_ne_zero
    intro h0
    exact ne_zero_of_not_Pw hS hb (congrArg Subtype.val h0)
  exact @isIntegrallyClosed_of_isLocalization _ (localizationAtPw hS _ hB0') _ _
    (toLocalizationAtPw hS hB0').toAlgebra hIC' _ (notPwSubmonoid hS hB0') hle (isLocalization_localizationAtPw hS hB0')

noncomputable def chartSubalgebra (hS : S.IsStandard) (c : TowerChart S.frame S.extendedTower) : Subalgebra k E where
  carrier := S.chartRing c
  mul_mem' {a b} ha hb := ⟨(FTaField hS).mul_mem ha.1 hb.1, by
    show S.residueEval (a * b) ∈ c.stageRing S.extendedTower.numBlocks
    rw [hS.residueEval_mul _ ha.1.1 _ hb.1.1]; exact (c.stageRing S.extendedTower.numBlocks).mul_mem ha.2 hb.2⟩
  add_mem' {a b} ha hb := ⟨(FTaField hS).add_mem ha.1 hb.1, by
    show S.residueEval (a + b) ∈ c.stageRing S.extendedTower.numBlocks
    rw [hS.residueEval_add _ ha.1.1 _ hb.1.1]; exact (c.stageRing S.extendedTower.numBlocks).add_mem ha.2 hb.2⟩
  algebraMap_mem' r := ⟨(FTaField hS).algebraMap_mem r, by
    show S.residueEval (algebraMap k E r) ∈ c.stageRing S.extendedTower.numBlocks
    rw [hS.residueEval_algebraMap r]; exact (c.stageRing S.extendedTower.numBlocks).algebraMap_mem r⟩

theorem chartSubalgebra_isIntegrallyClosed (hS : S.IsStandard) (hL7 : ChartRingsRegularHenselisation S.residueField S.frame) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart) :
    IsIntegrallyClosed (chartSubalgebra hS c) := by
  have hL := (hL7 S.extendedTower (StrictHenselianSetting.isTower_T' hS) c hc).2 S.extendedTower.numBlocks le_rfl
  haveI : IsIntegrallyClosed (c.stageRing S.extendedTower.numBlocks) := hL.2.2.2.2.2.2.1
  have hsub : ∀ y ∈ c.stageRing S.extendedTower.numBlocks, y ∈ algClosureInCompletion S.residueField := fun y hy => by
    have := (hL.1 hy).1; rwa [L_top_T'_eq_Ka hS] at this
  let f : chartSubalgebra hS c →+* c.stageRing S.extendedTower.numBlocks :=
    { toFun := fun h => ⟨S.residueEval h, h.2.2⟩
      map_one' := Subtype.ext (by simp only [Subalgebra.coe_one]; exact ev_map_one hS)
      map_mul' := fun a b => Subtype.ext (by
        simp only [Subalgebra.coe_mul]; exact hS.residueEval_mul _ a.2.1.1 _ b.2.1.1)
      map_zero' := Subtype.ext (by simp only [ZeroMemClass.coe_zero]; exact ev_map_zero hS)
      map_add' := fun a b => Subtype.ext (by
        simp only [Subalgebra.coe_add]; exact hS.residueEval_add _ a.2.1.1 _ b.2.1.1) }
  have hbij : Function.Bijective f := by
    refine ⟨fun a b h => Subtype.ext (ev_injOn_liftFieldAlgClosure hS _ a.2.1 _ b.2.1
      (congrArg (fun z : c.stageRing S.extendedTower.numBlocks => (z : Ω)) h)), fun y => ?_⟩
    obtain ⟨h1, h2⟩ := StrictHenselianSetting.up_mem_liftFieldAlgClosure_and_ev_up hS (hsub y y.2)
    exact ⟨⟨S.residueEvalInv y, h1, by show S.residueEval (S.residueEvalInv y) ∈ c.stageRing S.extendedTower.numBlocks; rw [h2]; exact y.2⟩, Subtype.ext h2⟩
  exact IsIntegrallyClosed.of_equiv (RingEquiv.ofBijective f hbij).symm

theorem R_isHenselizationAt (hS : S.IsStandard) (hReg : RegularSystemOfParametersAlgebraicIndependent.{u}) (hEx : ExistsHenselizationOfNormalLocalDomain.{u})
    (hL7 : ChartRingsRegularHenselisation S.residueField S.frame) (c : TowerChart S.frame S.extendedTower) (hc : c.IsTowerChart) {M : Fin S.dim → ℝ}
    (hM : ∀ i, M i ∈ divisibleValueGroup S.residueField) :
    IsHenselizationAt (Algebra.adjoin k (S.chartRing c ∪ Set.range (S.scaledParam M))) (S.chartScaledHenselization c M) S.positiveValuationSet := by
  have hDO : ((chartSubalgebra hS c : Subalgebra k E) : Set E) ∪ Set.range (S.scaledParam M) ⊆ S.valuationRingPreimage :=
    (Set.union_subset_union_left _ (chartRing_subset_Ov hS c hc)).trans (Ov_union_range_omega_subset_Oc hS hM)
  exact isHenselizationAt_henselizationIn_adjoin hS hEx hDO
    (localizationAtPw_adjoin_omega_isIntegrallyClosed hS hReg hM (D := chartSubalgebra hS c) (fun x (h : x ∈ S.chartRing c) => h.1)
      (chartSubalgebra_isIntegrallyClosed hS hL7 c hc) hDO)

end StrictHenselianSetting

end Foliation.Curves.LocalToGlobal
