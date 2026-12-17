import Foliation.Curves.Local.NormalModule.DerivationsDeterminedOnCoordinates

universe u

namespace Foliation.Curves.Local.NormalModule

open Derivations

variable {k Ω : Type u} [Field k] [NormedField Ω] [IsUltrametricDist Ω] [Algebra k Ω]
variable {K : IntermediateField k Ω} {F : MonomialFrame K}

theorem derivation_finset_sum_apply {A M : Type*} [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M]
    [Module k M] {ι : Type*} (s : Finset ι) (f : ι → Derivation k A M) (a : A) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, Derivation.add_apply, ih]

noncomputable def derivationRestrict {L : IntermediateField k Ω} (θ : Derivation k L L)
    {L' : IntermediateField k Ω} (h : L' ≤ L) (hmap : ∀ a ∈ L', derivationToFun θ a ∈ L') :
    Derivation k L' L' where
  toFun a := ⟨derivationToFun θ a, hmap a a.2⟩
  map_add' a b := Subtype.ext (derivationToFun_add θ (h a.2) (h b.2))
  map_smul' c a := Subtype.ext (by
    show derivationToFun θ ((c • a : L') : Ω) = ((c • (⟨derivationToFun θ a, hmap a a.2⟩ : L') : L') : Ω)
    have := (derivationRestrictToField θ h).map_smul c a
    exact this)
  map_one_eq_zero' := Subtype.ext ((derivationRestrictToField θ h).map_one_eq_zero)
  leibniz' a b := Subtype.ext (by
    show derivationToFun θ ((a * b : L') : Ω) = ((a • (⟨derivationToFun θ b, hmap b b.2⟩ : L') +
      b • (⟨derivationToFun θ a, hmap a a.2⟩ : L') : L') : Ω)
    rw [show ((a * b : L') : Ω) = (a : Ω) * (b : Ω) from rfl, derivationToFun_mul θ (h a.2) (h b.2)]
    rfl)

theorem derivationToFun_derivationRestrict {L : IntermediateField k Ω} (θ : Derivation k L L)
    {L' : IntermediateField k Ω} (h : L' ≤ L) (hmap : ∀ a ∈ L', derivationToFun θ a ∈ L') (a : Ω) (ha : a ∈ L') :
    derivationToFun (derivationRestrict θ h hmap) a = derivationToFun θ a := by
  rw [derivationToFun_of_mem _ ha]; rfl

namespace DenseBlockData

variable (S : DenseBlockData F)

def liftCoordIndex : S.FlatCoordIndex → Fin F.valueRank ⊕ Fin F.residueTrdeg ⊕ S.towerSnocDense.Index := Sum.map id (Sum.map id (S.tower.castSuccIdx S.denseBlock))

theorem coord_liftCoordIndex (c : TowerChart F S.towerSnocDense) (e : S.FlatCoordIndex) : c.coord (S.liftCoordIndex e) = c.restrict.coord e := by
  rcases e with i | j | p
  · rfl
  · rfl
  · show c.normalizedCoord (S.tower.castSuccIdx S.denseBlock p) = c.restrict.normalizedCoord p
    exact TowerChart.u_castSuccIdx c p

theorem liftCoordIndex_ne_dense (e : S.FlatCoordIndex) (l : Fin S.trdeg) : S.liftCoordIndex e ≠ .inr (.inr (S.tower.lastIdx S.denseBlock l)) := by
  rcases e with i | j | p
  · simp [liftCoordIndex]
  · simp [liftCoordIndex]
  · simp only [liftCoordIndex, Sum.map_inr, ne_eq, Sum.inr.injEq]
    exact S.tower.castSuccIdx_ne_lastIdx S.denseBlock p l

theorem liftCoordIndex_injective : Function.Injective S.liftCoordIndex := by
  intro e e' h
  rcases e with i | j | p <;> rcases e' with i' | j' | p' <;> simp [liftCoordIndex] at h ⊢
  · exact h
  · exact h
  · exact S.tower.castSuccIdx_injective S.denseBlock h

theorem liftCoordIndex_isLeft (e : S.FlatCoordIndex) : (S.liftCoordIndex e).isLeft = e.isLeft := by
  rcases e with i | j | p <;> rfl

end DenseBlockData

end Foliation.Curves.Local.NormalModule
