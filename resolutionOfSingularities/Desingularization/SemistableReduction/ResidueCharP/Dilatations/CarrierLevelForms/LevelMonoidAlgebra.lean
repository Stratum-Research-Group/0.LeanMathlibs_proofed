import Desingularization.SemistableReduction.ResidueCharP.Dilatations.LogChart
import Desingularization.SemistableReduction.LevelModels.LocalUniformization.DimensionFormula.MonoidTermAlgebraNormality
open scoped BigOperators NNReal

universe u
namespace Desingularization.SemistableReduction.LevelIdeals
open Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts Desingularization.SemistableReduction.TerminalPresentations.CommutativeAlgebra.LogCharts.PolytopeSubalgebraNormality AddMonoidAlgebra

section
variable {k : Type u} [Field k] {vk : Valuation k NNReal} [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] {r c d m : ℕ}

theorem mem_polytopeSubalgebra_of_isIntegral (t : Fin m → Fin r → kˣ)
    (x : AddMonoidAlgebra k ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) (hx : IsIntegral (polytopeSubalgebra (vk := vk) c d t) x) :
    x ∈ polytopeSubalgebra (vk := vk) c d t := by
  let eG := (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFin (CoordIndex r c d)).symm).toAddEquiv
  refine Algebra.mem_iInf.2 fun s => (Subalgebra.mem_comap _ _ _).2 ?_
  refine mem_twistedNormUnitBall_of_isIntegral _ (fun a => toLex (eG a)) (toLex.injective.comp eG.injective) ?_ _
    (isIntegral_map_of_le_comap _ _ _ (iInf_le _ s) hx)
  intro a b; simp

theorem isIntegrallyClosed_addMonoidAlgebra (vk : Valuation k NNReal) [Desingularization.SemistableReduction.TerminalPresentations.DiscretelyValuedBaseSubfield vk] (r c d : ℕ)
    [IsDomain (AddMonoidAlgebra k ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ)))] :
    IsIntegrallyClosed (AddMonoidAlgebra k ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) := by
  have hfg : AddMonoid.FG (Fin r → ℤ) :=
    AddGroup.fg_iff_addMonoid_fg.1 (Module.Finite.iff_addGroup_fg.1 inferInstance)
  let eG := (LinearEquiv.funCongrLeft ℤ ℤ (Fintype.equivFin (CoordIndex r c d)).symm).toAddEquiv
  have hIC := isIntegrallyClosed_supportedIn (vk := vk) (Fintype.card (CoordIndex r c d)) eG
    (productImage c d ⊤) (productImage_fg ⊤ AddMonoid.FG.fg_top) (mem_productImage_of_nsmul_mem ⊤ fun _ _ _ _ => trivial) (exists_add_mem_productImage ⊤ (by simp))
  have hth : Function.Injective
      ((embedAlgHom (k := k) (c := c) (d := d) (⊤ : AddSubmonoid (Fin r → ℤ))).restrictScalars vk.integer) :=
    fun a b h => mapDomain_injective (embedExponents_injective ⊤) h
  have e2 : AddMonoidAlgebra k ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ)) ≃ₐ[vk.integer]
      supportedIn (vk := vk) (productImage c d (⊤ : AddSubmonoid (Fin r → ℤ))) :=
    (AlgEquiv.ofInjective _ hth).trans (Subalgebra.equivOfEq _ _ (range_embedAlgHom ⊤))
  exact IsIntegrallyClosed.of_equiv e2.symm.toRingEquiv
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {r c d m : ℕ}

noncomputable def baseChangeMap (L : DiscreteSubfieldOver g B) (G : Type) [AddCommMonoid G] : AddMonoidAlgebra L.E G →+* AddMonoidAlgebra g.Eb G :=
  mapRingHom G L.E.subtype

theorem algebraMap_addMonoidAlgebra_eq_single (L : DiscreteSubfieldOver g B) (G : Type) [AddCommMonoid G] (a : L.valuation.integer) :
    algebraMap L.valuation.integer (AddMonoidAlgebra L.E G) a = single 0 (a : L.E) := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, AddMonoidAlgebra.smul_single]
  congr 1; rw [Algebra.smul_def, mul_one]; rfl

noncomputable def levelMonoidAlgebra (L : DiscreteSubfieldOver g B) (c d : ℕ) (t : Fin m → Fin r → g.Ebˣ) :
    Subalgebra L.valuation.integer (AddMonoidAlgebra L.E ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) where
  carrier := {x | baseChangeMap L _ x ∈ polytopeSubalgebra (vk := g.vE) c d t}
  mul_mem' := by
    intro a b ha hb
    change baseChangeMap L _ (a * b) ∈ polytopeSubalgebra (vk := g.vE) c d t
    rw [map_mul]; exact mul_mem ha hb
  add_mem' := by
    intro a b ha hb
    change baseChangeMap L _ (a + b) ∈ polytopeSubalgebra (vk := g.vE) c d t
    rw [map_add]; exact add_mem ha hb
  algebraMap_mem' a := by
    change baseChangeMap L _ (algebraMap L.valuation.integer _ a) ∈ polytopeSubalgebra (vk := g.vE) c d t
    rw [algebraMap_addMonoidAlgebra_eq_single, baseChangeMap, mapRingHom_single]
    exact single_mem_polytopeSubalgebra t 0 _ (Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.const_mem_polytopeMonoid a.2)

theorem mem_levelMonoidAlgebra_iff (L : DiscreteSubfieldOver g B) (t : Fin m → Fin r → g.Ebˣ)
    (x : AddMonoidAlgebra L.E ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) :
    x ∈ levelMonoidAlgebra L c d t ↔ baseChangeMap L _ x ∈ polytopeSubalgebra (vk := g.vE) c d t := Iff.rfl

theorem single_mem_levelMonoidAlgebra (L : DiscreteSubfieldOver g B) (t : Fin m → Fin r → g.Ebˣ) (p : (⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ)) (b : L.E)
    (hb : (b, (p.1 : Fin r → ℤ)) ∈ polytopeMonoid L t) : single p b ∈ levelMonoidAlgebra L c d t := by
  rw [mem_levelMonoidAlgebra_iff, baseChangeMap, mapRingHom_single]
  exact single_mem_polytopeSubalgebra t p _ hb

theorem coeff_mem_polytopeMonoid_of_mem_levelMonoidAlgebra (L : DiscreteSubfieldOver g B) (t : Fin m → Fin r → g.Ebˣ)
    (x : AddMonoidAlgebra L.E ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) (hx : x ∈ levelMonoidAlgebra L c d t)
    (p : (⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ)) : (x.coeff p, (p.1 : Fin r → ℤ)) ∈ polytopeMonoid L t := by
  have h := coeff_mem_polytopeMonoid_of_mem_polytopeSubalgebra t _ ((mem_levelMonoidAlgebra_iff L t x).1 hx) p
  rw [baseChangeMap, coeff_mapRingHom] at h
  exact h

theorem mem_levelMonoidAlgebra_of_isIntegral (L : DiscreteSubfieldOver g B) (t : Fin m → Fin r → g.Ebˣ)
    (x : AddMonoidAlgebra L.E ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ))) (hx : IsIntegral (levelMonoidAlgebra L c d t) x) :
    x ∈ levelMonoidAlgebra L c d t := by
  rw [mem_levelMonoidAlgebra_iff]
  refine mem_polytopeSubalgebra_of_isIntegral t _ ?_
  let G := (⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin c ⊕ Fin d) →₀ ℕ)
  let ψ := baseChangeMap L G
  let R := levelMonoidAlgebra L c d t
  let S := polytopeSubalgebra (vk := g.vE) c d t
  let φ : R →+* S := (ψ.comp R.val.toRingHom).codRestrict S fun z => z.2
  have hφ : (algebraMap S (AddMonoidAlgebra g.Eb G)).comp φ =
      ψ.comp (algebraMap R (AddMonoidAlgebra L.E G)) := RingHom.ext fun _ => rfl
  exact hx.map_of_comp_eq φ ψ hφ
end

section
variable {kk : Type u} [Field kk] {g : RankOneBase kk} {B : Subfield g.Eb} {K : Type u} [Field K] [Algebra g.Eb K] {r c d m : ℕ}

theorem map_monomialEval_levelMonoidAlgebra (L : FunctionFieldFormOver g B K) (t : Fin m → Fin r → g.Ebˣ) (e : Fin r → L.FormFieldˣ) (y : Fin c → L.FormField) (W : Fin d → L.FormField) :
    (levelMonoidAlgebra L.toDiscreteSubfieldOver c d t).map ((monomialEval (k := L.E) e ⊤ y W).restrictScalars L.valuation.integer) =
      monoidTermAlgebra (vk := L.valuation) e (polytopeMonoid L.toDiscreteSubfieldOver t) y W := by
  have h1 : ((1 : L.E), (0 : Fin r → ℤ)) ∈ polytopeMonoid L.toDiscreteSubfieldOver t := by
    change ((((1 : L.E) : L.E) : g.Eb), (0 : Fin r → ℤ)) ∈ Desingularization.SemistableReduction.TerminalPresentations.GlobalPrincipalization.polytopeMonoid g.vE t
    exact Desingularization.SemistableReduction.TerminalPresentations.PolytopeMonoids.one_mem_polytopeMonoid
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    change monomialEval (k := L.E) e ⊤ y W x ∈ _
    rw [monomialEval_apply]
    exact Subalgebra.sum_mem _ fun a _ => smul_monomial_mem_monoidTermAlgebra e _ y W a _ (coeff_mem_polytopeMonoid_of_mem_levelMonoidAlgebra L.toDiscreteSubfieldOver t x hx a)
  · refine Algebra.adjoin_le ?_
    rintro f ((⟨q, hq, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
    · refine ⟨single (⟨q.2, trivial⟩, 0) q.1, single_mem_levelMonoidAlgebra L.toDiscreteSubfieldOver t _ _ hq, ?_⟩
      simp [monomialEval, lift_single, monomialHom, monomial, monomialTerm, laurentMonomial, Algebra.smul_def]
    · refine ⟨single (0, Finsupp.single (Sum.inl i) 1) 1, single_mem_levelMonoidAlgebra L.toDiscreteSubfieldOver t _ _ h1, ?_⟩
      simp [monomialEval, lift_single, monomialHom, monomial, laurentMonomial_zero]
      simp [Finsupp.single_apply, pow_ite]
    · refine ⟨single (0, Finsupp.single (Sum.inr i) 1) 1, single_mem_levelMonoidAlgebra L.toDiscreteSubfieldOver t _ _ h1, ?_⟩
      simp [monomialEval, lift_single, monomialHom, monomial, laurentMonomial_zero]
      simp [Finsupp.single_apply, pow_ite]
end

theorem logChartAlgebraIntegrallyClosed : LogChartAlgebraIntegrallyClosed.{u} := by
  intro kk _ g B K _ _ L r s m t e z _ hli
  have hphi := monomialEval_injective e _ z (Fin.elim0 : Fin 0 → L.FormField) hli
  have : IsDomain (AddMonoidAlgebra L.E ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin s ⊕ Fin 0) →₀ ℕ))) :=
    Function.Injective.isDomain (monomialEval (k := L.E) e ⊤ z (Fin.elim0 : Fin 0 → L.FormField)).toRingHom hphi
  have := isIntegrallyClosed_addMonoidAlgebra L.valuation r s 0
  have : IsIntegrallyClosedIn (levelMonoidAlgebra L.toDiscreteSubfieldOver s 0 t)
      (AddMonoidAlgebra L.E ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin s ⊕ Fin 0) →₀ ℕ))) :=
    isIntegrallyClosedIn_iff.2 ⟨Subtype.val_injective, fun {x} hx => ⟨⟨x, mem_levelMonoidAlgebra_of_isIntegral L.toDiscreteSubfieldOver t x hx⟩, rfl⟩⟩
  have : IsIntegrallyClosed (levelMonoidAlgebra L.toDiscreteSubfieldOver s 0 t) :=
    IsIntegrallyClosed.of_isIntegrallyClosed_of_isIntegrallyClosedIn _
      (AddMonoidAlgebra L.E ((⊤ : AddSubmonoid (Fin r → ℤ)) × ((Fin s ⊕ Fin 0) →₀ ℕ)))
  change IsIntegrallyClosed (monoidTermAlgebra (vk := L.valuation) e (polytopeMonoid L.toDiscreteSubfieldOver t) z (Fin.elim0 : Fin 0 → L.FormField))
  rw [← map_monomialEval_levelMonoidAlgebra L t e z (Fin.elim0 : Fin 0 → L.FormField)]
  exact IsIntegrallyClosed.of_equiv
    ((levelMonoidAlgebra L.toDiscreteSubfieldOver s 0 t).equivMapOfInjective
      ((monomialEval (k := L.E) e ⊤ z (Fin.elim0 : Fin 0 → L.FormField)).restrictScalars L.valuation.integer) hphi).toRingEquiv

end Desingularization.SemistableReduction.LevelIdeals
